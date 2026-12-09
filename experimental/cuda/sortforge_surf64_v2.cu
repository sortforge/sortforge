// sortforge_surf64_v2.cu — Upgraded 1-Warp-Per-Island u64 Valid-Manifold Surfing GPU Engine (N <= 64)
// Upgrades over v1:
// 1. 2x ALU speedup for asymmetric (sym=0) networks: executes single CE instead of duplicate CE pair.
// 2. GPU Dead-Gate Sweeper (sweep_dead_ops_warp): strips redundant CEs immediately upon improvement.
// 3. 2->1 Atomic Contraction Move: deletes 2 ops and inserts 1 wire-coupled op (net -1 CE jump).
// 4. --depth / --max-ce Depth-Snap Mode: allows starting at init_d > max_depth with critical-path
//    splitting & sliding to break depth cliffs (e.g. M53 D21->D20, M64 D20->D19, M45 D18->D17).
// 5. Full Pareto-frontier harvesting & multi-depth elite migration across all islands.

#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>
#include <string>
#include <fstream>
#include <chrono>
#include <algorithm>

#define WARP_SIZE 32
#define MAX_N 64
#define MAX_OPS 512
#define MAX_CAT 2048

#define CUDA_CHECK(call) do { \
    cudaError_t err = (call); \
    if (err != cudaSuccess) { \
        fprintf(stderr, "CUDA error at %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(err)); \
        exit(1); \
    } \
} while (0)

struct Op {
    uint8_t ai, aj, bi, bj;
    __host__ __device__ __forceinline__ int nce() const { return (ai == bi && aj == bj) ? 1 : 2; }
    __host__ __device__ __forceinline__ uint64_t mask() const {
        return (1ULL << ai) | (1ULL << aj) | (1ULL << bi) | (1ULL << bj);
    }
    __host__ __device__ __forceinline__ uint32_t to_u32() const {
        return (uint32_t)ai | ((uint32_t)aj << 8) | ((uint32_t)bi << 16) | ((uint32_t)bj << 24);
    }
};

__host__ __device__ __forceinline__ Op make_single(int i, int j) {
    if (i > j) { int t = i; i = j; j = t; }
    return Op{(uint8_t)i, (uint8_t)j, (uint8_t)i, (uint8_t)j};
}

__host__ __device__ __forceinline__ Op make_sym_even(int i, int j, int n) {
    if (i > j) { int t = i; i = j; j = t; }
    int mi = n - 1 - j, mj = n - 1 - i;
    if (mi == i && mj == j) return Op{(uint8_t)i, (uint8_t)j, (uint8_t)i, (uint8_t)j};
    if (mi < i || (mi == i && mj < j)) return Op{(uint8_t)mi, (uint8_t)mj, (uint8_t)i, (uint8_t)j};
    return Op{(uint8_t)i, (uint8_t)j, (uint8_t)mi, (uint8_t)mj};
}

__device__ __forceinline__ uint64_t splitmix64(uint64_t &s) {
    s += 0x9e3779b97f4a7c15ULL;
    uint64_t z = s;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

__device__ __forceinline__ int rng_int(uint64_t &s, int bound) {
    return (int)(((uint64_t)splitmix64(s) & 0xffffffffULL) * (uint64_t)bound >> 32);
}

struct SurfConfig {
    int n;
    int mode; // 0 = Sort, 1 = Median
    int sym;
    int pref_len;
    int max_depth;
    int depth_mode; // 1 = prioritize depth reduction first, allow CE slack up to max_ce_cap
    int max_ce_cap; // ceiling on CE during depth-snap mode
    int n_words;
    int catalog_len;
    uint8_t pref_wl[MAX_N];
    uint8_t pref_base_d;
};

struct IslandSurfState {
    Op cur[MAX_OPS];
    Op best[MAX_OPS];
    Op bridge[MAX_OPS];
    int cur_len;
    int best_len;
    int best_ce;
    int best_depth;
    int bridge_len;
    int bridge_ce;
    int bridge_depth;
    uint64_t rng;
    uint64_t accepts;
    uint32_t steps_since_esc;
    uint32_t hot_words[WARP_SIZE];
    int improved_flag;
    int bridge_flag;
};

__device__ __forceinline__ int ops_depth_dev(const SurfConfig &cfg, const Op *ops, int len) {
    uint8_t wl[MAX_N];
    for (int i = 0; i < cfg.n; i++) wl[i] = cfg.pref_wl[i];
    uint8_t d = cfg.pref_base_d;
    if (!cfg.sym) {
        for (int k = 0; k < len; k++) {
            Op op = ops[k];
            uint8_t ly = (wl[op.ai] > wl[op.aj] ? wl[op.ai] : wl[op.aj]) + 1;
            wl[op.ai] = ly; wl[op.aj] = ly;
            if (ly > d) d = ly;
        }
    } else {
        for (int k = 0; k < len; k++) {
            Op op = ops[k];
            uint8_t ly = (wl[op.ai] > wl[op.aj] ? wl[op.ai] : wl[op.aj]) + 1;
            wl[op.ai] = ly; wl[op.aj] = ly;
            if (ly > d) d = ly;
            if (op.ai != op.bi || op.aj != op.bj) {
                uint8_t ly2 = (wl[op.bi] > wl[op.bj] ? wl[op.bi] : wl[op.bj]) + 1;
                wl[op.bi] = ly2; wl[op.bj] = ly2;
                if (ly2 > d) d = ly2;
            }
        }
    }
    return (int)d;
}

__device__ __forceinline__ int ops_ce_dev(const SurfConfig &cfg, const Op *ops, int len) {
    if (!cfg.sym) return cfg.pref_len + len;
    int s = cfg.pref_len;
    for (int k = 0; k < len; k++) s += ops[k].nce();
    return s;
}

// Fast single-lane evaluation: skips duplicate CE when sym==0 (2x speedup!).
__device__ __forceinline__ uint32_t eval_word_lane(
    const SurfConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const Op *s_ops,
    int op_len,
    int widx,
    int lane,
    uint32_t smem[MAX_N][WARP_SIZE]
) {
    const int nw = cfg.n_words, n = cfg.n;
    for (int b = 0; b < n; b++) smem[b][lane] = __ldg(&states_bp[(size_t)b * nw + widx]);
    if (!cfg.sym) {
        for (int k = 0; k < op_len; k++) {
            Op op = s_ops[k];
            uint32_t a0 = smem[op.ai][lane], b0 = smem[op.aj][lane];
            smem[op.ai][lane] = a0 & b0;
            smem[op.aj][lane] = a0 | b0;
        }
    } else {
        for (int k = 0; k < op_len; k++) {
            Op op = s_ops[k];
            uint32_t a0 = smem[op.ai][lane], b0 = smem[op.aj][lane];
            smem[op.ai][lane] = a0 & b0; smem[op.aj][lane] = a0 | b0;
            uint32_t a1 = smem[op.bi][lane], b1 = smem[op.bj][lane];
            smem[op.bi][lane] = a1 & b1; smem[op.bj][lane] = a1 | b1;
        }
    }
    uint32_t vm = __ldg(&valid_masks[widx]);
    uint8_t ck = __ldg(&check_kinds[widx]);
    uint32_t bad = 0;
    if (ck == 0) {
        for (int b = 0; b < n - 1; b++) bad |= (smem[b][lane] & ~smem[b + 1][lane]);
    } else if (ck == 1) {
        int m = n >> 1;
        bad = (n & 1) ? smem[m][lane] : (smem[m - 1][lane] | smem[m][lane]);
    } else {
        int m = n >> 1;
        bad = ~((n & 1) ? smem[m][lane] : (smem[m - 1][lane] & smem[m][lane]));
    }
    return bad & vm;
}

__device__ __forceinline__ bool is_valid_warp(
    const SurfConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const uint32_t *hot_words,
    const Op *s_ops,
    int op_len,
    uint32_t smem[MAX_N][WARP_SIZE],
    int &fail_widx
) {
    const int lane = threadIdx.x;
    const unsigned full_mask = 0xffffffffu;
    const int nw = cfg.n_words;
    fail_widx = -1;

    int hw = (lane < nw) ? (int)hot_words[lane] : -1;
    uint32_t bad0 = (hw >= 0 && hw < nw)
        ? eval_word_lane(cfg, states_bp, valid_masks, check_kinds, s_ops, op_len, hw, lane, smem)
        : 0u;
    if (__any_sync(full_mask, bad0 != 0u)) {
        return false;
    }
    if (nw <= WARP_SIZE) return true;

    for (int base = 0; base < nw; base += WARP_SIZE) {
        int widx = base + lane;
        uint32_t bad = (widx < nw)
            ? eval_word_lane(cfg, states_bp, valid_masks, check_kinds, s_ops, op_len, widx, lane, smem)
            : 0u;
        unsigned ballot = __ballot_sync(full_mask, bad != 0u);
        if (ballot != 0u) {
            int first_lane = __ffs(ballot) - 1;
            fail_widx = base + first_lane;
            return false;
        }
    }
    return true;
}

// Warp-parallel dead-gate sweeper: strips every redundant tail op from back to front!
__device__ void sweep_dead_ops_warp(
    const SurfConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    uint32_t *s_hot,
    Op *s_cur,
    Op *s_cand,
    int &cur_len,
    uint32_t smem[MAX_N][WARP_SIZE],
    uint64_t &rng
) {
    const int lane = threadIdx.x;
    const unsigned full_mask = 0xffffffffu;
    int idx = cur_len;
    while (idx > 0) {
        idx--;
        if (lane == 0) {
            for (int k = 0; k < idx; k++) s_cand[k] = s_cur[k];
            for (int k = idx + 1; k < cur_len; k++) s_cand[k - 1] = s_cur[k];
        }
        __syncwarp();
        int fail_widx = -1;
        bool ok = is_valid_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, s_cand, cur_len - 1, smem, fail_widx);
        if (ok) {
            if (lane == 0) {
                cur_len--;
                for (int k = 0; k < cur_len; k++) s_cur[k] = s_cand[k];
            }
            cur_len = __shfl_sync(full_mask, cur_len, 0);
        } else if (fail_widx >= 0 && lane == 0) {
            int slot = (int)(splitmix64(rng) & 31ULL);
            s_hot[slot] = (uint32_t)fail_widx;
        }
    }
}

__global__ void surf64_v2_kernel(
    SurfConfig cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const Op *__restrict__ catalog,
    IslandSurfState *islands,
    int steps_per_launch,
    uint32_t base_escape_rate
) {
    __shared__ uint32_t smem[MAX_N][WARP_SIZE];
    __shared__ Op s_cur[MAX_OPS];
    __shared__ Op s_cand[MAX_OPS];
    __shared__ uint32_t s_hot[WARP_SIZE];

    const int bid = blockIdx.x;
    const int lane = threadIdx.x;
    const unsigned full_mask = 0xffffffffu;
    IslandSurfState *st = &islands[bid];

    int cur_len = 0;
    if (lane == 0) {
        cur_len = st->cur_len;
        for (int i = 0; i < cur_len; i++) s_cur[i] = st->cur[i];
    }
    s_hot[lane] = st->hot_words[lane];
    cur_len = __shfl_sync(full_mask, cur_len, 0);
    __syncwarp();

    const uint32_t esc_mults[8] = {1, 2, 4, 8, 1, 3, 6, 12};
    uint32_t escape_rate = (base_escape_rate * esc_mults[bid & 7]) / 2;
    if (escape_rate < 64) escape_rate = 64;
    const int two_mut_pct = ((bid >> 3) & 3) * 10 + 15; // 15%, 25%, 35%, 45%
    // 25% of islands use extra aggressive contraction / depth-bias diversity
    const bool island_depth_focus = (cfg.depth_mode != 0) || ((bid & 7) == 7);

    for (int step = 0; step < steps_per_launch; step++) {
        int cand_len = cur_len;
        int skip = 0;
        if (lane == 0) {
            uint64_t &rng = st->rng;
            int clen = cur_len;
            for (int i = 0; i < clen; i++) s_cand[i] = s_cur[i];

            int cur_ce_now = ops_ce_dev(cfg, s_cur, cur_len);
            int cur_d_now = (cfg.max_depth < 999 || island_depth_focus) ? ops_depth_dev(cfg, s_cur, cur_len) : 0;
            bool over_d = (cfg.max_depth < 999 && cur_d_now > cfg.max_depth);

            // Identify critical-path ops when over_d or depth-focused
            int crit_idx[64];
            int n_crit = 0;
            if (over_d || island_depth_focus) {
                uint8_t wl[MAX_N];
                for (int w = 0; w < cfg.n; w++) wl[w] = cfg.pref_wl[w];
                uint8_t op_ly[MAX_OPS];
                uint8_t max_ly = cfg.pref_base_d;
                for (int k = 0; k < clen; k++) {
                    Op o = s_cand[k];
                    uint8_t ly = (wl[o.ai] > wl[o.aj] ? wl[o.ai] : wl[o.aj]) + 1;
                    wl[o.ai] = wl[o.aj] = ly;
                    if (cfg.sym && o.nce() == 2) {
                        uint8_t ly2 = (wl[o.bi] > wl[o.bj] ? wl[o.bi] : wl[o.bj]) + 1;
                        wl[o.bi] = wl[o.bj] = ly2;
                        if (ly2 > ly) ly = ly2;
                    }
                    op_ly[k] = ly;
                    if (ly > max_ly) max_ly = ly;
                }
                uint64_t crit_w = 0ULL;
                for (int w = 0; w < cfg.n; w++) if (wl[w] >= max_ly) crit_w |= (1ULL << w);
                for (int k = clen - 1; k >= 0; k--) {
                    uint64_t m = s_cand[k].mask();
                    if ((m & crit_w) != 0ULL && op_ly[k] + 3 >= max_ly) {
                        if (n_crit < 64) crit_idx[n_crit++] = k;
                        crit_w |= m;
                    }
                }
            }
            auto pick_a = [&]() -> int {
                if (n_crit > 0 && rng_int(rng, 100) < (over_d ? 75 : 55)) {
                    int ci = crit_idx[rng_int(rng, n_crit)];
                    if (ci < clen) return ci;
                }
                return rng_int(rng, clen);
            };

            int applied = 0;
            int special_r = rng_int(rng, 100);

            if (!over_d && special_r < 12 && clen >= 3) {
                // MOVE A: 2-to-1 Atomic Contraction (delete 2 intersecting/nearby ops + insert 1 wire-coupled op = net -1 CE!)
                int a = rng_int(rng, clen - 1);
                uint64_t ma = s_cand[a].mask();
                int b = -1;
                int lim = (a + 24 < clen) ? (a + 24) : clen;
                for (int k = a + 1; k < lim; k++) {
                    if (s_cand[k].mask() & ma) { b = k; break; }
                }
                if (b < 0) b = a + 1 + rng_int(rng, clen - 1 - a);
                Op oa = s_cand[a], ob = s_cand[b];
                // Candidate wires from oa and ob
                uint8_t ws[4] = {oa.ai, oa.aj, ob.ai, ob.aj};
                int w1 = ws[rng_int(rng, 4)];
                int w2 = (rng_int(rng, 100) < 70) ? ws[rng_int(rng, 4)] : rng_int(rng, cfg.n);
                if (w1 != w2) {
                    Op rep = cfg.sym ? make_sym_even(w1, w2, cfg.n) : make_single(w1, w2);
                    // Delete b then a, insert rep at pos in [a, b-1]
                    for (int k = b; k < clen - 1; k++) s_cand[k] = s_cand[k + 1];
                    clen--;
                    for (int k = a; k < clen - 1; k++) s_cand[k] = s_cand[k + 1];
                    clen--;
                    int ins = a + ((b - a > 1) ? rng_int(rng, b - a) : 0);
                    if (ins > clen) ins = clen;
                    for (int k = clen; k > ins; k--) s_cand[k] = s_cand[k - 1];
                    s_cand[ins] = rep;
                    clen++;
                    applied = 1;
                }
            } else if (over_d && special_r < 14 && clen >= 2 && clen + 1 < MAX_OPS && cur_ce_now + 2 <= cfg.max_ce_cap) {
                // MOVE B: Critical-Path Split (replace 1 critical op [u,v] with 2 ops involving a 3rd wire w, or duplicate + swap)
                int a = pick_a();
                Op oa = s_cand[a];
                int w3 = rng_int(rng, cfg.n);
                if (w3 != oa.ai && w3 != oa.aj) {
                    Op q1 = cfg.sym ? make_sym_even(oa.ai, w3, cfg.n) : make_single(oa.ai, w3);
                    Op q2 = cfg.sym ? make_sym_even(oa.aj, w3, cfg.n) : make_single(oa.aj, w3);
                    int p1 = rng_int(rng, clen);
                    s_cand[a] = q1;
                    for (int k = clen; k > p1; k--) s_cand[k] = s_cand[k - 1];
                    s_cand[p1] = q2;
                    clen++;
                    applied = 1;
                }
            }

            if (!applied) {
                int nmut = (rng_int(rng, 100) < two_mut_pct) ? 2 : 1;
                int del_pct = over_d ? 4 : ((cur_ce_now > st->best_ce) ? 38 : 20);
                for (int mi = 0; mi < nmut; mi++) {
                    if (clen == 0) break;
                    int r = rng_int(rng, 100);
                    if (r < del_pct) {
                        int a = over_d ? pick_a() : rng_int(rng, clen);
                        for (int k = a; k < clen - 1; k++) s_cand[k] = s_cand[k + 1];
                        clen--;
                        applied = 1;
                    } else if (r < 42 && clen >= 2) {
                        // Dependent swap
                        int a = pick_a(), b = rng_int(rng, clen);
                        if (a != b) {
                            if (a > b) { int t = a; a = b; b = t; }
                            if (s_cand[a].to_u32() != s_cand[b].to_u32()) {
                                uint64_t ma = s_cand[a].mask(), mb = s_cand[b].mask();
                                bool dep = (ma & mb) != 0ULL;
                                if (!dep) {
                                    uint64_t m = ma | mb;
                                    for (int k = a + 1; k < b; k++) {
                                        if (s_cand[k].mask() & m) { dep = true; break; }
                                    }
                                }
                                if (dep) { Op t = s_cand[a]; s_cand[a] = s_cand[b]; s_cand[b] = t; applied = 1; }
                            }
                        }
                    } else if (r < 60 && clen >= 2) {
                        // Swap neighboring intersecting
                        int a = pick_a();
                        uint64_t ma = s_cand[a].mask();
                        for (int b = a + 1; b < clen; b++) {
                            if (s_cand[b].mask() & ma) {
                                if (s_cand[a].to_u32() != s_cand[b].to_u32()) {
                                    Op t = s_cand[a]; s_cand[a] = s_cand[b]; s_cand[b] = t;
                                    applied = 1;
                                }
                                break;
                            }
                        }
                    } else if (r < 75) {
                        // Replace half-op
                        int a = pick_a();
                        Op p = s_cand[a];
                        int nw = rng_int(rng, cfg.n);
                        int ni = (splitmix64(rng) & 1) ? nw : p.ai;
                        int nj = (ni == nw) ? p.aj : nw;
                        if (ni != nj) {
                            Op q = cfg.sym ? make_sym_even(ni, nj, cfg.n) : make_single(ni, nj);
                            if (q.to_u32() != p.to_u32()) { s_cand[a] = q; applied = 1; }
                        }
                    } else if (r < 86 && clen >= 2) {
                        // Cross two disjoint ops
                        int a = pick_a(), b = rng_int(rng, clen);
                        if (a != b) {
                            int i1 = s_cand[a].ai, j1 = s_cand[a].aj, i2 = s_cand[b].ai, j2 = s_cand[b].aj;
                            if (i1 != i2 && i1 != j2 && j1 != i2 && j1 != j2) {
                                int flip = (int)(splitmix64(rng) & 1);
                                int x = flip ? j2 : i2, y = flip ? i2 : j2;
                                s_cand[a] = cfg.sym ? make_sym_even(i1, x, cfg.n) : make_single(i1, x);
                                s_cand[b] = cfg.sym ? make_sym_even(j1, y, cfg.n) : make_single(j1, y);
                                applied = 1;
                            }
                        }
                    } else if (r < 93) {
                        // Full replace op from alphabet
                        int a = pick_a();
                        Op q = catalog[rng_int(rng, cfg.catalog_len)];
                        if (q.to_u32() != s_cand[a].to_u32()) { s_cand[a] = q; applied = 1; }
                    } else if (clen >= 2) {
                        // Slide op (critical-path biased!)
                        int a = pick_a(), b = rng_int(rng, clen);
                        if (a != b) {
                            Op op = s_cand[a];
                            if (a < b) { for (int k = a; k < b; k++) s_cand[k] = s_cand[k + 1]; }
                            else { for (int k = a; k > b; k--) s_cand[k] = s_cand[k - 1]; }
                            s_cand[b] = op;
                            applied = 1;
                        }
                    }
                }
            }

            if (!applied || clen == 0) {
                skip = 1;
            } else if (cfg.max_depth < 999) {
                int nd = ops_depth_dev(cfg, s_cand, clen);
                int nce = ops_ce_dev(cfg, s_cand, clen);
                if (cfg.depth_mode) {
                    // Depth-snap mode: allow cur_d -> cur_d (or down), never climb > max(cur_d, max_depth+1), and respect max_ce_cap
                    int cap_d = (cur_d_now > cfg.max_depth) ? cur_d_now : (cfg.max_depth + 1);
                    if (nd > cap_d || nce > cfg.max_ce_cap) skip = 1;
                } else {
                    if (nd > cfg.max_depth + 1 || (over_d && nd > cur_d_now)) skip = 1;
                    else if (nd > cfg.max_depth && nce + 1 < st->best_ce) skip = 1;
                }
            }
            cand_len = clen;
            st->steps_since_esc++;
        }

        skip = __shfl_sync(full_mask, skip, 0);
        if (!skip) {
            cand_len = __shfl_sync(full_mask, cand_len, 0);
            __syncwarp();
            int fail_widx = -1;
            bool ok = is_valid_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, s_cand, cand_len, smem, fail_widx);
            if (ok) {
                int need_sweep = 0;
                if (lane == 0) {
                    for (int i = 0; i < cand_len; i++) s_cur[i] = s_cand[i];
                    cur_len = cand_len;
                    st->accepts++;
                    int ce = ops_ce_dev(cfg, s_cur, cur_len);
                    int cd = ops_depth_dev(cfg, s_cur, cur_len);
                    int cur_over = (cd > cfg.max_depth) ? 1 : 0;
                    int best_over = (st->best_depth > cfg.max_depth) ? 1 : 0;
                    bool better;
                    if (cfg.depth_mode) {
                        better = (cd < st->best_depth) || (cd == st->best_depth && ce < st->best_ce);
                    } else {
                        better = (cur_over < best_over)
                            || (cur_over == best_over && (ce < st->best_ce || (ce == st->best_ce && cd < st->best_depth)));
                    }
                    if (better) {
                        need_sweep = 1;
                    } else if (cd == cfg.max_depth + 1 && ce < st->bridge_ce) {
                        st->bridge_ce = ce;
                        st->bridge_depth = cd;
                        st->bridge_len = cur_len;
                        for (int i = 0; i < cur_len; i++) st->bridge[i] = s_cur[i];
                        st->bridge_flag = 1;
                    }
                }
                cur_len = __shfl_sync(full_mask, cur_len, 0);
                if (__shfl_sync(full_mask, need_sweep, 0)) {
                    // Auto-strip any hidden dead gates immediately!
                    sweep_dead_ops_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, s_cur, s_cand, cur_len, smem, st->rng);
                    if (lane == 0) {
                        int ce = ops_ce_dev(cfg, s_cur, cur_len);
                        int cd = ops_depth_dev(cfg, s_cur, cur_len);
                        st->best_ce = ce;
                        st->best_depth = cd;
                        st->best_len = cur_len;
                        for (int i = 0; i < cur_len; i++) st->best[i] = s_cur[i];
                        st->improved_flag = 1;
                    }
                }
            } else if (fail_widx >= 0 && lane == 0) {
                int slot = (int)(splitmix64(st->rng) & 31ULL);
                s_hot[slot] = (uint32_t)fail_widx;
            }
        }

        // Valid uphill escape: insert duplicate CE staying F=0!
        int do_esc = 0;
        if (lane == 0 && st->steps_since_esc >= escape_rate) {
            st->steps_since_esc = 0;
            int cur_ce = ops_ce_dev(cfg, s_cur, cur_len);
            int cur_d_now = (cfg.max_depth < 999) ? ops_depth_dev(cfg, s_cur, cur_len) : 0;
            int ce_limit = cfg.depth_mode ? cfg.max_ce_cap : (st->best_ce + 3);
            if (cur_len > 0 && cur_len + 1 < MAX_OPS && cur_ce < ce_limit) {
                int pos = rng_int(st->rng, cur_len);
                Op dup = s_cur[pos];
                for (int k = cur_len; k > pos; k--) s_cand[k] = s_cur[k - 1];
                for (int k = 0; k < pos; k++) s_cand[k] = s_cur[k];
                s_cand[pos] = dup;
                int cap_d = cfg.depth_mode ? ((cur_d_now > cfg.max_depth) ? cur_d_now : (cfg.max_depth + 1)) : (cfg.max_depth + 1);
                if (cfg.max_depth >= 999 || ops_depth_dev(cfg, s_cand, cur_len + 1) <= cap_d) {
                    for (int k = 0; k <= cur_len; k++) s_cur[k] = s_cand[k];
                    cur_len++;
                    do_esc = 1;
                }
            }
        }
        if (__shfl_sync(full_mask, do_esc, 0)) {
            cur_len = __shfl_sync(full_mask, cur_len, 0);
        }
    }

    if (lane == 0) {
        st->cur_len = cur_len;
        for (int i = 0; i < cur_len; i++) st->cur[i] = s_cur[i];
    }
    st->hot_words[lane] = s_hot[lane];
}

static void save_json_host(const std::string &path, int n, const std::vector<std::pair<int,int>> &pref, const Op *ops, int len) {
    std::vector<std::pair<int,int>> nw = pref;
    for (int i = 0; i < len; i++) {
        nw.push_back({ops[i].ai, ops[i].aj});
        if (ops[i].nce() == 2) nw.push_back({ops[i].bi, ops[i].bj});
    }
    int wl[MAX_N] = {0};
    std::vector<std::vector<std::pair<int,int>>> layers;
    for (auto &c : nw) {
        int a = std::min(c.first, c.second), b = std::max(c.first, c.second);
        int ly = std::max(wl[a], wl[b]);
        if ((int)layers.size() <= ly) layers.resize(ly + 1);
        layers[ly].push_back({a, b});
        wl[a] = wl[b] = ly + 1;
    }
    bool symmetric = true;
    for (auto &layer : layers) {
        std::sort(layer.begin(), layer.end());
        for (auto &c : layer) {
            std::pair<int,int> m = {n - 1 - c.second, n - 1 - c.first};
            if (!std::binary_search(layer.begin(), layer.end(), m)) symmetric = false;
        }
    }
    std::ofstream out(path);
    out << "{\n  \"N\": " << n << ",\n  \"L\": " << nw.size()
        << ",\n  \"D\": " << layers.size()
        << ",\n  \"symmetric\": " << (symmetric ? "true" : "false")
        << ",\n  \"nw\": [\n";
    for (size_t li = 0; li < layers.size(); li++) {
        out << "    ";
        for (size_t k = 0; k < layers[li].size(); k++) {
            if (k) out << ", ";
            out << "[" << layers[li][k].first << "," << layers[li][k].second << "]";
        }
        if (li + 1 < layers.size()) out << ",";
        out << "\n";
    }
    out << "  ]\n}\n";
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <states64.bin> <seconds> <out_dir> [--max-depth D] [--depth] [--max-ce L] [--islands K] [--escape R] [--steps-per-batch S] [--tag TAG]\n", argv[0]);
        return 1;
    }
    std::string bin_path = argv[1];
    double seconds = atof(argv[2]);
    std::string out_dir = argv[3];
    int max_depth = 999, depth_mode = 0, max_ce_cap = 0, n_islands = 0, steps_per_batch = 30000;
    uint32_t escape_rate = 800;
    std::string tag = "SURF64V2";
    for (int i = 4; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--max-depth" && i + 1 < argc) max_depth = atoi(argv[++i]);
        else if (a == "--depth") depth_mode = 1;
        else if (a == "--max-ce" && i + 1 < argc) max_ce_cap = atoi(argv[++i]);
        else if (a == "--islands" && i + 1 < argc) n_islands = atoi(argv[++i]);
        else if (a == "--escape" && i + 1 < argc) escape_rate = (uint32_t)atoi(argv[++i]);
        else if (a == "--steps-per-batch" && i + 1 < argc) steps_per_batch = atoi(argv[++i]);
        else if (a == "--tag" && i + 1 < argc) tag = argv[++i];
    }

    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    if (n_islands <= 0) n_islands = prop.multiProcessorCount * 16; // 928 islands on L4, 640 on T4!

    std::ifstream in(bin_path, std::ios::binary);
    if (!in) { fprintf(stderr, "Cannot open %s\n", bin_path.c_str()); return 1; }
    uint32_t hdr[8];
    in.read((char*)hdr, 32);
    if (hdr[0] != 0x53464732u) { fprintf(stderr, "Bad magic 0x%x (expected 0x53464732)\n", hdr[0]); return 1; }
    int n = hdr[1], mode = hdr[2], sym = hdr[3], pref_len = hdr[4], seed_len = hdr[5], s1_len = hdr[6], s2_len = hdr[7];
    std::vector<std::pair<int,int>> pref(pref_len);
    for (int i = 0; i < pref_len; i++) { uint32_t v; in.read((char*)&v, 4); pref[i] = {v & 255, (v >> 8) & 255}; }
    std::vector<Op> seed_ops(seed_len);
    for (int i = 0; i < seed_len; i++) {
        uint32_t v; in.read((char*)&v, 4);
        seed_ops[i] = Op{(uint8_t)(v & 255), (uint8_t)((v >> 8) & 255), (uint8_t)((v >> 16) & 255), (uint8_t)((v >> 24) & 255)};
    }
    std::vector<uint64_t> s1(s1_len), s2(s2_len);
    if (s1_len) in.read((char*)s1.data(), (size_t)s1_len * 8);
    if (s2_len) in.read((char*)s2.data(), (size_t)s2_len * 8);

    int w1 = (s1_len + 31) / 32, w2 = (s2_len + 31) / 32;
    int n_words = w1 + w2;
    std::vector<uint32_t> bp((size_t)n * n_words, 0);
    std::vector<uint32_t> vm(n_words, 0);
    std::vector<uint8_t> ck(n_words, 0);
    auto pack = [&](const std::vector<uint64_t> &src, int base_w, uint8_t kind) {
        for (size_t idx = 0; idx < src.size(); idx++) {
            int w = base_w + (int)(idx >> 5);
            int bit = (int)(idx & 31);
            vm[w] |= (1u << bit);
            ck[w] = kind;
            uint64_t x = src[idx];
            while (x) {
                int b = __builtin_ctzll(x);
                bp[(size_t)b * n_words + w] |= (1u << bit);
                x &= x - 1;
            }
        }
    };
    pack(s1, 0, mode == 0 ? 0 : 1);
    pack(s2, w1, 2);

    std::vector<Op> catalog;
    bool seen[MAX_N][MAX_N] = {};
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (!sym) catalog.push_back(make_single(i, j));
            else if (!seen[i][j]) {
                Op op = make_sym_even(i, j, n);
                seen[op.ai][op.aj] = true; seen[op.bi][op.bj] = true;
                catalog.push_back(op);
            }
        }
    }

    SurfConfig cfg = {};
    cfg.n = n; cfg.mode = mode; cfg.sym = sym; cfg.pref_len = pref_len;
    cfg.max_depth = max_depth; cfg.depth_mode = depth_mode;
    cfg.n_words = n_words; cfg.catalog_len = (int)catalog.size();
    for (auto &c : pref) {
        uint8_t ly = std::max(cfg.pref_wl[c.first], cfg.pref_wl[c.second]) + 1;
        cfg.pref_wl[c.first] = cfg.pref_wl[c.second] = ly;
        if (ly > cfg.pref_base_d) cfg.pref_base_d = ly;
    }

    int init_ce = pref_len;
    for (auto &o : seed_ops) init_ce += o.nce();
    if (max_ce_cap <= 0) max_ce_cap = init_ce + (depth_mode ? 10 : 4);
    cfg.max_ce_cap = max_ce_cap;

    uint8_t wl0[MAX_N]; memcpy(wl0, cfg.pref_wl, MAX_N);
    uint8_t init_d = cfg.pref_base_d;
    for (auto &o : seed_ops) {
        uint8_t ly = std::max(wl0[o.ai], wl0[o.aj]) + 1; wl0[o.ai] = wl0[o.aj] = ly; if (ly > init_d) init_d = ly;
        if (sym && o.nce() == 2) { uint8_t ly2 = std::max(wl0[o.bi], wl0[o.bj]) + 1; wl0[o.bi] = wl0[o.bj] = ly2; if (ly2 > init_d) init_d = ly2; }
    }

    std::vector<IslandSurfState> h_islands(n_islands);
    for (int b = 0; b < n_islands; b++) {
        memset(&h_islands[b], 0, sizeof(IslandSurfState));
        h_islands[b].cur_len = seed_len;
        h_islands[b].best_len = seed_len;
        h_islands[b].best_ce = init_ce;
        h_islands[b].best_depth = (int)init_d;
        h_islands[b].bridge_ce = init_ce;
        h_islands[b].bridge_depth = max_depth + 1;
        for (int i = 0; i < seed_len; i++) {
            h_islands[b].cur[i] = seed_ops[i];
            h_islands[b].best[i] = seed_ops[i];
        }
        h_islands[b].rng = 0x9e3779b97f4a7c15ULL * (uint64_t)(b + 1) ^ 0x517cc1b727220a95ULL;
        for (int w = 0; w < WARP_SIZE; w++) h_islands[b].hot_words[w] = (uint32_t)((b * 7 + w) % std::max(1, n_words));
    }

    uint32_t *d_bp, *d_vm; uint8_t *d_ck; Op *d_cat; IslandSurfState *d_islands;
    CUDA_CHECK(cudaMalloc(&d_bp, bp.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_vm, vm.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_ck, ck.size() * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&d_cat, catalog.size() * sizeof(Op)));
    CUDA_CHECK(cudaMalloc(&d_islands, (size_t)n_islands * sizeof(IslandSurfState)));
    CUDA_CHECK(cudaMemcpy(d_bp, bp.data(), bp.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_vm, vm.data(), vm.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_ck, ck.data(), ck.size() * sizeof(uint8_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_cat, catalog.data(), catalog.size() * sizeof(Op), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_islands, h_islands.data(), (size_t)n_islands * sizeof(IslandSurfState), cudaMemcpyHostToDevice));

    printf("surf64-v2 (%s, %d SMs): N=%d mode=%s sym=%d seed=(%d,%d) maxD=%d depth_mode=%d maxCE=%d |O|=%d (%d words) islands=%d time=%.1fs\n",
        prop.name, prop.multiProcessorCount, n, mode == 0 ? "Sort" : "Median", sym, init_ce, (int)init_d, max_depth, depth_mode, max_ce_cap, s1_len + s2_len, n_words, n_islands, seconds);
    fflush(stdout);

    int pareto_min_l[128];
    for (int i = 0; i < 128; i++) pareto_min_l[i] = 999999;
    pareto_min_l[init_d] = init_ce;
    int g_best_ce = init_ce;
    int g_best_d = (int)init_d;

    auto t0 = std::chrono::steady_clock::now();
    uint64_t tot_steps = 0;
    while (true) {
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (dt >= seconds) break;
        surf64_v2_kernel<<<n_islands, WARP_SIZE>>>(cfg, d_bp, d_vm, d_ck, d_cat, d_islands, steps_per_batch, escape_rate);
        CUDA_CHECK(cudaDeviceSynchronize());
        tot_steps += (uint64_t)n_islands * (uint64_t)steps_per_batch;

        CUDA_CHECK(cudaMemcpy(h_islands.data(), d_islands, (size_t)n_islands * sizeof(IslandSurfState), cudaMemcpyDeviceToHost));
        uint64_t tot_acc = 0;
        int best_b = -1;
        bool any_dirty = false;
        auto record_pareto = [&](int ce, int cd, const Op *ops, int len, int b, bool is_bridge) {
            if (cd >= 128) return;
            for (int dd = 0; dd <= cd; dd++) if (pareto_min_l[dd] <= ce) return;
            for (int dd = cd; dd < 128; dd++) if (ce < pareto_min_l[dd]) pareto_min_l[dd] = ce;
            if (!is_bridge) {
                bool is_new_g = false;
                if (depth_mode) {
                    is_new_g = (cd < g_best_d) || (cd == g_best_d && ce < g_best_ce);
                } else {
                    int cur_over = (cd > max_depth) ? 1 : 0, best_over = (g_best_d > max_depth) ? 1 : 0;
                    is_new_g = (cur_over < best_over) || (cur_over == best_over && (ce < g_best_ce || (ce == g_best_ce && cd < g_best_d)));
                }
                if (is_new_g) {
                    g_best_ce = ce; g_best_d = cd; best_b = b;
                }
            }
            char buf[256];
            snprintf(buf, sizeof(buf), "%s/%s_GPUSURF_N%d_L%d_D%d.json", out_dir.c_str(), tag.c_str(), n, ce, cd);
            save_json_host(buf, n, pref, ops, len);
            printf("  [@%5.1fs] NEW %sPARETO (%d, %d) on island %d -> %s\n",
                std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(),
                is_bridge ? "BRIDGE " : "", ce, cd, b, buf);
            fflush(stdout);
        };
        for (int b = 0; b < n_islands; b++) {
            tot_acc += h_islands[b].accepts;
            if (h_islands[b].improved_flag) {
                h_islands[b].improved_flag = 0;
                any_dirty = true;
                record_pareto(h_islands[b].best_ce, h_islands[b].best_depth, h_islands[b].best, h_islands[b].best_len, b, false);
            }
            if (h_islands[b].bridge_flag) {
                h_islands[b].bridge_flag = 0;
                any_dirty = true;
                record_pareto(h_islands[b].bridge_ce, h_islands[b].bridge_depth, h_islands[b].bridge, h_islands[b].bridge_len, b, true);
            }
        }
        // Elite migration: propagate global best to 25% of lagging islands!
        if (best_b >= 0) {
            for (int b = 0; b < n_islands; b += 4) {
                bool lagging = depth_mode
                    ? (h_islands[b].best_depth > g_best_d || (h_islands[b].best_depth == g_best_d && h_islands[b].best_ce > g_best_ce))
                    : (h_islands[b].best_ce > g_best_ce);
                if (b != best_b && lagging) {
                    h_islands[b].cur_len = h_islands[best_b].best_len;
                    h_islands[b].best_len = h_islands[best_b].best_len;
                    h_islands[b].best_ce = g_best_ce;
                    h_islands[b].best_depth = g_best_d;
                    for (int i = 0; i < h_islands[b].best_len; i++) {
                        h_islands[b].cur[i] = h_islands[b].best[i] = h_islands[best_b].best[i];
                    }
                }
            }
        }
        if (any_dirty) {
            CUDA_CHECK(cudaMemcpy(d_islands, h_islands.data(), (size_t)n_islands * sizeof(IslandSurfState), cudaMemcpyHostToDevice));
        }

        dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("  [@%5.1fs] %.2fM steps (%.2fM/s) | accepts=%llu | best=(%d, %d)\n",
            dt, tot_steps / 1e6, tot_steps / dt / 1e6, (unsigned long long)tot_acc, g_best_ce, g_best_d);
        fflush(stdout);
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("=== SURF64-V2 GPU DONE (%.2fs): %.2fM steps (%.2fM/s) | best=(%d, %d) ===\n",
        dt, tot_steps / 1e6, tot_steps / dt / 1e6, g_best_ce, g_best_d);
    return 0;
}
