// sortforge_repair64.cu — GPU Ruin-and-Repair (F>0 Simulated Annealing + Exact Bulk Verification)
// Breaks deep local minima that F=0 valid-manifold surfing cannot cross:
// - Starts at L_target = init_L - 1 (or D_target = max_depth < init_D) by ruining the seed!
// - Evaluates exact failure count F = popcount(bad_mask) across 32 hot killer words (1,024 vectors)
//   in ONE warp pass using __shfl_down_sync warp reduction.
// - Drives F -> 0 via steepest-descent + SA at fixed (L <= L_target, D <= max_depth).
// - Whenever F == 0 on all 1,024 hot vectors, runs full exact bulk scan over ALL |O| words:
//   * If a bulk word fails: injects it into the hot killer front (CEGIS-on-GPU!) and keeps repairing!
//   * If ALL |O| words pass: EXACT WORLD RECORD FOUND! Saves JSON, drops L_target -= 1, repeats!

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

struct RepairConfig {
    int n;
    int mode; // 0 = Sort, 1 = Median
    int sym;
    int pref_len;
    int max_depth;
    int depth_snap; // 1 = target is D <= max_depth at L <= target_ce (ruin by swapping/sliding instead of deleting)
    int n_words;
    int witness_words;
    int catalog_len;
    uint8_t pref_wl[MAX_N];
    uint8_t pref_base_d;
};

struct IslandRepairState {
    Op cur[MAX_OPS];
    Op base_valid[MAX_OPS]; // current best valid network for this island
    Op found[MAX_OPS];
    int cur_len;
    int base_len;
    int base_ce;
    int base_depth;
    int found_len;
    int found_ce;
    int found_depth;
    int cur_energy;
    int min_energy;
    uint64_t rng;
    uint64_t accepts;
    uint32_t stall_steps;
    uint32_t hot_words[WARP_SIZE];
    int found_flag;
    int hot_injects;
};

__device__ __forceinline__ int ops_depth_dev(const RepairConfig &cfg, const Op *ops, int len, int *late = nullptr) {
    uint8_t wl[MAX_N];
    for (int i = 0; i < cfg.n; i++) wl[i] = cfg.pref_wl[i];
    uint8_t d = cfg.pref_base_d;
    int count = 0;
    if (!cfg.sym) {
        for (int k = 0; k < len; k++) {
            Op op = ops[k];
            uint8_t ly = (wl[op.ai] > wl[op.aj] ? wl[op.ai] : wl[op.aj]) + 1;
            wl[op.ai] = wl[op.aj] = ly;
            count += (ly > cfg.max_depth);
            if (ly > d) d = ly;
        }
    } else {
        for (int k = 0; k < len; k++) {
            Op op = ops[k];
            uint8_t ly = (wl[op.ai] > wl[op.aj] ? wl[op.ai] : wl[op.aj]) + 1;
            wl[op.ai] = wl[op.aj] = ly;
            count += (ly > cfg.max_depth);
            if (ly > d) d = ly;
            if (op.ai != op.bi || op.aj != op.bj) {
                uint8_t ly2 = (wl[op.bi] > wl[op.bj] ? wl[op.bi] : wl[op.bj]) + 1;
                wl[op.bi] = wl[op.bj] = ly2;
                count += (ly2 > cfg.max_depth);
                if (ly2 > d) d = ly2;
            }
        }
    }
    if (late) *late = count;
    return (int)d;
}

__device__ __forceinline__ int ops_ce_dev(const RepairConfig &cfg, const Op *ops, int len) {
    if (!cfg.sym) return cfg.pref_len + len;
    int s = cfg.pref_len;
    for (int k = 0; k < len; k++) s += ops[k].nce();
    return s;
}

__device__ __forceinline__ uint32_t eval_word_lane(
    const RepairConfig &cfg,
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

// Evaluate hot killer front: returns total failing vector count across all 32 hot words (0..1024).
__device__ __forceinline__ int eval_hot_failures_warp(
    const RepairConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const uint32_t *s_hot,
    const Op *s_ops,
    int op_len,
    uint32_t smem[MAX_N][WARP_SIZE]
) {
    const int lane = threadIdx.x;
    const unsigned full_mask = 0xffffffffu;
    int hw = (lane < cfg.n_words) ? (int)s_hot[lane] : -1;
    uint32_t bad = (hw >= 0 && hw < cfg.n_words)
        ? eval_word_lane(cfg, states_bp, valid_masks, check_kinds, s_ops, op_len, hw, lane, smem)
        : 0u;
    int cnt = __popc(bad);
    // Warp sum reduction
    for (int off = 16; off > 0; off >>= 1) cnt += __shfl_down_sync(full_mask, cnt, off);
    return __shfl_sync(full_mask, cnt, 0);
}

// Full exact bulk check: returns -1 if ALL n_words pass, else returns first failing word index!
__device__ __forceinline__ int full_verify_warp(
    const RepairConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const Op *s_ops,
    int op_len,
    uint32_t smem[MAX_N][WARP_SIZE],
    int start_offset
) {
    const int lane = threadIdx.x;
    const unsigned full_mask = 0xffffffffu;
    const int nw = cfg.n_words;
    for (int base = 0; base < nw; base += WARP_SIZE) {
        int widx = (base + start_offset + lane) % nw;
        uint32_t bad = eval_word_lane(cfg, states_bp, valid_masks, check_kinds, s_ops, op_len, widx, lane, smem);
        unsigned ballot = __ballot_sync(full_mask, bad != 0u);
        if (ballot != 0u) {
            int first_lane = __ffs(ballot) - 1;
            return (base + start_offset + first_lane) % nw;
        }
    }
    return -1;
}

__device__ void ruin_from_base(
    const RepairConfig &cfg,
    const Op *base, int base_len,
    Op *out, int &out_len,
    uint64_t &rng,
    int bid
) {
    out_len = base_len;
    for (int i = 0; i < base_len; i++) out[i] = base[i];
    if (out_len <= 2) return;
    if (!cfg.depth_snap) {
        // Delete 1 random op (or 2 on 10% of islands) -> target L - 1!
        int del_k = (rng_int(rng, 10) == 0 && out_len > 4) ? 2 : 1;
        for (int t = 0; t < del_k; t++) {
            int pos = rng_int(rng, out_len);
            for (int k = pos; k < out_len - 1; k++) out[k] = out[k + 1];
            out_len--;
        }
        // Optional small perturbation on 50% of restarts for basin diversity
        if (rng_int(rng, 2) == 0 && out_len >= 4) {
            int a = rng_int(rng, out_len), b = rng_int(rng, out_len);
            if (a != b) { Op tmp = out[a]; out[a] = out[b]; out[b] = tmp; }
        }
    } else {
        // Depth-snap ruin: keep L <= base_ce (or +1 on 25% of islands), perturb critical path ops!
        for (int p = 0; p < 2; p++) {
            int a = rng_int(rng, out_len), b = rng_int(rng, out_len);
            if (a != b) { Op tmp = out[a]; out[a] = out[b]; out[b] = tmp; }
        }
    }
}

__global__ void repair64_kernel(
    RepairConfig cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const Op *__restrict__ catalog,
    IslandRepairState *islands,
    int steps_per_launch,
    int restart_stall
) {
    __shared__ uint32_t smem[MAX_N][WARP_SIZE];
    __shared__ Op s_cur[MAX_OPS];
    __shared__ Op s_cand[MAX_OPS];
    __shared__ uint32_t s_hot[WARP_SIZE];

    const int bid = blockIdx.x;
    const int lane = threadIdx.x;
    const unsigned full_mask = 0xffffffffu;
    IslandRepairState *st = &islands[bid];

    int cur_len = 0, cur_energy = 0;
    if (lane == 0) {
        cur_len = st->cur_len;
        for (int i = 0; i < cur_len; i++) s_cur[i] = st->cur[i];
        cur_energy = st->cur_energy;
    }
    s_hot[lane] = st->hot_words[lane];
    cur_len = __shfl_sync(full_mask, cur_len, 0);
    cur_energy = __shfl_sync(full_mask, cur_energy, 0);
    __syncwarp();

    // Temperature schedule diversity across islands (0 = pure greedy/neutral, 1..4 = SA uphill tolerance)
    const int max_uphill = (bid & 3); // 0, 1, 2, 3 extra failing vectors tolerated with small prob
    const int two_mut_pct = ((bid >> 2) & 3) * 10 + 10; // 10, 20, 30, 40%
    // Let half the depth islands reward removing just one late comparator,
    // even while another independent critical path keeps the same depth.
    const int slope = cfg.depth_snap && (bid & 16) ? 1 : 0;
    const int depth_pen = cfg.depth_snap ? (slope ? 3 : 12) : 40;

    // Ensure cur_energy is synced on launch
    if (cur_energy < 0) {
        int f0 = eval_hot_failures_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, s_cur, cur_len, smem);
        int late = 0;
        int d0 = (cfg.max_depth < 999) ? ops_depth_dev(cfg, s_cur, cur_len, &late) : 0;
        int over0 = (cfg.max_depth < 999 && d0 > cfg.max_depth) ? (d0 - cfg.max_depth) : 0;
        cur_energy = f0 + depth_pen * over0 + slope * late;
    }

    for (int step = 0; step < steps_per_launch; step++) {
        // Periodic ruin restart if stalled!
        int did_restart = 0;
        if (lane == 0 && st->stall_steps >= (uint32_t)restart_stall) {
            st->stall_steps = 0;
            ruin_from_base(cfg, st->base_valid, st->base_len, s_cur, cur_len, st->rng, bid);
            did_restart = 1;
        }
        if (__shfl_sync(full_mask, did_restart, 0)) {
            cur_len = __shfl_sync(full_mask, cur_len, 0);
            __syncwarp();
            int f0 = eval_hot_failures_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, s_cur, cur_len, smem);
            int late = 0;
            int d0 = (cfg.max_depth < 999) ? ops_depth_dev(cfg, s_cur, cur_len, &late) : 0;
            int over0 = (cfg.max_depth < 999 && d0 > cfg.max_depth) ? (d0 - cfg.max_depth) : 0;
            cur_energy = f0 + depth_pen * over0 + slope * late;
            if (lane == 0) st->min_energy = cur_energy;
        }

        int cand_len = cur_len;
        int skip = 0;
        int cand_d = 0;
        int late = 0;
        if (lane == 0) {
            uint64_t &rng = st->rng;
            int clen = cur_len;
            for (int i = 0; i < clen; i++) s_cand[i] = s_cur[i];
            int nmut = (rng_int(rng, 100) < two_mut_pct) ? 2 : 1;
            int applied = 0;
            for (int mi = 0; mi < nmut; mi++) {
                if (clen < 2) break;
                int r = rng_int(rng, 100);
                if (r < 28) {
                    // Replace half-op (wire rewiring!)
                    int a = rng_int(rng, clen);
                    Op p = s_cand[a];
                    int nw = rng_int(rng, cfg.n);
                    int ni = (splitmix64(rng) & 1) ? nw : p.ai;
                    int nj = (ni == nw) ? p.aj : nw;
                    if (ni != nj) {
                        Op q = cfg.sym ? make_sym_even(ni, nj, cfg.n) : make_single(ni, nj);
                        if (q.to_u32() != p.to_u32()) { s_cand[a] = q; applied = 1; }
                    }
                } else if (r < 48) {
                    // Swap neighboring intersecting
                    int a = rng_int(rng, clen);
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
                } else if (r < 68) {
                    // Slide op to new position
                    int a = rng_int(rng, clen), b = rng_int(rng, clen);
                    if (a != b) {
                        Op op = s_cand[a];
                        if (a < b) { for (int k = a; k < b; k++) s_cand[k] = s_cand[k + 1]; }
                        else { for (int k = a; k > b; k--) s_cand[k] = s_cand[k - 1]; }
                        s_cand[b] = op;
                        applied = 1;
                    }
                } else if (r < 84) {
                    // Cross two disjoint ops
                    int a = rng_int(rng, clen), b = rng_int(rng, clen);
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
                } else if (r < 96) {
                    // Full replace op from catalog
                    int a = rng_int(rng, clen);
                    Op q = catalog[rng_int(rng, cfg.catalog_len)];
                    if (q.to_u32() != s_cand[a].to_u32()) { s_cand[a] = q; applied = 1; }
                } else {
                    // Swap two random ops
                    int a = rng_int(rng, clen), b = rng_int(rng, clen);
                    if (a != b && s_cand[a].to_u32() != s_cand[b].to_u32()) {
                        Op t = s_cand[a]; s_cand[a] = s_cand[b]; s_cand[b] = t;
                        applied = 1;
                    }
                }
            }
            if (!applied) {
                skip = 1;
            } else if (cfg.max_depth < 999) {
                cand_d = ops_depth_dev(cfg, s_cand, clen, &late);
                if (!cfg.depth_snap && cand_d > cfg.max_depth) skip = 1;
                if (cfg.depth_snap && cand_d > st->base_depth) skip = 1;
            }
            cand_len = clen;
            st->stall_steps++;
        }

        skip = __shfl_sync(full_mask, skip, 0);
        if (skip) continue;
        cand_len = __shfl_sync(full_mask, cand_len, 0);
        cand_d = __shfl_sync(full_mask, cand_d, 0);
        late = __shfl_sync(full_mask, late, 0);
        __syncwarp();

        int f_new = eval_hot_failures_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, s_cand, cand_len, smem);
        int over_d = (cfg.max_depth < 999 && cand_d > cfg.max_depth) ? (cand_d - cfg.max_depth) : 0;
        int e_new = f_new + depth_pen * over_d + slope * late;

        int accept = 0;
        if (lane == 0) {
            if (e_new <= cur_energy) {
                accept = 1;
            } else if (max_uphill > 0 && e_new <= cur_energy + max_uphill) {
                // SA acceptance probability ~ 1/(4 * (delta^2))
                int delta = e_new - cur_energy;
                if (rng_int(st->rng, 100) < (delta == 1 ? 12 : (delta == 2 ? 3 : 1))) accept = 1;
            }
        }
        accept = __shfl_sync(full_mask, accept, 0);

        if (accept) {
            if (lane == 0) {
                for (int i = 0; i < cand_len; i++) s_cur[i] = s_cand[i];
                cur_len = cand_len;
                st->accepts++;
                if (e_new < st->min_energy) {
                    st->min_energy = e_new;
                    st->stall_steps = 0;
                }
            }
            cur_energy = e_new;
            cur_len = __shfl_sync(full_mask, cur_len, 0);

            // CEGIS-ON-GPU: If hot failures == 0 AND depth <= max_depth, run FULL EXACT BULK VERIFICATION!
            if (f_new == 0 && over_d == 0) {
                int start_off = (lane == 0) ? rng_int(st->rng, cfg.n_words) : 0;
                start_off = __shfl_sync(full_mask, start_off, 0);
                int fail_w = full_verify_warp(cfg, states_bp, valid_masks, check_kinds, s_cur, cur_len, smem, start_off);
                if (fail_w < 0) {
                    // 100% EXACT VALID NETWORK FOUND AT (L <= L_target, D <= max_depth)!!
                    if (lane == 0) {
                        int ce = ops_ce_dev(cfg, s_cur, cur_len);
                        int cd = ops_depth_dev(cfg, s_cur, cur_len);
                        st->found_len = cur_len;
                        st->found_ce = ce;
                        st->found_depth = cd;
                        for (int i = 0; i < cur_len; i++) st->found[i] = s_cur[i];
                        st->found_flag = 1;
                        // Promote to new base_valid and immediately ruin again to chase L - 2!
                        st->base_len = cur_len;
                        st->base_ce = ce;
                        st->base_depth = cd;
                        for (int i = 0; i < cur_len; i++) st->base_valid[i] = s_cur[i];
                        st->stall_steps = (uint32_t)restart_stall; // trigger immediate ruin on next step!
                    }
                } else {
                    // Inject failing bulk word into hot front and recompute cur_energy!
                    if (lane == 0) {
                        int pinned = (bid & 32) ? cfg.witness_words : 0;
                        int slot = pinned + st->hot_injects % (WARP_SIZE - pinned);
                        s_hot[slot] = (uint32_t)fail_w;
                        st->hot_injects++;
                    }
                    __syncwarp();
                    int f_re = eval_hot_failures_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, s_cur, cur_len, smem);
                    cur_energy = f_re;
                }
            }
        }
    }

    if (lane == 0) {
        st->cur_len = cur_len;
        for (int i = 0; i < cur_len; i++) st->cur[i] = s_cur[i];
        st->cur_energy = cur_energy;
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

// Transfer the CPU surfer's deletion witnesses to the GPU hot set. Pack
// one failing input per essential suffix op first, retaining the entire
// image for the bulk check. Only precompute for asymmetric sorting jobs.
static int prioritize_witnesses(int n, const std::vector<Op> &ops,
                                std::vector<uint64_t> &states) {
    std::vector<bool> covered(ops.size()), chosen(states.size());
    size_t remaining = ops.size();
    for (size_t start = 0; start < states.size() && remaining; start += 64) {
        uint64_t inputs[MAX_N] = {};
        for (size_t j = start; j < std::min(start + 64, states.size()); ++j) {
            for (uint64_t x = states[j]; x; x &= x - 1)
                inputs[__builtin_ctzll(x)] |= 1ULL << (j - start);
        }
        for (size_t drop = 0; drop < ops.size(); ++drop) {
            if (covered[drop]) continue;
            uint64_t wires[MAX_N];
            memcpy(wires, inputs, n * sizeof(uint64_t));
            for (size_t k = 0; k < ops.size(); ++k) {
                if (k == drop) continue;
                const Op &op = ops[k];
                uint64_t a = wires[op.ai], b = wires[op.aj];
                wires[op.ai] = a & b;
                wires[op.aj] = a | b;
            }
            uint64_t bad = 0;
            for (int i = 1; i < n; ++i) bad |= wires[i - 1] & ~wires[i];
            if (bad) {
                chosen[start + __builtin_ctzll(bad)] = true;
                covered[drop] = true;
                --remaining;
            }
        }
    }
    size_t count = 0;
    for (size_t j = 0; j < states.size(); ++j)
        if (chosen[j]) std::swap(states[count++], states[j]);
    printf("Deletion witnesses: %zu states covering %zu/%zu suffix ops\n",
           count, ops.size() - remaining, ops.size());
    return (int)((count + 31) / 32);
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <states64.bin> <seconds> <out_dir> [--max-depth D] [--depth-snap] [--islands K] [--stall S] [--tag TAG]\n", argv[0]);
        return 1;
    }
    std::string bin_path = argv[1];
    double seconds = atof(argv[2]);
    std::string out_dir = argv[3];
    int max_depth = 999, depth_snap = 0, n_islands = 0, steps_per_batch = 20000, restart_stall = 15000;
    std::string tag = "REPAIR64";
    for (int i = 4; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--max-depth" && i + 1 < argc) max_depth = atoi(argv[++i]);
        else if (a == "--depth-snap") depth_snap = 1;
        else if (a == "--islands" && i + 1 < argc) n_islands = atoi(argv[++i]);
        else if (a == "--stall" && i + 1 < argc) restart_stall = atoi(argv[++i]);
        else if (a == "--tag" && i + 1 < argc) tag = argv[++i];
    }

    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    if (n_islands <= 0) n_islands = prop.multiProcessorCount * 16;

    std::ifstream in(bin_path, std::ios::binary);
    if (!in) { fprintf(stderr, "Cannot open %s\n", bin_path.c_str()); return 1; }
    uint32_t hdr[8];
    in.read((char*)hdr, 32);
    if (hdr[0] != 0x53464732u) { fprintf(stderr, "Bad magic\n"); return 1; }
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
    if (n_words == 0 || seed_len < 2 || seed_len > MAX_OPS || n > MAX_N) {
        fprintf(stderr, "Expected nonempty states and a suffix of 2..%d ops on at most %d wires\n", MAX_OPS, MAX_N);
        return 1;
    }
    int witness_words = (!mode && !sym && n_words > WARP_SIZE)
        ? prioritize_witnesses(n, seed_ops, s1) : 0;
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

    RepairConfig cfg = {};
    cfg.n = n; cfg.mode = mode; cfg.sym = sym; cfg.pref_len = pref_len;
    cfg.max_depth = max_depth; cfg.depth_snap = depth_snap;
    cfg.n_words = n_words; cfg.catalog_len = (int)catalog.size();
    witness_words = std::min(witness_words, std::min(WARP_SIZE / 2, std::max(0, n_words - 1)));
    cfg.witness_words = witness_words;
    for (auto &c : pref) {
        uint8_t ly = std::max(cfg.pref_wl[c.first], cfg.pref_wl[c.second]) + 1;
        cfg.pref_wl[c.first] = cfg.pref_wl[c.second] = ly;
        if (ly > cfg.pref_base_d) cfg.pref_base_d = ly;
    }

    int init_ce = pref_len;
    for (auto &o : seed_ops) init_ce += o.nce();
    uint8_t wl0[MAX_N]; memcpy(wl0, cfg.pref_wl, MAX_N);
    uint8_t init_d = cfg.pref_base_d;
    for (auto &o : seed_ops) {
        uint8_t ly = std::max(wl0[o.ai], wl0[o.aj]) + 1; wl0[o.ai] = wl0[o.aj] = ly; if (ly > init_d) init_d = ly;
        if (sym && o.nce() == 2) { uint8_t ly2 = std::max(wl0[o.bi], wl0[o.bj]) + 1; wl0[o.bi] = wl0[o.bj] = ly2; if (ly2 > init_d) init_d = ly2; }
    }

    std::vector<IslandRepairState> h_islands(n_islands);
    for (int b = 0; b < n_islands; b++) {
        memset(&h_islands[b], 0, sizeof(IslandRepairState));
        h_islands[b].base_len = seed_len;
        h_islands[b].base_ce = init_ce;
        h_islands[b].base_depth = (int)init_d;
        for (int i = 0; i < seed_len; i++) h_islands[b].base_valid[i] = seed_ops[i];
        // Initialize cur by deleting op (b % seed_len) when !depth_snap!
        if (!depth_snap && seed_len > 2) {
            int del = b % seed_len;
            int out_i = 0;
            for (int i = 0; i < seed_len; i++) if (i != del) h_islands[b].cur[out_i++] = seed_ops[i];
            h_islands[b].cur_len = out_i;
        } else {
            for (int i = 0; i < seed_len; i++) h_islands[b].cur[i] = seed_ops[i];
            h_islands[b].cur_len = seed_len;
        }
        h_islands[b].cur_energy = -1;
        h_islands[b].min_energy = 999999;
        h_islands[b].rng = 0x9e3779b97f4a7c15ULL * (uint64_t)(b + 1) ^ 0x517cc1b727220a95ULL;
        // Spread hot words evenly across BOTH s1 and s2!
        for (int w = 0; w < WARP_SIZE; w++) {
            // Sort has no second slice. Spread all lanes across its one slice.
            int idx = (b * 13 + w * std::max(1, n_words / WARP_SIZE)) % n_words;
            if (w1 && w2 && n_words > WARP_SIZE)
                idx = w < 16 ? (b * 13 + w) % w1 : w1 + (b * 13 + w - 16) % w2;
            if ((b & 32) && witness_words) {
                int rest = n_words - witness_words;
                idx = w < witness_words ? w : witness_words + (b * 13 + w - witness_words) % rest;
            }
            h_islands[b].hot_words[w] = (uint32_t)idx;
        }
    }

    uint32_t *d_bp, *d_vm; uint8_t *d_ck; Op *d_cat; IslandRepairState *d_islands;
    CUDA_CHECK(cudaMalloc(&d_bp, bp.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_vm, vm.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_ck, ck.size() * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&d_cat, catalog.size() * sizeof(Op)));
    CUDA_CHECK(cudaMalloc(&d_islands, (size_t)n_islands * sizeof(IslandRepairState)));
    CUDA_CHECK(cudaMemcpy(d_bp, bp.data(), bp.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_vm, vm.data(), vm.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_ck, ck.data(), ck.size() * sizeof(uint8_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_cat, catalog.data(), catalog.size() * sizeof(Op), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_islands, h_islands.data(), (size_t)n_islands * sizeof(IslandRepairState), cudaMemcpyHostToDevice));

    printf("repair64-gpu (%s, %d SMs): N=%d mode=%s seed=(%d,%d) maxD=%d depth_snap=%d |O|=%d (%d words) islands=%d time=%.1fs\n",
        prop.name, prop.multiProcessorCount, n, mode == 0 ? "Sort" : "Median", init_ce, (int)init_d, max_depth, depth_snap, s1_len + s2_len, n_words, n_islands, seconds);
    fflush(stdout);

    int g_best_ce = init_ce, g_best_d = (int)init_d;
    auto t0 = std::chrono::steady_clock::now();
    uint64_t tot_steps = 0;

    while (true) {
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (dt >= seconds) break;
        repair64_kernel<<<n_islands, WARP_SIZE>>>(cfg, d_bp, d_vm, d_ck, d_cat, d_islands, steps_per_batch, restart_stall);
        CUDA_CHECK(cudaDeviceSynchronize());
        tot_steps += (uint64_t)n_islands * (uint64_t)steps_per_batch;

        CUDA_CHECK(cudaMemcpy(h_islands.data(), d_islands, (size_t)n_islands * sizeof(IslandRepairState), cudaMemcpyDeviceToHost));
        int best_b = -1, min_e = 999999;
        uint64_t tot_acc = 0, tot_inj = 0;
        bool dirty = false;
        for (int b = 0; b < n_islands; b++) {
            tot_acc += h_islands[b].accepts;
            tot_inj += h_islands[b].hot_injects;
            if (h_islands[b].min_energy < min_e) min_e = h_islands[b].min_energy;
            if (h_islands[b].found_flag) {
                h_islands[b].found_flag = 0;
                dirty = true;
                int ce = h_islands[b].found_ce, cd = h_islands[b].found_depth;
                bool improved = depth_snap
                    ? (cd < g_best_d || (cd == g_best_d && ce < g_best_ce))
                    : (ce < g_best_ce || (ce == g_best_ce && cd < g_best_d));
                if (improved) {
                    g_best_ce = ce; g_best_d = cd; best_b = b;
                    char buf[256];
                    snprintf(buf, sizeof(buf), "%s/%s_REPAIR_N%d_L%d_D%d.json", out_dir.c_str(), tag.c_str(), n, ce, cd);
                    save_json_host(buf, n, pref, h_islands[b].found, h_islands[b].found_len);
                    printf("  [@%5.1fs] *** EXACT REPAIR HIT (%d, %d) on island %d -> %s\n",
                        std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(), ce, cd, b, buf);
                    fflush(stdout);
                }
            }
        }
        // Broadcast new best valid base to ALL islands immediately!
        if (best_b >= 0) {
            for (int b = 0; b < n_islands; b++) {
                h_islands[b].base_len = h_islands[best_b].found_len;
                h_islands[b].base_ce = g_best_ce;
                h_islands[b].base_depth = g_best_d;
                for (int i = 0; i < h_islands[b].base_len; i++) h_islands[b].base_valid[i] = h_islands[best_b].found[i];
                h_islands[b].stall_steps = (uint32_t)restart_stall; // immediately chase next -1 CE!
            }
        }
        if (dirty) {
            CUDA_CHECK(cudaMemcpy(d_islands, h_islands.data(), (size_t)n_islands * sizeof(IslandRepairState), cudaMemcpyHostToDevice));
        }
        dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("  [@%5.1fs] %.2fM steps (%.2fM/s) | acc=%llu | cegis_inj=%llu | minF=%d | best=(%d,%d)\n",
            dt, tot_steps / 1e6, tot_steps / dt / 1e6, (unsigned long long)tot_acc, (unsigned long long)tot_inj, min_e, g_best_ce, g_best_d);
        fflush(stdout);
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("=== REPAIR64 DONE (%.2fs): %.2fM steps (%.2fM/s) | best=(%d, %d) ===\n",
        dt, tot_steps / 1e6, tot_steps / dt / 1e6, g_best_ce, g_best_d);
    return 0;
}
