// sortforge_sym64.cu — High-Capacity Exact-State Symmetric & Asymmetric GPU Engine (N <= 64)
// Combines:
// 1. Full mirror-symmetric pair moves (--sym 1) AND asymmetric moves (--sym 0), including
//    exact target_ce enforcement and pair <-> 2x center-op parity-changing morphs.
// 2. High exact-state capacity (500,000+ 64-bit states cleanly in VRAM/L2, MAX_OPS=640).
// 3. Multi-gate ruin-and-repair (1..6 gates / 1..3 symmetric pairs + wire-window ruin)
//    with adaptive cooling SA + CEGIS-on-GPU exact bulk verification + dead-gate sweeper.
// 4. Hybrid island fleet: 75% Ruin-and-Repair SA + 25% Valid-Manifold Surfing (or pure
//    repair/surf via --mode), plus critical-path-guided --depth-snap & full Pareto archive.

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
#define MAX_OPS 640
#define MAX_HOT 64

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

__host__ __device__ __forceinline__ Op make_center_op(int i, int n) {
    int j = n - 1 - i;
    if (i > j) { int t = i; i = j; j = t; }
    return Op{(uint8_t)i, (uint8_t)j, (uint8_t)i, (uint8_t)j};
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

struct SymConfig {
    int n;
    int mode;        // 0 = Sort, 1 = Median
    int sym;         // 0 = asymmetric, 1 = mirror-symmetric (even N)
    int pref_len;
    int max_depth;
    int depth_snap;  // 1 = chase D <= max_depth at L <= base_ce + ce_slack
    int ce_slack;    // allowed CE slack in depth_snap mode (default 0)
    int engine_mode; // 0 = hybrid (75% repair + 25% surf), 1 = pure repair, 2 = pure surf
    int hot_passes;  // 1 (32 words = 1024 vecs) or 2 (64 words = 2048 vecs)
    int n_words;
    int witness_words;
    int catalog_len;
    int cap_ops;
    uint8_t pref_wl[MAX_N];
    uint8_t pref_base_d;
};

struct IslandState {
    Op cur[MAX_OPS];
    Op base_valid[MAX_OPS];
    Op found[MAX_OPS];
    int cur_len;
    int base_len;
    int base_ce;
    int base_depth;
    int target_ce;
    int found_len;
    int found_ce;
    int found_depth;
    int cur_energy;
    int min_energy;
    uint64_t rng;
    uint64_t accepts;
    uint32_t stall_steps;
    uint32_t restart_age;
    uint32_t hot_words[MAX_HOT];
    int found_flag;
    int hot_injects;
};

__device__ __forceinline__ int ops_depth_dev(const SymConfig &cfg, const Op *ops, int len, int *late = nullptr) {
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

__device__ __forceinline__ int ops_ce_dev(const SymConfig &cfg, const Op *ops, int len) {
    if (!cfg.sym) return cfg.pref_len + len;
    int s = cfg.pref_len;
    for (int k = 0; k < len; k++) s += ops[k].nce();
    return s;
}

__device__ __forceinline__ uint32_t eval_word_lane(
    const SymConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const Op *s_ops,
    int op_len,
    int widx,
    int lane,
    uint32_t *smem
) {
    const int nw = cfg.n_words, n = cfg.n;
    for (int b = 0; b < n; b++) smem[b * WARP_SIZE + lane] = __ldg(&states_bp[(size_t)b * nw + widx]);
    if (!cfg.sym) {
        for (int k = 0; k < op_len; k++) {
            Op op = s_ops[k];
            uint32_t a0 = smem[(int)op.ai * WARP_SIZE + lane], b0 = smem[(int)op.aj * WARP_SIZE + lane];
            smem[(int)op.ai * WARP_SIZE + lane] = a0 & b0;
            smem[(int)op.aj * WARP_SIZE + lane] = a0 | b0;
        }
    } else {
        for (int k = 0; k < op_len; k++) {
            Op op = s_ops[k];
            uint32_t a0 = smem[(int)op.ai * WARP_SIZE + lane], b0 = smem[(int)op.aj * WARP_SIZE + lane];
            smem[(int)op.ai * WARP_SIZE + lane] = a0 & b0;
            smem[(int)op.aj * WARP_SIZE + lane] = a0 | b0;
            uint32_t a1 = smem[(int)op.bi * WARP_SIZE + lane], b1 = smem[(int)op.bj * WARP_SIZE + lane];
            smem[(int)op.bi * WARP_SIZE + lane] = a1 & b1;
            smem[(int)op.bj * WARP_SIZE + lane] = a1 | b1;
        }
    }
    uint32_t vm = __ldg(&valid_masks[widx]);
    uint8_t ck = __ldg(&check_kinds[widx]);
    uint32_t bad = 0;
    if (ck == 0) {
        for (int b = 0; b < n - 1; b++) bad |= (smem[b * WARP_SIZE + lane] & ~smem[(b + 1) * WARP_SIZE + lane]);
    } else if (ck == 1) {
        int m = n >> 1;
        bad = (n & 1) ? smem[m * WARP_SIZE + lane] : (smem[(m - 1) * WARP_SIZE + lane] | smem[m * WARP_SIZE + lane]);
    } else {
        int m = n >> 1;
        bad = ~((n & 1) ? smem[m * WARP_SIZE + lane] : (smem[(m - 1) * WARP_SIZE + lane] & smem[m * WARP_SIZE + lane]));
    }
    return bad & vm;
}

__device__ __forceinline__ int eval_hot_failures_warp(
    const SymConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const uint32_t *s_hot,
    int hot_words_used,
    const Op *s_ops,
    int op_len,
    uint32_t *smem,
    int early_limit = 999999
) {
    const int lane = threadIdx.x;
    const unsigned full_mask = 0xffffffffu;
    int total = 0;
    for (int base = 0; base < hot_words_used; base += WARP_SIZE) {
        int slot = base + lane;
        int hw = (slot < hot_words_used && slot < cfg.n_words) ? (int)s_hot[slot] : -1;
        uint32_t bad = (hw >= 0 && hw < cfg.n_words)
            ? eval_word_lane(cfg, states_bp, valid_masks, check_kinds, s_ops, op_len, hw, lane, smem)
            : 0u;
        int cnt = __popc(bad);
        for (int off = 16; off > 0; off >>= 1) cnt += __shfl_down_sync(full_mask, cnt, off);
        total += __shfl_sync(full_mask, cnt, 0);
        if (total > early_limit) return total;
    }
    return total;
}

__device__ __forceinline__ int full_verify_warp(
    const SymConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const Op *s_ops,
    int op_len,
    uint32_t *smem,
    int start_offset
) {
    const int lane = threadIdx.x;
    const unsigned full_mask = 0xffffffffu;
    const int nw = cfg.n_words;
    for (int base = 0; base < nw; base += WARP_SIZE) {
        int idx = base + lane;
        uint32_t bad = 0u;
        if (idx < nw) {
            int widx = (idx + start_offset) % nw;
            bad = eval_word_lane(cfg, states_bp, valid_masks, check_kinds, s_ops, op_len, widx, lane, smem);
        }
        unsigned ballot = __ballot_sync(full_mask, bad != 0u);
        if (ballot != 0u) {
            int first_lane = __ffs(ballot) - 1;
            return (base + first_lane + start_offset) % nw;
        }
    }
    return -1;
}

__device__ __forceinline__ bool is_valid_warp(
    const SymConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const uint32_t *s_hot,
    int hot_words_used,
    const Op *s_ops,
    int op_len,
    uint32_t *smem,
    int &fail_widx,
    int start_offset
) {
    const int lane = threadIdx.x;
    const unsigned full_mask = 0xffffffffu;
    const int nw = cfg.n_words;
    fail_widx = -1;
    for (int base = 0; base < hot_words_used; base += WARP_SIZE) {
        int slot = base + lane;
        int hw = (slot < hot_words_used && slot < nw) ? (int)s_hot[slot] : -1;
        uint32_t bad0 = (hw >= 0 && hw < nw)
            ? eval_word_lane(cfg, states_bp, valid_masks, check_kinds, s_ops, op_len, hw, lane, smem)
            : 0u;
        if (__any_sync(full_mask, bad0 != 0u)) return false;
    }
    if (nw <= hot_words_used) return true;
    int fw = full_verify_warp(cfg, states_bp, valid_masks, check_kinds, s_ops, op_len, smem, start_offset);
    if (fw >= 0) {
        fail_widx = fw;
        return false;
    }
    return true;
}

__device__ void sweep_dead_ops_warp(
    const SymConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    uint32_t *s_hot,
    int hot_words_used,
    Op *s_cur,
    Op *s_cand,
    int &cur_len,
    uint32_t *smem,
    uint64_t &rng
) {
    const int lane = threadIdx.x;
    int idx = cur_len;
    while (idx > 0) {
        idx--;
        for (int k = lane; k < cur_len - 1; k += WARP_SIZE) {
            s_cand[k] = s_cur[k < idx ? k : (k + 1)];
        }
        __syncwarp();
        int fail_widx = -1;
        bool ok = is_valid_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, hot_words_used, s_cand, cur_len - 1, smem, fail_widx, 0);
        if (ok) {
            cur_len--;
            for (int k = lane; k < cur_len; k += WARP_SIZE) s_cur[k] = s_cand[k];
            __syncwarp();
        } else if (fail_widx >= 0 && lane == 0) {
            int slot = rng_int(rng, hot_words_used);
            s_hot[slot] = (uint32_t)fail_widx;
        }
    }
}

__device__ int collect_crit_ops(const SymConfig &cfg, const Op *ops, int clen, int *crit_idx) {
    uint8_t wl[MAX_N];
    for (int w = 0; w < cfg.n; w++) wl[w] = cfg.pref_wl[w];
    uint8_t op_ly[MAX_OPS];
    uint8_t max_ly = cfg.pref_base_d;
    for (int k = 0; k < clen; k++) {
        Op o = ops[k];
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
    int n_crit = 0;
    for (int k = clen - 1; k >= 0; k--) {
        uint64_t m = ops[k].mask();
        if ((m & crit_w) != 0ULL && op_ly[k] + 3 >= max_ly) {
            if (n_crit < 64) crit_idx[n_crit++] = k;
            crit_w |= m;
        }
    }
    return n_crit;
}

__device__ void ruin_from_base(
    const SymConfig &cfg,
    const Op *base, int base_len, int base_ce, int base_depth,
    const Op *catalog,
    Op *out, int &out_len, int &target_ce,
    uint64_t &rng,
    int bid
) {
    out_len = base_len;
    for (int i = 0; i < base_len; i++) out[i] = base[i];
    if (out_len <= 2) {
        target_ce = base_ce;
        return;
    }

    if (cfg.depth_snap && base_depth > cfg.max_depth) {
        int island_slack = 0;
        if (cfg.ce_slack > 0) {
            int r_sl = bid % 5;
            if (r_sl == 0) island_slack = 0;
            else if (r_sl <= 2) island_slack = cfg.ce_slack;
            else island_slack = 1 + rng_int(rng, cfg.ce_slack);
        }
        target_ce = base_ce + island_slack;

        // 50% of depth-snap islands ((bid & 8) != 0) use SOFT-DEPTH SQUEEZE:
        // start from valid base (f == 0) with optional slack inserts/perturbations,
        // and squeeze late gates down via energy penalty without hard-destroying validity!
        if ((bid & 8) != 0) {
            int cur_ce = base_ce;
            // Optional 1..2 critical-path swaps or slack insertions for basin diversity
            int n_ins = (island_slack > 0) ? (1 + rng_int(rng, island_slack > 4 ? 4 : island_slack)) : 0;
            int guard = 0;
            while (n_ins > 0 && cur_ce < target_ce && out_len + 1 < cfg.cap_ops && guard++ < 32) {
                Op q = (cfg.sym && (target_ce - cur_ce == 1))
                    ? make_center_op(rng_int(rng, cfg.n / 2), cfg.n)
                    : catalog[rng_int(rng, cfg.catalog_len)];
                if (cur_ce + q.nce() > target_ce) continue;
                int ins = rng_int(rng, out_len + 1);
                for (int k = out_len; k > ins; k--) out[k] = out[k - 1];
                out[ins] = q;
                if (ops_depth_dev(cfg, out, out_len + 1) <= base_depth) {
                    out_len++;
                    cur_ce += q.nce();
                    n_ins--;
                } else {
                    for (int k = ins; k < out_len; k++) out[k] = out[k + 1];
                }
            }
            // Drop 1..2 late/critical ops on 50% of soft restarts to kick out of local minima
            if (rng_int(rng, 2) == 0 && out_len > 6) {
                int crit[64];
                int nc = collect_crit_ops(cfg, out, out_len, crit);
                int kdrop = 1 + rng_int(rng, 2);
                for (int t = 0; t < kdrop && out_len > 4; t++) {
                    int pos = (nc > 0 && rng_int(rng, 100) < 75) ? crit[rng_int(rng, nc)] : rng_int(rng, out_len);
                    if (pos >= out_len) pos = rng_int(rng, out_len);
                    for (int k = pos; k < out_len - 1; k++) out[k] = out[k + 1];
                    out_len--;
                }
            }
            return;
        }

        // HARD-DEPTH-RUIN ((bid & 8) == 0): strip every gate exceeding max_depth so the island starts
        // STRICTLY inside D <= max_depth, then refill up to target_ce keeping D <= max_depth!

        // 1. Strip any gate that pushes any wire past cfg.max_depth (plus 0..2 extra random ops for diversity)
        uint8_t wl[MAX_N];
        for (int w = 0; w < cfg.n; w++) wl[w] = cfg.pref_wl[w];
        uint8_t dropped[64];
        int nd = 0;
        int kept_len = 0;
        int cur_ce = cfg.pref_len;
        for (int k = 0; k < out_len; k++) {
            Op o = out[k];
            uint8_t ly1 = (wl[o.ai] > wl[o.aj] ? wl[o.ai] : wl[o.aj]) + 1;
            uint8_t ly2 = (cfg.sym && o.nce() == 2)
                ? ((wl[o.bi] > wl[o.bj] ? wl[o.bi] : wl[o.bj]) + 1) : 0;
            uint8_t ly = (ly1 > ly2) ? ly1 : ly2;
            if (ly > cfg.max_depth) {
                if (nd + 2 <= 64) { dropped[nd++] = o.ai; dropped[nd++] = o.aj; }
                continue;
            }
            out[kept_len++] = o;
            wl[o.ai] = wl[o.aj] = ly1;
            if (cfg.sym && o.nce() == 2) wl[o.bi] = wl[o.bj] = ly2;
            cur_ce += o.nce();
        }
        out_len = kept_len;

        // Optional small random perturbation (drop 1..2 extra ops on 50% of restarts for basin diversity)
        if (rng_int(rng, 2) == 0 && out_len > 6) {
            int extra = 1 + rng_int(rng, 2);
            for (int t = 0; t < extra && out_len > 4; t++) {
                int pos = rng_int(rng, out_len);
                Op o = out[pos];
                if (nd + 2 <= 64) { dropped[nd++] = o.ai; dropped[nd++] = o.aj; }
                cur_ce -= o.nce();
                for (int k = pos; k < out_len - 1; k++) out[k] = out[k + 1];
                out_len--;
            }
        }

        // 2. Refill up to target_ce while STRICTLY keeping ops_depth_dev <= cfg.max_depth!
        int guard = 0;
        while (cur_ce < target_ce && out_len + 1 < cfg.cap_ops && guard++ < 64) {
            Op q;
            if (cfg.sym && (target_ce - cur_ce == 1)) {
                q = make_center_op(rng_int(rng, cfg.n / 2), cfg.n);
            } else if (nd >= 2 && rng_int(rng, 100) < 70) {
                int w1 = dropped[rng_int(rng, nd)];
                int w2 = (rng_int(rng, 100) < 65) ? dropped[rng_int(rng, nd)] : rng_int(rng, cfg.n);
                if (w1 == w2) continue;
                q = cfg.sym ? make_sym_even(w1, w2, cfg.n) : make_single(w1, w2);
            } else {
                q = catalog[rng_int(rng, cfg.catalog_len)];
            }
            if (cur_ce + q.nce() > target_ce) continue;
            int ins = rng_int(rng, out_len + 1);
            for (int k = out_len; k > ins; k--) out[k] = out[k - 1];
            out[ins] = q;
            if (ops_depth_dev(cfg, out, out_len + 1) <= cfg.max_depth) {
                out_len++;
                cur_ce += q.nce();
            } else {
                for (int k = ins; k < out_len; k++) out[k] = out[k + 1];
            }
        }
        return;
    }

    // Size-reduction ruin!
    int drop = 1;
    if (cfg.sym) {
        // Half of symmetric islands chase -2 CE (1 symmetric pair), half chase -1 CE (parity flip via center op)
        drop = ((bid & 1) == 0) ? 2 : 1;
    } else {
        // 10% of asymmetric islands aggressively chase -2 CE
        drop = (rng_int(rng, 10) == 0 && base_len > 6) ? 2 : 1;
    }
    target_ce = base_ce - drop;
    if (target_ce < cfg.pref_len + 2) target_ce = cfg.pref_len + 2;

    int ruin_style = rng_int(rng, 100);
    int cur_ce = base_ce;

    if (ruin_style < 35) {
        // Style 1: Clean minimal deletion (1..2 ops) + optional single swap
        while (cur_ce > target_ce && out_len > 2) {
            int pos = rng_int(rng, out_len);
            if (cfg.sym && (cur_ce - target_ce == 1)) {
                // Prefer deleting a center op if one exists
                int found_c = -1;
                for (int tries = 0; tries < 12; tries++) {
                    int idx = rng_int(rng, out_len);
                    if (out[idx].nce() == 1) { found_c = idx; break; }
                }
                if (found_c >= 0) pos = found_c;
            }
            cur_ce -= out[pos].nce();
            for (int k = pos; k < out_len - 1; k++) out[k] = out[k + 1];
            out_len--;
        }
        // If sym deleted a 2-CE pair when chasing -1, fill 1 center op so we use the full target_ce budget!
        if (cfg.sym && cur_ce + 1 == target_ce && out_len + 1 < cfg.cap_ops) {
            int ins = rng_int(rng, out_len + 1);
            Op c = make_center_op(rng_int(rng, cfg.n / 2), cfg.n);
            for (int k = out_len; k > ins; k--) out[k] = out[k - 1];
            out[ins] = c;
            out_len++;
            cur_ce += 1;
        }
        if (rng_int(rng, 2) == 0 && out_len >= 4) {
            int a = rng_int(rng, out_len), b = rng_int(rng, out_len);
            if (a != b) { Op t = out[a]; out[a] = out[b]; out[b] = t; }
        }
    } else if (ruin_style < 70) {
        // Style 2: Multi-gate ruin-and-reinsert (2..4 gates / 1..2 symmetric pairs)
        int k_del = cfg.sym ? (2 + rng_int(rng, 2)) : (2 + rng_int(rng, 4)); // 2..3 pairs or 2..5 single gates
        if (k_del >= out_len - 1) k_del = 2;
        uint8_t touched[32];
        int nt = 0;
        for (int t = 0; t < k_del && out_len > 2; t++) {
            int pos = rng_int(rng, out_len);
            Op o = out[pos];
            if (nt + 2 <= 32) { touched[nt++] = o.ai; touched[nt++] = o.aj; }
            cur_ce -= o.nce();
            for (int k = pos; k < out_len - 1; k++) out[k] = out[k + 1];
            out_len--;
        }
        while (cur_ce > target_ce && out_len > 2) {
            int pos = rng_int(rng, out_len);
            cur_ce -= out[pos].nce();
            for (int k = pos; k < out_len - 1; k++) out[k] = out[k + 1];
            out_len--;
        }
        // Reinsert wire-coupled ops up to target_ce!
        int guard = 0;
        while (cur_ce < target_ce && out_len + 1 < cfg.cap_ops && guard++ < 16) {
            Op q;
            if (cfg.sym && (target_ce - cur_ce == 1)) {
                q = make_center_op(rng_int(rng, cfg.n / 2), cfg.n);
            } else if (nt >= 2 && rng_int(rng, 100) < 75) {
                int w1 = touched[rng_int(rng, nt)];
                int w2 = (rng_int(rng, 100) < 75) ? touched[rng_int(rng, nt)] : rng_int(rng, cfg.n);
                if (w1 == w2) continue;
                q = cfg.sym ? make_sym_even(w1, w2, cfg.n) : make_single(w1, w2);
            } else {
                q = catalog[rng_int(rng, cfg.catalog_len)];
            }
            if (cur_ce + q.nce() <= target_ce) {
                int ins = rng_int(rng, out_len + 1);
                for (int k = out_len; k > ins; k--) out[k] = out[k - 1];
                out[ins] = q;
                out_len++;
                cur_ce += q.nce();
            }
        }
    } else {
        // Style 3: Local Window Ruin (3..6 contiguous/overlapping gates / 2..3 pairs)
        int win = cfg.sym ? (2 + rng_int(rng, 2)) : (3 + rng_int(rng, 4));
        if (win >= out_len - 1) win = 2;
        int start = rng_int(rng, out_len - win + 1);
        uint8_t touched[32];
        int nt = 0;
        for (int t = 0; t < win; t++) {
            Op o = out[start];
            if (nt + 2 <= 32) { touched[nt++] = o.ai; touched[nt++] = o.aj; }
            cur_ce -= o.nce();
            for (int k = start; k < out_len - 1; k++) out[k] = out[k + 1];
            out_len--;
        }
        while (cur_ce > target_ce && out_len > 2) {
            int pos = rng_int(rng, out_len);
            cur_ce -= out[pos].nce();
            for (int k = pos; k < out_len - 1; k++) out[k] = out[k + 1];
            out_len--;
        }
        int guard = 0;
        while (cur_ce < target_ce && out_len + 1 < cfg.cap_ops && guard++ < 20) {
            Op q;
            if (cfg.sym && (target_ce - cur_ce == 1)) {
                q = make_center_op(rng_int(rng, cfg.n / 2), cfg.n);
            } else if (nt >= 2 && rng_int(rng, 100) < 85) {
                int w1 = touched[rng_int(rng, nt)];
                int w2 = touched[rng_int(rng, nt)];
                if (w1 == w2) continue;
                q = cfg.sym ? make_sym_even(w1, w2, cfg.n) : make_single(w1, w2);
            } else {
                q = catalog[rng_int(rng, cfg.catalog_len)];
            }
            if (cur_ce + q.nce() <= target_ce) {
                int span = (out_len - start > 6) ? 6 : (out_len - start + 1);
                int ins = start + rng_int(rng, span > 0 ? span : 1);
                if (ins > out_len) ins = out_len;
                for (int k = out_len; k > ins; k--) out[k] = out[k - 1];
                out[ins] = q;
                out_len++;
                cur_ce += q.nce();
            }
        }
    }
}

__global__ void sym64_kernel(
    SymConfig cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const Op *__restrict__ catalog,
    IslandState *islands,
    int steps_per_launch,
    int restart_stall
) {
    extern __shared__ uint32_t dyn_smem[];
    uint32_t *smem = dyn_smem;
    Op *s_cur = (Op *)(smem + cfg.n * WARP_SIZE);
    Op *s_cand = s_cur + cfg.cap_ops;
    uint32_t *s_hot = (uint32_t *)(s_cand + cfg.cap_ops);

    const int bid = blockIdx.x;
    const int lane = threadIdx.x;
    const unsigned full_mask = 0xffffffffu;
    IslandState *st = &islands[bid];

    // Determine whether this island runs Valid-Manifold Surfing or Ruin-and-Repair SA
    const bool is_surf = (cfg.engine_mode == 2) || (cfg.engine_mode == 0 && ((bid & 3) == 3));
    const int hot_words_used = (cfg.hot_passes == 2 && cfg.n_words > WARP_SIZE && (bid & 1)) ? MAX_HOT : WARP_SIZE;

    int cur_len = 0, cur_energy = 0, target_ce = 0;
    if (lane == 0) {
        cur_len = st->cur_len;
        cur_energy = st->cur_energy;
        target_ce = st->target_ce;
    }
    cur_len = __shfl_sync(full_mask, cur_len, 0);
    cur_energy = __shfl_sync(full_mask, cur_energy, 0);
    target_ce = __shfl_sync(full_mask, target_ce, 0);
    for (int i = lane; i < cur_len; i += WARP_SIZE) s_cur[i] = st->cur[i];
    s_hot[lane] = st->hot_words[lane];
    if (hot_words_used > WARP_SIZE) s_hot[WARP_SIZE + lane] = st->hot_words[WARP_SIZE + lane];
    __syncwarp();

    if (is_surf) {
        // ============================================================
        // VALID-MANIFOLD SURFING ISLAND (F == 0 exact + dead-gate sweep)
        // ============================================================
        const uint32_t esc_rates[4] = {400, 900, 1800, 3600};
        const uint32_t escape_rate = esc_rates[(bid >> 2) & 3];
        const int two_mut_pct = ((bid >> 4) & 3) * 10 + 15;

        for (int step = 0; step < steps_per_launch; step++) {
            int cand_len = cur_len;
            int skip = 0;
            for (int i = lane; i < cur_len; i += WARP_SIZE) s_cand[i] = s_cur[i];
            __syncwarp();
            if (lane == 0) {
                uint64_t &rng = st->rng;
                int clen = cur_len;

                int cur_ce_now = ops_ce_dev(cfg, s_cur, cur_len);
                int cur_d_now = (cfg.max_depth < 999) ? ops_depth_dev(cfg, s_cur, cur_len) : 0;
                bool over_d = (cfg.max_depth < 999 && cur_d_now > cfg.max_depth);

                int crit[64];
                int nc = (over_d || cfg.depth_snap) ? collect_crit_ops(cfg, s_cand, clen, crit) : 0;
                auto pick_a = [&]() -> int {
                    if (nc > 0 && rng_int(rng, 100) < (over_d ? 70 : 45)) {
                        int ci = crit[rng_int(rng, nc)];
                        if (ci < clen) return ci;
                    }
                    return rng_int(rng, clen);
                };

                int applied = 0;
                int sr = rng_int(rng, 100);
                if (!over_d && sr < 14 && clen >= 3) {
                    // 2-to-1 atomic contraction
                    int a = rng_int(rng, clen - 1);
                    uint64_t ma = s_cand[a].mask();
                    int b = -1;
                    int lim = (a + 24 < clen) ? (a + 24) : clen;
                    for (int k = a + 1; k < lim; k++) if (s_cand[k].mask() & ma) { b = k; break; }
                    if (b < 0) b = a + 1 + rng_int(rng, clen - 1 - a);
                    Op oa = s_cand[a], ob = s_cand[b];
                    uint8_t ws[4] = {oa.ai, oa.aj, ob.ai, ob.aj};
                    int w1 = ws[rng_int(rng, 4)];
                    int w2 = (rng_int(rng, 100) < 70) ? ws[rng_int(rng, 4)] : rng_int(rng, cfg.n);
                    if (w1 != w2) {
                        Op rep = cfg.sym ? make_sym_even(w1, w2, cfg.n) : make_single(w1, w2);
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
                } else if (cfg.sym && sr < 22 && clen >= 2 && clen + 1 < cfg.cap_ops) {
                    // Symmetric parity morph: pair (2 CE) <-> 2 center ops (2 CE) or pair -> center (-1 CE)
                    int a = rng_int(rng, clen);
                    if (s_cand[a].nce() == 2) {
                        if (rng_int(rng, 2) == 0) {
                            s_cand[a] = make_center_op(rng_int(rng, cfg.n / 2), cfg.n);
                            applied = 1;
                        } else {
                            Op c1 = make_center_op(rng_int(rng, cfg.n / 2), cfg.n);
                            Op c2 = make_center_op(rng_int(rng, cfg.n / 2), cfg.n);
                            s_cand[a] = c1;
                            int ins = rng_int(rng, clen + 1);
                            for (int k = clen; k > ins; k--) s_cand[k] = s_cand[k - 1];
                            s_cand[ins] = c2;
                            clen++;
                            applied = 1;
                        }
                    }
                }

                if (!applied) {
                    int nmut = (rng_int(rng, 100) < two_mut_pct) ? 2 : 1;
                    int del_pct = over_d ? 5 : ((cur_ce_now > st->base_ce) ? 38 : 20);
                    for (int mi = 0; mi < nmut; mi++) {
                        if (clen <= 1) break;
                        int r = rng_int(rng, 100);
                        if (r < del_pct) {
                            int a = over_d ? pick_a() : rng_int(rng, clen);
                            for (int k = a; k < clen - 1; k++) s_cand[k] = s_cand[k + 1];
                            clen--;
                            applied = 1;
                        } else if (r < 48) {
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
                        } else if (r < 68) {
                            int a = pick_a(), b = rng_int(rng, clen);
                            if (a != b) {
                                Op op = s_cand[a];
                                if (a < b) { for (int k = a; k < b; k++) s_cand[k] = s_cand[k + 1]; }
                                else { for (int k = a; k > b; k--) s_cand[k] = s_cand[k - 1]; }
                                s_cand[b] = op;
                                applied = 1;
                            }
                        } else if (r < 84) {
                            int a = pick_a();
                            Op p = s_cand[a];
                            int nw = rng_int(rng, cfg.n);
                            int ni = (splitmix64(rng) & 1) ? nw : p.ai;
                            int nj = (ni == nw) ? p.aj : nw;
                            if (ni != nj) {
                                Op q = cfg.sym ? make_sym_even(ni, nj, cfg.n) : make_single(ni, nj);
                                if (q.to_u32() != p.to_u32()) { s_cand[a] = q; applied = 1; }
                            }
                        } else {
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
                        }
                    }
                }

                int ce_cap = st->base_ce + (cfg.depth_snap ? (cfg.ce_slack + 4) : 4);
                if (!applied || clen == 0 || ops_ce_dev(cfg, s_cand, clen) > ce_cap) {
                    skip = 1;
                } else if (cfg.max_depth < 999) {
                    int nd = ops_depth_dev(cfg, s_cand, clen);
                    int cap_d = cfg.depth_snap ? ((cur_d_now > cfg.max_depth) ? cur_d_now : (cfg.max_depth + 1)) : (cfg.max_depth + 1);
                    if (nd > cap_d) skip = 1;
                }
                cand_len = clen;
                st->stall_steps++;
            }

            skip = __shfl_sync(full_mask, skip, 0);
            if (!skip) {
                cand_len = __shfl_sync(full_mask, cand_len, 0);
                int start_off = (lane == 0) ? rng_int(st->rng, cfg.n_words) : 0;
                start_off = __shfl_sync(full_mask, start_off, 0);
                __syncwarp();
                int fail_widx = -1;
                bool ok = is_valid_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, hot_words_used, s_cand, cand_len, smem, fail_widx, start_off);
                if (ok) {
                    int need_sweep = 0;
                    for (int i = lane; i < cand_len; i += WARP_SIZE) s_cur[i] = s_cand[i];
                    __syncwarp();
                    cur_len = cand_len;
                    if (lane == 0) {
                        st->accepts++;
                        int ce = ops_ce_dev(cfg, s_cur, cur_len);
                        int cd = ops_depth_dev(cfg, s_cur, cur_len);
                        bool good = (ce < st->base_ce) || (cd < st->base_depth) || (ce == st->base_ce && cd <= cfg.max_depth && cd < st->base_depth);
                        if (good) need_sweep = 1;
                    }
                    cur_len = __shfl_sync(full_mask, cur_len, 0);
                    if (__shfl_sync(full_mask, need_sweep, 0)) {
                        sweep_dead_ops_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, hot_words_used, s_cur, s_cand, cur_len, smem, st->rng);
                        if (lane == 0) {
                            int ce = ops_ce_dev(cfg, s_cur, cur_len);
                            int cd = ops_depth_dev(cfg, s_cur, cur_len);
                            st->found_len = cur_len;
                            st->found_ce = ce;
                            st->found_depth = cd;
                            for (int i = 0; i < cur_len; i++) st->found[i] = s_cur[i];
                            st->found_flag = 1;
                            bool better_base;
                            if (cfg.depth_snap) {
                                int cd_over = (cd > cfg.max_depth) ? 1 : 0;
                                int bd_over = (st->base_depth > cfg.max_depth) ? 1 : 0;
                                better_base = (cd_over < bd_over)
                                    || (cd_over == bd_over && (cd_over ? (cd < st->base_depth || (cd == st->base_depth && ce < st->base_ce))
                                                                       : (ce < st->base_ce || (ce == st->base_ce && cd < st->base_depth))));
                            } else {
                                int cd_over = (cd > cfg.max_depth) ? 1 : 0;
                                int bd_over = (st->base_depth > cfg.max_depth) ? 1 : 0;
                                better_base = (cd_over < bd_over)
                                    || (cd_over == bd_over && (ce < st->base_ce || (ce == st->base_ce && cd < st->base_depth)));
                            }
                            if (better_base) {
                                st->base_len = cur_len;
                                st->base_ce = ce;
                                st->base_depth = cd;
                                for (int i = 0; i < cur_len; i++) st->base_valid[i] = s_cur[i];
                            }
                        }
                    }
                } else if (fail_widx >= 0 && lane == 0) {
                    int pinned = (bid & 32) ? (cfg.witness_words < hot_words_used ? cfg.witness_words : hot_words_used / 2) : 0;
                    int slot = pinned + (st->hot_injects % (hot_words_used - pinned));
                    s_hot[slot] = (uint32_t)fail_widx;
                    st->hot_injects++;
                }
                __syncwarp();
            }

            // Valid duplicate-gate escape staying F==0
            int do_esc = 0;
            if (lane == 0 && st->stall_steps >= escape_rate) {
                st->stall_steps = 0;
                int cur_ce = ops_ce_dev(cfg, s_cur, cur_len);
                int ce_cap = st->base_ce + (cfg.depth_snap ? (cfg.ce_slack + 3) : 3);
                if (cur_len > 0 && cur_len + 1 < cfg.cap_ops && cur_ce < ce_cap) {
                    int pos = rng_int(st->rng, cur_len);
                    Op dup = s_cur[pos];
                    if (cur_ce + dup.nce() <= ce_cap) {
                        for (int k = cur_len; k > pos; k--) s_cand[k] = s_cur[k - 1];
                        for (int k = 0; k < pos; k++) s_cand[k] = s_cur[k];
                        s_cand[pos] = dup;
                        int nd = (cfg.max_depth < 999) ? ops_depth_dev(cfg, s_cand, cur_len + 1) : 0;
                        int cap_d = cfg.depth_snap ? ((st->base_depth > cfg.max_depth) ? st->base_depth : (cfg.max_depth + 1)) : (cfg.max_depth + 1);
                        if (cfg.max_depth >= 999 || nd <= cap_d) {
                            for (int k = 0; k <= cur_len; k++) s_cur[k] = s_cand[k];
                            cur_len++;
                            do_esc = 1;
                        }
                    }
                }
            }
            if (__shfl_sync(full_mask, do_esc, 0)) {
                cur_len = __shfl_sync(full_mask, cur_len, 0);
                __syncwarp();
            }
        }
        __syncwarp();

        if (lane == 0) {
            st->cur_len = cur_len;
        }
        for (int i = lane; i < cur_len; i += WARP_SIZE) st->cur[i] = s_cur[i];
        st->hot_words[lane] = s_hot[lane];
        if (hot_words_used > WARP_SIZE) st->hot_words[WARP_SIZE + lane] = s_hot[WARP_SIZE + lane];
        return;
    }

    // =========================================================================
    // RUIN-AND-REPAIR SA + MULTI-GATE RUIN + CEGIS-ON-GPU + DEAD-GATE SWEEPER
    // =========================================================================
    const int init_temps[8] = {0, 1, 2, 3, 4, 6, 8, 12};
    const int base_max_uphill = init_temps[(bid >> 1) & 7];
    const int two_mut_pct = ((bid >> 4) & 3) * 10 + 10; // 10, 20, 30, 40%
    const bool soft_depth = cfg.depth_snap && ((bid & 8) != 0);
    const int slope = soft_depth ? (1 + ((bid >> 5) & 3)) : (cfg.depth_snap && (bid & 16) ? 1 : 0);
    const int depth_pen = soft_depth ? (4 + (((bid >> 4) & 3) * 4)) : (cfg.depth_snap ? (slope ? 3 : 10) : 40);

    if (cur_energy < 0) {
        int f0 = eval_hot_failures_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, hot_words_used, s_cur, cur_len, smem);
        int late = 0;
        int d0 = (cfg.max_depth < 999) ? ops_depth_dev(cfg, s_cur, cur_len, &late) : 0;
        int over0 = (cfg.max_depth < 999 && d0 > cfg.max_depth) ? (d0 - cfg.max_depth) : 0;
        cur_energy = f0 + depth_pen * over0 + slope * late;
    }

    for (int step = 0; step < steps_per_launch; step++) {
        int did_restart = 0;
        if (lane == 0 && st->stall_steps >= (uint32_t)restart_stall) {
            st->stall_steps = 0;
            st->restart_age = 0;
            ruin_from_base(cfg, st->base_valid, st->base_len, st->base_ce, st->base_depth, catalog, s_cur, cur_len, target_ce, st->rng, bid);
            did_restart = 1;
        }
        if (__shfl_sync(full_mask, did_restart, 0)) {
            cur_len = __shfl_sync(full_mask, cur_len, 0);
            target_ce = __shfl_sync(full_mask, target_ce, 0);
            __syncwarp();
            int f0 = eval_hot_failures_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, hot_words_used, s_cur, cur_len, smem);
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
        int eff_uphill = 0;
        for (int i = lane; i < cur_len; i += WARP_SIZE) s_cand[i] = s_cur[i];
        __syncwarp();
        if (lane == 0) {
            uint64_t &rng = st->rng;
            int clen = cur_len;

            // Adaptive cooling: warm in first 60% of stall window, pure quench in last 40%!
            uint32_t age = st->stall_steps;
            uint32_t warm_lim = (uint32_t)((restart_stall * 3) / 5);
            if (base_max_uphill == 0 || age >= warm_lim) {
                eff_uphill = 0;
            } else {
                int scaled = (int)((uint64_t)base_max_uphill * (warm_lim - age) / warm_lim);
                eff_uphill = (scaled < 1) ? 1 : scaled;
            }

            int crit[64];
            int nc = 0;
            if (cfg.depth_snap && rng_int(rng, 100) < (soft_depth ? 75 : 55)) {
                nc = collect_crit_ops(cfg, s_cand, clen, crit);
            }
            auto pick_a = [&]() -> int {
                if (nc > 0) {
                    int ci = crit[rng_int(rng, nc)];
                    if (ci < clen) return ci;
                }
                return rng_int(rng, clen);
            };

            int cur_ce = ops_ce_dev(cfg, s_cand, clen);
            int nmut = (rng_int(rng, 100) < two_mut_pct) ? 2 : 1;
            int applied = 0;

            for (int mi = 0; mi < nmut; mi++) {
                if (clen < 2) break;
                int r = rng_int(rng, 100);
                if (r < 26) {
                    // Half-op wire rewiring
                    int a = pick_a();
                    Op p = s_cand[a];
                    int nw = rng_int(rng, cfg.n);
                    int ni = (splitmix64(rng) & 1) ? nw : p.ai;
                    int nj = (ni == nw) ? p.aj : nw;
                    if (ni != nj) {
                        Op q = cfg.sym ? make_sym_even(ni, nj, cfg.n) : make_single(ni, nj);
                        if (q.to_u32() != p.to_u32() && cur_ce - p.nce() + q.nce() <= target_ce) {
                            cur_ce = cur_ce - p.nce() + q.nce();
                            s_cand[a] = q;
                            applied = 1;
                        }
                    }
                } else if (r < 46) {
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
                } else if (r < 66) {
                    // Slide op
                    int a = pick_a(), b = rng_int(rng, clen);
                    if (a != b) {
                        Op op = s_cand[a];
                        if (a < b) { for (int k = a; k < b; k++) s_cand[k] = s_cand[k + 1]; }
                        else { for (int k = a; k > b; k--) s_cand[k] = s_cand[k - 1]; }
                        s_cand[b] = op;
                        applied = 1;
                    }
                } else if (r < 80) {
                    // Cross two disjoint ops
                    int a = pick_a(), b = rng_int(rng, clen);
                    if (a != b) {
                        int i1 = s_cand[a].ai, j1 = s_cand[a].aj, i2 = s_cand[b].ai, j2 = s_cand[b].aj;
                        if (i1 != i2 && i1 != j2 && j1 != i2 && j1 != j2) {
                            int flip = (int)(splitmix64(rng) & 1);
                            int x = flip ? j2 : i2, y = flip ? i2 : j2;
                            Op qa = cfg.sym ? make_sym_even(i1, x, cfg.n) : make_single(i1, x);
                            Op qb = cfg.sym ? make_sym_even(j1, y, cfg.n) : make_single(j1, y);
                            int dce = qa.nce() + qb.nce() - s_cand[a].nce() - s_cand[b].nce();
                            if (cur_ce + dce <= target_ce) {
                                cur_ce += dce;
                                s_cand[a] = qa;
                                s_cand[b] = qb;
                                applied = 1;
                            }
                        }
                    }
                } else if (r < 90) {
                    // Full catalog replace
                    int a = pick_a();
                    Op p = s_cand[a];
                    Op q = catalog[rng_int(rng, cfg.catalog_len)];
                    if (q.to_u32() != p.to_u32() && cur_ce - p.nce() + q.nce() <= target_ce) {
                        cur_ce = cur_ce - p.nce() + q.nce();
                        s_cand[a] = q;
                        applied = 1;
                    }
                } else if (r < 95 && cur_ce < target_ce && clen + 1 < cfg.cap_ops) {
                    // Insert an op when below target_ce budget (essential after hard-depth-ruin!)
                    Op q = (cfg.sym && (target_ce - cur_ce == 1))
                        ? make_center_op(rng_int(rng, cfg.n / 2), cfg.n)
                        : catalog[rng_int(rng, cfg.catalog_len)];
                    if (cur_ce + q.nce() <= target_ce) {
                        int ins = rng_int(rng, clen + 1);
                        for (int k = clen; k > ins; k--) s_cand[k] = s_cand[k - 1];
                        s_cand[ins] = q;
                        clen++;
                        cur_ce += q.nce();
                        applied = 1;
                    }
                } else if (r < 95 && cfg.sym) {
                    // Symmetric pair <-> 2 center-op morph (keeps CE exact!) or insert center op if slack
                    if (cur_ce < target_ce && clen + 1 < cfg.cap_ops) {
                        Op q = (target_ce - cur_ce >= 2 && rng_int(rng, 2) == 0)
                            ? catalog[rng_int(rng, cfg.catalog_len)]
                            : make_center_op(rng_int(rng, cfg.n / 2), cfg.n);
                        if (cur_ce + q.nce() <= target_ce) {
                            int ins = rng_int(rng, clen + 1);
                            for (int k = clen; k > ins; k--) s_cand[k] = s_cand[k - 1];
                            s_cand[ins] = q;
                            clen++;
                            cur_ce += q.nce();
                            applied = 1;
                        }
                    } else if (rng_int(rng, 2) == 0 && clen + 1 < cfg.cap_ops) {
                        // Replace 1 pair (2 CE) with 2 center ops (2 CE)
                        int a = rng_int(rng, clen);
                        if (s_cand[a].nce() == 2) {
                            Op c1 = make_center_op(rng_int(rng, cfg.n / 2), cfg.n);
                            Op c2 = make_center_op(rng_int(rng, cfg.n / 2), cfg.n);
                            s_cand[a] = c1;
                            int ins = rng_int(rng, clen + 1);
                            for (int k = clen; k > ins; k--) s_cand[k] = s_cand[k - 1];
                            s_cand[ins] = c2;
                            clen++;
                            applied = 1;
                        }
                    } else {
                        // Merge 2 center ops into 1 pair (2 CE -> 2 CE)
                        int c1 = -1, c2 = -1;
                        for (int tries = 0; tries < 10; tries++) {
                            int idx = rng_int(rng, clen);
                            if (s_cand[idx].nce() == 1) {
                                if (c1 < 0) c1 = idx;
                                else if (idx != c1) { c2 = idx; break; }
                            }
                        }
                        if (c1 >= 0 && c2 >= 0) {
                            if (c1 > c2) { int t = c1; c1 = c2; c2 = t; }
                            Op q = catalog[rng_int(rng, cfg.catalog_len)];
                            if (q.nce() == 2) {
                                s_cand[c1] = q;
                                for (int k = c2; k < clen - 1; k++) s_cand[k] = s_cand[k + 1];
                                clen--;
                                applied = 1;
                            }
                        }
                    }
                } else {
                    // Swap two random ops
                    int a = pick_a(), b = rng_int(rng, clen);
                    if (a != b && s_cand[a].to_u32() != s_cand[b].to_u32()) {
                        Op t = s_cand[a]; s_cand[a] = s_cand[b]; s_cand[b] = t;
                        applied = 1;
                    }
                }
            }

            if (!applied || cur_ce > target_ce) {
                skip = 1;
            } else if (cfg.max_depth < 999) {
                cand_d = ops_depth_dev(cfg, s_cand, clen, &late);
                int d_cap = (soft_depth && st->base_depth > cfg.max_depth) ? st->base_depth : cfg.max_depth;
                if (cand_d > d_cap) skip = 1;
            }
            cand_len = clen;
            st->stall_steps++;
            st->restart_age++;
        }

        skip = __shfl_sync(full_mask, skip, 0);
        if (skip) continue;
        cand_len = __shfl_sync(full_mask, cand_len, 0);
        cand_d = __shfl_sync(full_mask, cand_d, 0);
        late = __shfl_sync(full_mask, late, 0);
        eff_uphill = __shfl_sync(full_mask, eff_uphill, 0);
        __syncwarp();

        int over_d = (cfg.max_depth < 999 && cand_d > cfg.max_depth) ? (cand_d - cfg.max_depth) : 0;
        int base_pen = depth_pen * over_d + slope * late;
        int early_lim = cur_energy + eff_uphill - base_pen;
        int f_new = eval_hot_failures_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, hot_words_used, s_cand, cand_len, smem, early_lim);
        int e_new = f_new + base_pen;

        int accept = 0;
        if (lane == 0) {
            if (e_new <= cur_energy) {
                accept = 1;
            } else if (eff_uphill > 0 && e_new <= cur_energy + eff_uphill) {
                int delta = e_new - cur_energy;
                int prob = (delta == 1) ? 16 : (delta == 2 ? 6 : (delta <= 4 ? 2 : 1));
                if (rng_int(st->rng, 100) < prob) accept = 1;
            }
        }
        accept = __shfl_sync(full_mask, accept, 0);

        if (accept) {
            for (int i = lane; i < cand_len; i += WARP_SIZE) s_cur[i] = s_cand[i];
            __syncwarp();
            cur_len = cand_len;
            if (lane == 0) {
                st->accepts++;
                if (e_new < st->min_energy) {
                    st->min_energy = e_new;
                    st->stall_steps = 0;
                }
            }
            cur_energy = e_new;

            int base_d_cur = __shfl_sync(full_mask, st->base_depth, 0);
            if (f_new == 0 && (over_d == 0 || (cfg.depth_snap && cand_d < base_d_cur))) {
                int start_off = (lane == 0) ? rng_int(st->rng, cfg.n_words) : 0;
                start_off = __shfl_sync(full_mask, start_off, 0);
                int fail_w = full_verify_warp(cfg, states_bp, valid_masks, check_kinds, s_cur, cur_len, smem, start_off);
                if (fail_w < 0) {
                    // 100% EXACT VALID SOLUTION! Immediately dead-gate sweep!
                    sweep_dead_ops_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, hot_words_used, s_cur, s_cand, cur_len, smem, st->rng);
                    if (lane == 0) {
                        int ce = ops_ce_dev(cfg, s_cur, cur_len);
                        int cd = ops_depth_dev(cfg, s_cur, cur_len);
                        st->found_len = cur_len;
                        st->found_ce = ce;
                        st->found_depth = cd;
                        for (int i = 0; i < cur_len; i++) st->found[i] = s_cur[i];
                        st->found_flag = 1;
                        st->base_len = cur_len;
                        st->base_ce = ce;
                        st->base_depth = cd;
                        for (int i = 0; i < cur_len; i++) st->base_valid[i] = s_cur[i];
                        st->stall_steps = (uint32_t)restart_stall; // immediately chase next improvement!
                    }
                } else {
                    if (lane == 0) {
                        int pinned = (bid & 32) ? (cfg.witness_words < hot_words_used ? cfg.witness_words : hot_words_used / 2) : 0;
                        int slot = pinned + (st->hot_injects % (hot_words_used - pinned));
                        s_hot[slot] = (uint32_t)fail_w;
                        st->hot_injects++;
                    }
                    __syncwarp();
                    int f_re = eval_hot_failures_warp(cfg, states_bp, valid_masks, check_kinds, s_hot, hot_words_used, s_cur, cur_len, smem);
                    cur_energy = f_re + base_pen;
                    if (lane == 0) {
                        st->min_energy = cur_energy;
                        st->stall_steps = 0;
                    }
                }
            }
        }
    }

    if (lane == 0) {
        st->cur_len = cur_len;
        st->cur_energy = cur_energy;
        st->target_ce = target_ce;
    }
    for (int i = lane; i < cur_len; i += WARP_SIZE) st->cur[i] = s_cur[i];
    st->hot_words[lane] = s_hot[lane];
    if (hot_words_used > WARP_SIZE) st->hot_words[WARP_SIZE + lane] = s_hot[WARP_SIZE + lane];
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

// Host exact verification of seed (catches any bad bin/sym conversion immediately!)
static bool verify_seed_host(int n, int mode, int sym, const std::vector<Op> &ops,
                             const std::vector<uint64_t> &s1, const std::vector<uint64_t> &s2) {
    auto run_set = [&](const std::vector<uint64_t> &src, int ck) -> bool {
        for (size_t start = 0; start < src.size(); start += 64) {
            uint64_t wires[MAX_N] = {};
            size_t end = std::min(start + 64, src.size());
            uint64_t vmask = (end - start == 64) ? ~0ULL : ((1ULL << (end - start)) - 1ULL);
            for (size_t j = start; j < end; j++) {
                for (uint64_t x = src[j]; x; x &= x - 1)
                    wires[__builtin_ctzll(x)] |= 1ULL << (j - start);
            }
            for (const Op &op : ops) {
                uint64_t a0 = wires[op.ai], b0 = wires[op.aj];
                wires[op.ai] = a0 & b0; wires[op.aj] = a0 | b0;
                if (sym && op.nce() == 2) {
                    uint64_t a1 = wires[op.bi], b1 = wires[op.bj];
                    wires[op.bi] = a1 & b1; wires[op.bj] = a1 | b1;
                }
            }
            uint64_t bad = 0;
            if (ck == 0) {
                for (int i = 1; i < n; i++) bad |= wires[i - 1] & ~wires[i];
            } else if (ck == 1) {
                int m = n >> 1;
                bad = (n & 1) ? wires[m] : (wires[m - 1] | wires[m]);
            } else {
                int m = n >> 1;
                bad = ~((n & 1) ? wires[m] : (wires[m - 1] & wires[m]));
            }
            if (bad & vmask) return false;
        }
        return true;
    };
    if (!run_set(s1, mode == 0 ? 0 : 1)) return false;
    if (!s2.empty() && !run_set(s2, 2)) return false;
    return true;
}

// Compute deletion witnesses for BOTH sym=0 and sym=1!
static int prioritize_witnesses(int n, int sym, const std::vector<Op> &ops,
                                std::vector<uint64_t> &states) {
    std::vector<bool> covered(ops.size(), false), chosen(states.size(), false);
    size_t remaining = ops.size();
    for (size_t start = 0; start < states.size() && remaining; start += 64) {
        uint64_t inputs[MAX_N] = {};
        size_t end = std::min(start + 64, states.size());
        uint64_t vmask = (end - start == 64) ? ~0ULL : ((1ULL << (end - start)) - 1ULL);
        for (size_t j = start; j < end; ++j) {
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
                wires[op.ai] = a & b; wires[op.aj] = a | b;
                if (sym && op.nce() == 2) {
                    uint64_t a2 = wires[op.bi], b2 = wires[op.bj];
                    wires[op.bi] = a2 & b2; wires[op.bj] = a2 | b2;
                }
            }
            uint64_t bad = 0;
            for (int i = 1; i < n; ++i) bad |= wires[i - 1] & ~wires[i];
            bad &= vmask;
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
    printf("Deletion witnesses (sym=%d): %zu states covering %zu/%zu suffix ops\n",
           sym, count, ops.size() - remaining, ops.size());
    return (int)((count + 31) / 32);
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr,
            "Usage: %s <states64.bin> <seconds> <out_dir> [--sym 0|1] [--max-depth D] [--depth-snap] "
            "[--ce-slack S] [--mode hybrid|repair|surf] [--hot-passes 1|2] [--islands K] [--stall S] [--tag TAG]\n",
            argv[0]);
        return 1;
    }
    std::string bin_path = argv[1];
    double seconds = atof(argv[2]);
    std::string out_dir = argv[3];
    int sym_override = -1;
    int max_depth = 999, depth_snap = 0, ce_slack = 0, engine_mode = 0, hot_passes = 0;
    int n_islands = 0, steps_per_batch = 15000, restart_stall = 18000;
    uint64_t base_rng = 0x517cc1b727220a95ULL;
    std::string tag = "SYM64";
    std::string dump_best_path = "";

    for (int i = 4; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--sym" && i + 1 < argc) sym_override = atoi(argv[++i]);
        else if (a == "--max-depth" && i + 1 < argc) max_depth = atoi(argv[++i]);
        else if (a == "--depth-snap") depth_snap = 1;
        else if (a == "--ce-slack" && i + 1 < argc) ce_slack = atoi(argv[++i]);
        else if (a == "--mode" && i + 1 < argc) {
            std::string m = argv[++i];
            if (m == "hybrid") engine_mode = 0;
            else if (m == "repair") engine_mode = 1;
            else if (m == "surf") engine_mode = 2;
        }
        else if (a == "--hot-passes" && i + 1 < argc) hot_passes = atoi(argv[++i]);
        else if (a == "--islands" && i + 1 < argc) n_islands = atoi(argv[++i]);
        else if (a == "--stall" && i + 1 < argc) restart_stall = atoi(argv[++i]);
        else if (a == "--steps-per-batch" && i + 1 < argc) steps_per_batch = atoi(argv[++i]);
        else if (a == "--rng" && i + 1 < argc) base_rng = strtoull(argv[++i], nullptr, 0);
        else if (a == "--dump-best" && i + 1 < argc) dump_best_path = argv[++i];
        else if (a == "--tag" && i + 1 < argc) tag = argv[++i];
    }

    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));

    std::ifstream in(bin_path, std::ios::binary);
    if (!in) { fprintf(stderr, "Cannot open %s\n", bin_path.c_str()); return 1; }
    uint32_t hdr[8];
    in.read((char*)hdr, 32);
    if (hdr[0] != 0x53464732u) { fprintf(stderr, "Bad magic 0x%x\n", hdr[0]); return 1; }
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

    // Optional --sym override (e.g. unpack sym=1 -> sym=0 to break symmetry, or fold sym=0 -> sym=1)
    if (sym_override == 0 && sym == 1) {
        std::vector<Op> unpacked;
        for (const Op &o : seed_ops) {
            unpacked.push_back(make_single(o.ai, o.aj));
            if (o.nce() == 2) unpacked.push_back(make_single(o.bi, o.bj));
        }
        seed_ops = unpacked;
        seed_len = (int)seed_ops.size();
        // CRITICAL: sortforge export --sym 1 quotients s1 by rev_comp_u64(n, x)!
        // Restore full exact state image before disabling symmetry!
        auto rev_comp = [n](uint64_t x) -> uint64_t {
            uint64_t r = 0;
            for (int i = 0; i < n; i++) {
                if (!((x >> i) & 1ULL)) r |= (1ULL << (n - 1 - i));
            }
            return r;
        };
        if (mode == 0 && !s1.empty()) {
            size_t orig = s1.size();
            s1.reserve(orig * 2);
            for (size_t i = 0; i < orig; i++) s1.push_back(rev_comp(s1[i]));
            std::sort(s1.begin(), s1.end());
            s1.erase(std::unique(s1.begin(), s1.end()), s1.end());
            s1_len = (int)s1.size();
            printf("Expanded sym=1 quotient image: %zu -> %zu full exact states\n", orig, s1.size());
        } else if (mode == 1 && !s1.empty() && s2.empty()) {
            s2.resize(s1.size());
            for (size_t i = 0; i < s1.size(); i++) s2[i] = rev_comp(s1[i]);
            s2_len = (int)s2.size();
            printf("Expanded sym=1 median image: |s1|=%zu -> |s1|=%zu |s2|=%zu\n", s1.size(), s1.size(), s2.size());
        }
        sym = 0;
    } else if (sym_override == 1 && sym == 0) {
        if (n & 1) {
            fprintf(stderr, "Cannot force --sym 1 on odd N=%d\n", n);
            return 1;
        }
        // Fold layer-by-layer symmetric pairs from flat seed_ops
        std::vector<std::pair<int,int>> flat;
        for (const Op &o : seed_ops) flat.push_back({o.ai, o.aj});
        int wl[MAX_N] = {0};
        std::vector<std::vector<std::pair<int,int>>> layers;
        for (auto &c : flat) {
            int ly = std::max(wl[c.first], wl[c.second]);
            if ((int)layers.size() <= ly) layers.resize(ly + 1);
            layers[ly].push_back(c);
            wl[c.first] = wl[c.second] = ly + 1;
        }
        std::vector<Op> folded;
        for (auto &layer : layers) {
            std::vector<bool> used(layer.size(), false);
            for (size_t i = 0; i < layer.size(); i++) {
                if (used[i]) continue;
                int a = layer[i].first, b = layer[i].second;
                int ma = n - 1 - b, mb = n - 1 - a;
                if (ma == a && mb == b) {
                    used[i] = true;
                    folded.push_back(make_sym_even(a, b, n));
                } else {
                    int match = -1;
                    for (size_t j = i + 1; j < layer.size(); j++) {
                        if (!used[j] && layer[j].first == ma && layer[j].second == mb) { match = (int)j; break; }
                    }
                    if (match < 0) {
                        fprintf(stderr, "Seed is not mirror-symmetric; cannot force --sym 1\n");
                        return 1;
                    }
                    used[i] = used[match] = true;
                    folded.push_back(make_sym_even(a, b, n));
                }
            }
        }
        seed_ops = folded;
        seed_len = (int)seed_ops.size();
        sym = 1;
    }

    int w1 = (s1_len + 31) / 32, w2 = (s2_len + 31) / 32;
    int n_words = w1 + w2;
    if (n_words == 0 || seed_len < 2 || seed_len >= MAX_OPS || n > MAX_N) {
        fprintf(stderr, "Invalid bounds: n=%d seed_len=%d (max %d) n_words=%d\n", n, seed_len, MAX_OPS - 1, n_words);
        return 1;
    }

    if (!verify_seed_host(n, mode, sym, seed_ops, s1, s2)) {
        fprintf(stderr, "FATAL: Loaded seed_ops FAILED exact host verification against states in %s!\n", bin_path.c_str());
        return 1;
    }

    if (hot_passes <= 0) {
        hot_passes = (n_words > WARP_SIZE) ? 2 : 1;
    }
    int witness_words = (!mode && n_words > WARP_SIZE) ? prioritize_witnesses(n, sym, seed_ops, s1) : 0;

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

    SymConfig cfg = {};
    int cap_ops = std::min(MAX_OPS, std::max(seed_len + ce_slack + 24, 64));
    cap_ops = (cap_ops + 3) & ~3;
    if (cap_ops > MAX_OPS) cap_ops = MAX_OPS;
    size_t smem_bytes = (size_t)(n * WARP_SIZE + 2 * cap_ops + MAX_HOT) * sizeof(uint32_t);
    if (n_islands <= 0) {
        int mult = (smem_bytes <= 6144) ? 24 : ((smem_bytes <= 9216) ? 20 : 16);
        n_islands = prop.multiProcessorCount * mult;
    }
    cfg.n = n; cfg.mode = mode; cfg.sym = sym; cfg.pref_len = pref_len;
    cfg.max_depth = max_depth; cfg.depth_snap = depth_snap; cfg.ce_slack = ce_slack;
    cfg.engine_mode = engine_mode; cfg.hot_passes = hot_passes;
    cfg.n_words = n_words; cfg.catalog_len = (int)catalog.size();
    cfg.witness_words = witness_words; cfg.cap_ops = cap_ops;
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

    std::vector<IslandState> h_islands(n_islands);
    for (int b = 0; b < n_islands; b++) {
        memset(&h_islands[b], 0, sizeof(IslandState));
        h_islands[b].base_len = seed_len;
        h_islands[b].base_ce = init_ce;
        h_islands[b].base_depth = (int)init_d;
        for (int i = 0; i < seed_len; i++) h_islands[b].base_valid[i] = seed_ops[i];

        bool is_surf = (engine_mode == 2) || (engine_mode == 0 && ((b & 3) == 3));
        if (is_surf) {
            for (int i = 0; i < seed_len; i++) h_islands[b].cur[i] = seed_ops[i];
            h_islands[b].cur_len = seed_len;
            h_islands[b].target_ce = init_ce + (depth_snap ? ce_slack : 0);
        } else {
            // Repair start: trigger immediate diverse ruin on step 0!
            for (int i = 0; i < seed_len; i++) h_islands[b].cur[i] = seed_ops[i];
            h_islands[b].cur_len = seed_len;
            h_islands[b].target_ce = depth_snap
                ? (init_ce + ((ce_slack > 0 && ((b & 4) != 0)) ? ce_slack : 0))
                : (init_ce - (sym ? (((b & 1) == 0) ? 2 : 1) : 1));
            h_islands[b].stall_steps = (uint32_t)restart_stall;
        }
        h_islands[b].cur_energy = -1;
        h_islands[b].min_energy = 999999;
        h_islands[b].rng = 0x9e3779b97f4a7c15ULL * (uint64_t)(b + 1) ^ base_rng ^ ((uint64_t)seed_len << 32);
        for (int w = 0; w < MAX_HOT; w++) {
            int idx = (b * 13 + w * std::max(1, n_words / MAX_HOT)) % n_words;
            if ((b & 32) && witness_words > 0) {
                int wcap = std::min(witness_words, MAX_HOT / 2);
                int rest = std::max(1, n_words - wcap);
                idx = (w < wcap) ? w : (wcap + (b * 13 + w - wcap) % rest);
            }
            h_islands[b].hot_words[w] = (uint32_t)idx;
        }
    }

    uint32_t *d_bp, *d_vm; uint8_t *d_ck; Op *d_cat; IslandState *d_islands;
    CUDA_CHECK(cudaMalloc(&d_bp, bp.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_vm, vm.size() * sizeof(uint32_t)));
    CUDA_CHECK(cudaMalloc(&d_ck, ck.size() * sizeof(uint8_t)));
    CUDA_CHECK(cudaMalloc(&d_cat, catalog.size() * sizeof(Op)));
    CUDA_CHECK(cudaMalloc(&d_islands, (size_t)n_islands * sizeof(IslandState)));
    CUDA_CHECK(cudaMemcpy(d_bp, bp.data(), bp.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_vm, vm.data(), vm.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_ck, ck.data(), ck.size() * sizeof(uint8_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_cat, catalog.data(), catalog.size() * sizeof(Op), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_islands, h_islands.data(), (size_t)n_islands * sizeof(IslandState), cudaMemcpyHostToDevice));

    printf("sym64-gpu (%s, %d SMs): N=%d mode=%s sym=%d eng=%d seed=(%d,%d) pref=%d tail_ops=%d maxD=%d dsnap=%d slack=%d |O|=%d (%d words, %.2f MB) smem=%zuB hot=%d islands=%d time=%.1fs\n",
        prop.name, prop.multiProcessorCount, n, mode == 0 ? "Sort" : "Median", sym, engine_mode,
        init_ce, (int)init_d, pref_len, seed_len, max_depth, depth_snap, ce_slack,
        s1_len + s2_len, n_words, (bp.size() * 4.0) / (1024.0 * 1024.0), smem_bytes, hot_passes * WARP_SIZE, n_islands, seconds);
    fflush(stdout);

    int pareto_min_l[128];
    for (int i = 0; i < 128; i++) pareto_min_l[i] = 999999;
    pareto_min_l[init_d] = init_ce;
    int g_best_ce = init_ce, g_best_d = (int)init_d;

    auto t0 = std::chrono::steady_clock::now();
    uint64_t tot_steps = 0;

    while (true) {
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (dt >= seconds) break;
        sym64_kernel<<<n_islands, WARP_SIZE, smem_bytes>>>(cfg, d_bp, d_vm, d_ck, d_cat, d_islands, steps_per_batch, restart_stall);
        CUDA_CHECK(cudaDeviceSynchronize());
        tot_steps += (uint64_t)n_islands * (uint64_t)steps_per_batch;

        CUDA_CHECK(cudaMemcpy(h_islands.data(), d_islands, (size_t)n_islands * sizeof(IslandState), cudaMemcpyDeviceToHost));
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
                if (cd < 128) {
                    bool dominated = false;
                    for (int dd = 0; dd <= cd; dd++) if (pareto_min_l[dd] <= ce) { dominated = true; break; }
                    if (!dominated) {
                        for (int dd = cd; dd < 128; dd++) if (ce < pareto_min_l[dd]) pareto_min_l[dd] = ce;
                        char buf[256];
                        snprintf(buf, sizeof(buf), "%s/%s_N%d_L%d_D%d.json", out_dir.c_str(), tag.c_str(), n, ce, cd);
                        save_json_host(buf, n, pref, h_islands[b].found, h_islands[b].found_len);
                        printf("  [@%5.1fs] *** EXACT PARETO HIT (%d, %d) on island %d -> %s\n",
                            std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(), ce, cd, b, buf);
                        fflush(stdout);

                        bool is_primary;
                        if (depth_snap) {
                            int cd_over = (cd > max_depth) ? 1 : 0;
                            int gd_over = (g_best_d > max_depth) ? 1 : 0;
                            is_primary = (cd_over < gd_over)
                                || (cd_over == gd_over && (cd_over ? (cd < g_best_d || (cd == g_best_d && ce < g_best_ce))
                                                                   : (ce < g_best_ce || (ce == g_best_ce && cd < g_best_d))));
                        } else {
                            int cd_over = (cd > max_depth) ? 1 : 0;
                            int gd_over = (g_best_d > max_depth) ? 1 : 0;
                            is_primary = (cd_over < gd_over)
                                || (cd_over == gd_over && (ce < g_best_ce || (ce == g_best_ce && cd < g_best_d)));
                        }
                        if (is_primary) {
                            g_best_ce = ce; g_best_d = cd; best_b = b;
                        }
                    }
                }
            }
        }

        // Broadcast new primary elite to 75% of islands (keep 25% diverse!)
        if (best_b >= 0) {
            for (int b = 0; b < n_islands; b++) {
                if ((b & 3) == 2) continue; // keep 25% diverse
                h_islands[b].base_len = h_islands[best_b].found_len;
                h_islands[b].base_ce = g_best_ce;
                h_islands[b].base_depth = g_best_d;
                for (int i = 0; i < h_islands[b].base_len; i++) h_islands[b].base_valid[i] = h_islands[best_b].found[i];
                bool is_surf = (engine_mode == 2) || (engine_mode == 0 && ((b & 3) == 3));
                if (is_surf) {
                    h_islands[b].cur_len = h_islands[best_b].found_len;
                    for (int i = 0; i < h_islands[b].cur_len; i++) h_islands[b].cur[i] = h_islands[best_b].found[i];
                } else {
                    h_islands[b].stall_steps = (uint32_t)restart_stall;
                }
            }
        }
        if (dirty) {
            CUDA_CHECK(cudaMemcpy(d_islands, h_islands.data(), (size_t)n_islands * sizeof(IslandState), cudaMemcpyHostToDevice));
        }

        dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("  [@%5.1fs] %.2fM steps (%.2fM/s) | acc=%llu | cegis_inj=%llu | minE=%d | best=(%d,%d)\n",
            dt, tot_steps / 1e6, tot_steps / dt / 1e6, (unsigned long long)tot_acc, (unsigned long long)tot_inj, min_e, g_best_ce, g_best_d);
        fflush(stdout);
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    if (!dump_best_path.empty()) {
        int best_e_idx = -1, best_e_val = 999999;
        for (int b = 0; b < n_islands; b++) {
            if (h_islands[b].cur_energy >= 0 && h_islands[b].cur_energy < best_e_val && h_islands[b].cur_len > 0) {
                best_e_val = h_islands[b].cur_energy;
                best_e_idx = b;
            }
        }
        if (best_e_idx >= 0) {
            save_json_host(dump_best_path, n, pref, h_islands[best_e_idx].cur, h_islands[best_e_idx].cur_len);
            printf("  [dump-best] island=%d curE=%d -> %s\n", best_e_idx, best_e_val, dump_best_path.c_str());
        }
    }
    printf("=== SYM64 DONE (%.2fs): %.2fM steps (%.2fM/s) | best=(%d, %d) ===\n",
        dt, tot_steps / 1e6, tot_steps / dt / 1e6, g_best_ce, g_best_d);
    return 0;
}
