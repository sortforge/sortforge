// sortforge_gpu.cu — Massively Parallel CUDA Repair-SA + GLS Engine (L4 / A100 / H100)
//
// Architecture:
//   - 1 CUDA thread block (128 threads = 4 warps = 4,096 bit-sliced states/pass) = 1 independent
//     Repair-SA + Guided Local Search (GLS) island!
//   - Zero bank-conflict shared-memory wire array `smem[32][128]` (16 KB) + midpoint checkpoint
//     `smem_mid[32][128]` (16 KB) for M <= 4,096 (single-pass full L1/SMEM execution!).
//   - Automatically scales to arbitrary state counts M > 4,096 (unlocked Layer-4/5 prefixes on
//     Sort 24..32!) via 100% coalesced multi-pass streaming from GPU L2/HBM.
//   - Zero warp divergence: all 128 threads in a block evaluate the same candidate Op sequence
//     across 4,096 distinct inputs simultaneously, using warp-shuffle + block reduction.
//   - Streams every `fails == 0` hit AND top diverse `fails <= snipe_thresh` near-records back to
//     host JSON files so CPU CaDiCaL (`sortforge snipe`) can close catalytic endgames!
//
// Build: nvcc -O3 -arch=native -std=c++17 cuda/sortforge_gpu.cu -o sortforge_gpu

#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>
#include <fstream>
#include <unordered_set>

#define BLOCK_THREADS 128
#define MAX_OPS 256
#define MAX_WIRES 32
#define LAHC_LEN 256

#define CUDA_CHECK(call) do { \
    cudaError_t e = (call); \
    if (e != cudaSuccess) { \
        fprintf(stderr, "CUDA error %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(e)); \
        exit(1); \
    } \
} while (0)

struct alignas(4) Op {
    uint8_t ai, aj, bi, bj;
    __host__ __device__ inline int nce() const { return (ai == bi && aj == bj) ? 1 : 2; }
    __host__ __device__ inline uint32_t mask() const {
        return (1u << ai) | (1u << aj) | (1u << bi) | (1u << bj);
    }
    __host__ __device__ inline uint32_t to_u32() const {
        return (uint32_t)ai | ((uint32_t)aj << 8) | ((uint32_t)bi << 16) | ((uint32_t)bj << 24);
    }
};

__host__ __device__ inline Op make_single(int i, int j) {
    if (i > j) { int t = i; i = j; j = t; }
    return Op{(uint8_t)i, (uint8_t)j, (uint8_t)i, (uint8_t)j};
}

__host__ __device__ inline Op make_sym_even(int i, int j, int n) {
    if (i > j) { int t = i; i = j; j = t; }
    int mi = n - 1 - j, mj = n - 1 - i;
    if (mi == i && mj == j) return Op{(uint8_t)i, (uint8_t)j, (uint8_t)i, (uint8_t)j};
    if (mi < i || (mi == i && mj < j)) return Op{(uint8_t)mi, (uint8_t)mj, (uint8_t)i, (uint8_t)j};
    return Op{(uint8_t)i, (uint8_t)j, (uint8_t)mi, (uint8_t)mj};
}

__device__ inline uint64_t splitmix64(uint64_t &s) {
    s += 0x9e3779b97f4a7c15ULL;
    uint64_t z = s;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

__device__ inline int rng_int(uint64_t &s, int bound) {
    return (int)(__umul64hi(splitmix64(s), (uint64_t)bound));
}

struct IslandState {
    Op cur[MAX_OPS];
    Op best[MAX_OPS];
    int cur_len;
    int best_len;
    uint32_t cur_fail;
    uint32_t best_fail;
    uint64_t cur_e;
    uint32_t cur_wm;
    uint64_t rng;
    uint64_t lahc[LAHC_LEN];
    int lahc_idx;
    uint32_t stale;
    uint32_t gls_stale;
    uint32_t gls_bumps;
    uint32_t solved;
    uint32_t best_depth;
};

struct GpuConfig {
    int n;
    int mode;       // 0 = Sort, 1 = Median
    int sym;
    int target_l;
    int max_depth;
    int pref_len;
    int n_words;    // total 32-state words (s1 + s2)
    int n_words_s1; // words belonging to primary slice
    int catalog_len;
    uint8_t pref_wl[32];
    uint8_t base_d;
};

__device__ inline int ops_depth_dev(const GpuConfig &cfg, const Op *ops, int len) {
    uint8_t wl[32];
    for (int i = 0; i < cfg.n; i++) wl[i] = cfg.pref_wl[i];
    uint8_t d = cfg.base_d;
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
    return (int)d;
}

// Fast block reduction for (fail_cnt, energy_sum, wire_mask) across 128 threads (4 warps)
__device__ inline void block_reduce_stats(
    uint32_t lf, uint64_t le, uint32_t lwm,
    uint32_t *s_rf, uint64_t *s_re, uint32_t *s_rwm,
    uint32_t &out_f, uint64_t &out_e, uint32_t &out_wm
) {
    unsigned mask = 0xffffffffu;
    for (int off = 16; off > 0; off >>= 1) {
        lf += __shfl_down_sync(mask, lf, off);
        le += __shfl_down_sync(mask, le, off);
        lwm |= __shfl_down_sync(mask, lwm, off);
    }
    int lane = threadIdx.x & 31;
    int warp = threadIdx.x >> 5;
    if (lane == 0) {
        s_rf[warp] = lf;
        s_re[warp] = le;
        s_rwm[warp] = lwm;
    }
    __syncthreads();
    if (threadIdx.x == 0) {
        out_f = s_rf[0] + s_rf[1] + s_rf[2] + s_rf[3];
        out_e = s_re[0] + s_re[1] + s_re[2] + s_re[3];
        out_wm = s_rwm[0] | s_rwm[1] | s_rwm[2] | s_rwm[3];
    }
    __syncthreads();
}

// Evaluate `ops[0..len]` on ALL words for this block, using midpoint checkpoint when single-pass!
// `states_bitplane` layout: [n_words][32] coalesced across threads, plus `valid_masks[n_words]`, `check_kinds[n_words]`.
// `gls_word_boost[blockIdx.x * n_words + widx]` gives lightweight per-word GLS penalty (100..2000)!
__device__ void eval_network_block(
    const GpuConfig &cfg,
    const uint32_t *__restrict__ states_bp, // [word * 32 + wire] -> actually [wire * n_words + word] for 100% coalescing!
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const uint16_t *__restrict__ gls_w,
    const Op *s_ops, int len,
    int dirty, int mid_pos, bool mid_valid, bool single_pass,
    uint32_t smem[MAX_WIRES][BLOCK_THREADS],
    uint32_t smem_mid[MAX_WIRES][BLOCK_THREADS],
    uint32_t *s_rf, uint64_t *s_re, uint32_t *s_rwm,
    uint32_t &out_f, uint64_t &out_e, uint32_t &out_wm
) {
    int tid = threadIdx.x;
    int nw = cfg.n_words;
    int n = cfg.n;
    uint32_t lf = 0;
    uint64_t le = 0;
    uint32_t lwm = 0;

    bool use_mid = single_pass && mid_valid && dirty >= mid_pos && mid_pos > 0 && mid_pos <= len;
    int start_op = use_mid ? mid_pos : 0;

    for (int widx = tid; widx < nw; widx += BLOCK_THREADS) {
        if (use_mid) {
            for (int b = 0; b < n; b++) smem[b][tid] = smem_mid[b][tid];
        } else {
            for (int b = 0; b < n; b++) smem[b][tid] = __ldg(&states_bp[b * nw + widx]);
        }

        // Branchless compare-and-swap inner loop in zero-bank-conflict shared memory!
        for (int k = start_op; k < len; k++) {
            Op op = s_ops[k];
            uint32_t a0 = smem[op.ai][tid], b0 = smem[op.aj][tid];
            smem[op.ai][tid] = a0 & b0;
            smem[op.aj][tid] = a0 | b0;

            uint32_t a1 = smem[op.bi][tid], b1 = smem[op.bj][tid];
            smem[op.bi][tid] = a1 & b1;
            smem[op.bj][tid] = a1 | b1;
        }

        uint32_t vm = __ldg(&valid_masks[widx]);
        uint8_t ck = __ldg(&check_kinds[widx]);
        uint32_t bad = 0;
        if (ck == 0) {
            for (int b = 0; b < n - 1; b++) bad |= (smem[b][tid] & ~smem[b + 1][tid]);
        } else if (ck == 1) {
            int m = n >> 1;
            bad = (n & 1) ? smem[m][tid] : (smem[m - 1][tid] | smem[m][tid]);
        } else {
            int m = n >> 1;
            uint32_t ok = (n & 1) ? smem[m][tid] : (smem[m - 1][tid] & smem[m][tid]);
            bad = ~ok;
        }
        bad &= vm;
        if (bad != 0) {
            uint32_t cnt = (uint32_t)__popc(bad);
            lf += cnt;
            uint64_t wpen = (uint64_t)gls_w[widx];
            uint64_t inv_sum = 0;
            if (ck == 0) {
                for (int b = 0; b < n - 1; b++) {
                    uint32_t inv = smem[b][tid] & ~smem[b + 1][tid] & bad;
                    if (inv) {
                        inv_sum += (uint64_t)__popc(inv);
                        lwm |= (1u << b) | (1u << (b + 1));
                    }
                }
            } else if (ck == 1) {
                int m = n >> 1;
                inv_sum = cnt;
                lwm |= (n & 1) ? (1u << m) : ((1u << (m - 1)) | (1u << m));
                for (int b = 0; b <= m; b++) {
                    uint32_t wb = smem[b][tid] & bad;
                    if (wb) { inv_sum += (uint64_t)__popc(wb); lwm |= (1u << b); }
                }
            } else {
                int m = n >> 1;
                inv_sum = cnt;
                lwm |= (n & 1) ? (1u << m) : ((1u << (m - 1)) | (1u << m));
            }
            le += (uint64_t)cnt * wpen + inv_sum;
        }
    }
    block_reduce_stats(lf, le, lwm, s_rf, s_re, s_rwm, out_f, out_e, out_wm);
}

__device__ void rebuild_mid_ckpt(
    const GpuConfig &cfg,
    const uint32_t *__restrict__ states_bp,
    const Op *s_ops, int mid_pos,
    uint32_t smem_mid[MAX_WIRES][BLOCK_THREADS]
) {
    int tid = threadIdx.x;
    int nw = cfg.n_words;
    if (tid >= nw) return;
    int n = cfg.n;
    for (int b = 0; b < n; b++) smem_mid[b][tid] = __ldg(&states_bp[b * nw + tid]);
    for (int k = 0; k < mid_pos; k++) {
        Op op = s_ops[k];
        uint32_t a0 = smem_mid[op.ai][tid], b0 = smem_mid[op.aj][tid];
        smem_mid[op.ai][tid] = a0 & b0;
        smem_mid[op.aj][tid] = a0 | b0;
        uint32_t a1 = smem_mid[op.bi][tid], b1 = smem_mid[op.bj][tid];
        smem_mid[op.bi][tid] = a1 & b1;
        smem_mid[op.bj][tid] = a1 | b1;
    }
}

__global__ void repair_sa_gls_kernel(
    GpuConfig cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const Op *__restrict__ catalog,
    IslandState *islands,
    uint16_t *all_gls_w, // [gridDim.x * n_words]
    int steps_per_launch,
    int *global_solved_flag
) {
    __shared__ uint32_t smem[MAX_WIRES][BLOCK_THREADS];
    __shared__ uint32_t smem_mid[MAX_WIRES][BLOCK_THREADS];
    __shared__ Op s_cur[MAX_OPS];
    __shared__ Op s_cand[MAX_OPS];
    __shared__ uint32_t s_rf[4];
    __shared__ uint64_t s_re[4];
    __shared__ uint32_t s_rwm[4];
    __shared__ int s_cur_len, s_cand_len, s_dirty, s_mid_pos, s_mid_valid, s_stop;
    __shared__ uint32_t s_eval_f, s_eval_wm;
    __shared__ uint64_t s_eval_e;

    int bid = blockIdx.x;
    int tid = threadIdx.x;
    IslandState *st = &islands[bid];
    uint16_t *gls_w = &all_gls_w[(size_t)bid * (size_t)cfg.n_words];
    bool single_pass = (cfg.n_words <= BLOCK_THREADS);

    if (tid == 0) {
        s_cur_len = st->cur_len;
        for (int i = 0; i < s_cur_len; i++) s_cur[i] = st->cur[i];
        s_mid_pos = s_cur_len / 2;
        s_mid_valid = 0;
        s_stop = 0;
    }
    __syncthreads();

    if (single_pass && s_mid_pos > 0) {
        rebuild_mid_ckpt(cfg, states_bp, s_cur, s_mid_pos, smem_mid);
        if (tid == 0) s_mid_valid = 1;
        __syncthreads();
    }

    // Island-specific temperature & LAHC length diversity
    const double temps[8] = {80.0, 140.0, 220.0, 350.0, 500.0, 110.0, 280.0, 60.0};
    const int lahc_lens[8] = {32, 64, 128, 256, 96, 192, 48, 256};
    double base_temp = temps[bid & 7];
    int lahc_len = lahc_lens[(bid >> 3) & 7];

    for (int step = 0; step < steps_per_launch; step++) {
        if ((step & 255) == 0) {
            if (tid == 0) s_stop = (*global_solved_flag != 0) ? 1 : 0;
            __syncthreads();
            if (s_stop) break;
        }

        // GLS witness reweighting every 4,096 stale steps!
        if (tid == 0 && st->gls_stale >= 4096 && st->cur_fail > 0 && st->cur_fail <= 64) {
            st->gls_stale = 0;
            st->gls_bumps++;
            s_dirty = -2; // signal GLS bump pass
        } else if (tid == 0) {
            s_dirty = 0;
        }
        __syncthreads();

        if (s_dirty == -2) {
            // Bump gls_w on failing words in parallel across all 128 threads!
            int nw = cfg.n_words;
            int n = cfg.n;
            for (int widx = tid; widx < nw; widx += BLOCK_THREADS) {
                for (int b = 0; b < n; b++) smem[b][tid] = __ldg(&states_bp[b * nw + widx]);
                for (int k = 0; k < s_cur_len; k++) {
                    Op op = s_cur[k];
                    uint32_t a0 = smem[op.ai][tid], b0 = smem[op.aj][tid];
                    smem[op.ai][tid] = a0 & b0; smem[op.aj][tid] = a0 | b0;
                    uint32_t a1 = smem[op.bi][tid], b1 = smem[op.bj][tid];
                    smem[op.bi][tid] = a1 & b1; smem[op.bj][tid] = a1 | b1;
                }
                uint32_t vm = __ldg(&valid_masks[widx]);
                uint8_t ck = __ldg(&check_kinds[widx]);
                uint32_t bad = 0;
                if (ck == 0) {
                    for (int b = 0; b < n - 1; b++) bad |= (smem[b][tid] & ~smem[b + 1][tid]);
                } else if (ck == 1) {
                    int m = n >> 1;
                    bad = (n & 1) ? smem[m][tid] : (smem[m - 1][tid] | smem[m][tid]);
                } else {
                    int m = n >> 1;
                    uint32_t ok = (n & 1) ? smem[m][tid] : (smem[m - 1][tid] & smem[m][tid]);
                    bad = ~ok;
                }
                if (bad & vm) {
                    uint32_t nw_pen = (uint32_t)gls_w[widx] + 40u;
                    gls_w[widx] = (uint16_t)(nw_pen > 2000u ? 2000u : nw_pen);
                }
            }
            __syncthreads();
            // Decay if high
            if ((st->gls_bumps & 15) == 0) {
                for (int widx = tid; widx < nw; widx += BLOCK_THREADS) {
                    uint16_t v = gls_w[widx] >> 1;
                    gls_w[widx] = v < 100 ? 100 : v;
                }
                __syncthreads();
            }
            eval_network_block(cfg, states_bp, valid_masks, check_kinds, gls_w,
                s_cur, s_cur_len, 0, s_mid_pos, false, single_pass,
                smem, smem_mid, s_rf, s_re, s_rwm, s_eval_f, s_eval_e, s_eval_wm);
            if (tid == 0) {
                int cd = (cfg.max_depth < 999) ? ops_depth_dev(cfg, s_cur, s_cur_len) : 0;
                uint64_t dp = (cfg.max_depth < 999 && cd > cfg.max_depth) ? (uint64_t)(cd - cfg.max_depth) * 400ULL : 0ULL;
                st->cur_fail = s_eval_f;
                st->cur_e = s_eval_e + dp;
                st->cur_wm = s_eval_wm;
                for (int i = 0; i < lahc_len; i++) if (st->lahc[i] < st->cur_e) st->lahc[i] = st->cur_e;
            }
            __syncthreads();
        }

        // Thread 0 proposes size-preserving mutation (identical operator suite to Rust sortforge!)
        if (tid == 0) {
            uint64_t &rng = st->rng;
            int clen = s_cur_len;
            for (int i = 0; i < clen; i++) s_cand[i] = s_cur[i];
            int nmut = (rng_int(rng, 100) < 75) ? 1 : 2;
            uint32_t wm = st->cur_wm;

            auto pick_op = [&](int n_ops) -> int {
                if (wm != 0 && rng_int(rng, 100) < 55) {
                    for (int t = 0; t < 4; t++) {
                        int idx = rng_int(rng, n_ops);
                        if (s_cand[idx].mask() & wm) return idx;
                    }
                }
                return rng_int(rng, n_ops);
            };

            for (int m_i = 0; m_i < nmut; m_i++) {
                if (clen < 2) break;
                int r = rng_int(rng, 100);
                if (r < 25) {
                    int a = pick_op(clen);
                    int b = a + rng_int(rng, 13) - 6;
                    if (b < 0) b = 0; if (b >= clen) b = clen - 1;
                    if (a != b) { Op tmp = s_cand[a]; s_cand[a] = s_cand[b]; s_cand[b] = tmp; }
                } else if (r < 40) {
                    int a = pick_op(clen), b = rng_int(rng, clen);
                    if (a != b) { Op tmp = s_cand[a]; s_cand[a] = s_cand[b]; s_cand[b] = tmp; }
                } else if (r < 68) {
                    int a = pick_op(clen);
                    int old_nce = s_cand[a].nce();
                    if (old_nce == 1 && cfg.sym) {
                        int w = rng_int(rng, cfg.n / 2);
                        s_cand[a] = make_single(w, cfg.n - 1 - w);
                    } else {
                        int i = s_cand[a].ai, j = s_cand[a].aj, nw = rng_int(rng, cfg.n);
                        int ni = (splitmix64(rng) & 1) ? nw : i;
                        int nj = (ni == nw) ? j : nw;
                        if (ni != nj) {
                            Op op = cfg.sym ? make_sym_even(ni, nj, cfg.n) : make_single(ni, nj);
                            if (op.nce() == old_nce) s_cand[a] = op;
                        }
                    }
                } else if (r < 82) {
                    int a = pick_op(clen), b = rng_int(rng, clen);
                    if (a != b && (!cfg.sym || (s_cand[a].nce() == 2 && s_cand[b].nce() == 2))) {
                        int i1 = s_cand[a].ai, j1 = s_cand[a].aj;
                        int i2 = s_cand[b].ai, j2 = s_cand[b].aj;
                        if (i1 != j2 && i2 != j1) {
                            Op na = cfg.sym ? make_sym_even(i1, j2, cfg.n) : make_single(i1, j2);
                            Op nb = cfg.sym ? make_sym_even(i2, j1, cfg.n) : make_single(i2, j1);
                            if (!cfg.sym || (na.nce() == 2 && nb.nce() == 2)) { s_cand[a] = na; s_cand[b] = nb; }
                        }
                    }
                } else if (r < 94) {
                    int a = pick_op(clen), b = rng_int(rng, clen);
                    if (a != b) {
                        Op op = s_cand[a];
                        if (a < b) { for (int k = a; k < b; k++) s_cand[k] = s_cand[k + 1]; }
                        else { for (int k = a; k > b; k--) s_cand[k] = s_cand[k - 1]; }
                        s_cand[b] = op;
                    }
                } else if (cfg.sym) {
                    if ((splitmix64(rng) & 1) == 0 && clen + 1 < MAX_OPS) {
                        int a = rng_int(rng, clen);
                        if (s_cand[a].nce() == 2) {
                            int w1 = rng_int(rng, cfg.n / 2), w2 = rng_int(rng, cfg.n / 2);
                            s_cand[a] = make_single(w1, cfg.n - 1 - w1);
                            int p2 = rng_int(rng, clen + 1);
                            for (int k = clen; k > p2; k--) s_cand[k] = s_cand[k - 1];
                            s_cand[p2] = make_single(w2, cfg.n - 1 - w2);
                            clen++;
                        }
                    } else {
                        int sbuf[64], ns = 0;
                        for (int k = 0; k < clen && ns < 64; k++) if (s_cand[k].nce() == 1) sbuf[ns++] = k;
                        if (ns >= 2) {
                            int i1 = sbuf[rng_int(rng, ns)], i2 = sbuf[rng_int(rng, ns)];
                            if (i1 != i2) {
                                int lo = i1 < i2 ? i1 : i2, hi = i1 < i2 ? i2 : i1;
                                Op op = catalog[rng_int(rng, cfg.catalog_len)];
                                if (op.nce() == 2) {
                                    for (int k = hi; k < clen - 1; k++) s_cand[k] = s_cand[k + 1];
                                    clen--;
                                    s_cand[lo] = op;
                                }
                            }
                        }
                    }
                }
            }
            int d = 0;
            int lim = clen < s_cur_len ? clen : s_cur_len;
            while (d < lim && s_cand[d].to_u32() == s_cur[d].to_u32()) d++;
            s_cand_len = clen;
            s_dirty = (d == lim && clen == s_cur_len) ? -1 : d;
            st->stale++;
            st->gls_stale++;
        }
        __syncthreads();
        if (s_dirty < 0) continue;

        eval_network_block(cfg, states_bp, valid_masks, check_kinds, gls_w,
            s_cand, s_cand_len, s_dirty, s_mid_pos, s_mid_valid != 0, single_pass,
            smem, smem_mid, s_rf, s_re, s_rwm, s_eval_f, s_eval_e, s_eval_wm);

        if (tid == 0) {
            int cd = (cfg.max_depth < 999) ? ops_depth_dev(cfg, s_cand, s_cand_len) : 0;
            uint64_t dp = (cfg.max_depth < 999 && cd > cfg.max_depth) ? (uint64_t)(cd - cfg.max_depth) * 400ULL : 0ULL;
            uint64_t ne = s_eval_e + dp;

            if (s_eval_f == 0 && dp == 0) {
                st->solved = 1;
                st->best_fail = 0;
                st->best_len = s_cand_len;
                st->best_depth = (uint32_t)(cfg.max_depth < 999 ? cd : ops_depth_dev(cfg, s_cand, s_cand_len));
                for (int i = 0; i < s_cand_len; i++) st->best[i] = s_cand[i];
                atomicExch(global_solved_flag, bid + 1);
            }

            int lidx = st->lahc_idx;
            bool accept = (ne <= st->cur_e) || (ne <= st->lahc[lidx]);
            if (!accept) {
                double prob = exp(-((double)(ne - st->cur_e)) / base_temp);
                double u = (double)(splitmix64(st->rng) >> 11) * (1.0 / (double)(1ULL << 53));
                accept = (u < prob);
            }
            if (accept) {
                for (int i = 0; i < s_cand_len; i++) s_cur[i] = s_cand[i];
                s_cur_len = s_cand_len;
                st->cur_fail = s_eval_f;
                st->cur_e = ne;
                st->cur_wm = s_eval_wm;
                if (s_eval_f < st->best_fail && dp == 0) {
                    st->best_fail = s_eval_f;
                    st->best_len = s_cand_len;
                    st->best_depth = (uint32_t)(cfg.max_depth < 999 ? cd : ops_depth_dev(cfg, s_cand, s_cand_len));
                    for (int i = 0; i < s_cand_len; i++) st->best[i] = s_cand[i];
                    st->stale = 0;
                    st->gls_stale = 0;
                }
                int new_mid = s_cur_len / 2;
                if (single_pass && (s_dirty < s_mid_pos || new_mid != s_mid_pos)) {
                    s_mid_pos = new_mid;
                    s_mid_valid = 0;
                }
            }
            if (st->cur_e < st->lahc[lidx]) st->lahc[lidx] = st->cur_e;
            st->lahc_idx = (lidx + 1) % lahc_len;
        }
        // Broadcast need_rebuild via s_mid_valid == 0
        __syncthreads();
        if (single_pass && s_mid_valid == 0 && s_mid_pos > 0) {
            rebuild_mid_ckpt(cfg, states_bp, s_cur, s_mid_pos, smem_mid);
            if (tid == 0) s_mid_valid = 1;
            __syncthreads();
        }
    }

    if (tid == 0) {
        st->cur_len = s_cur_len;
        for (int i = 0; i < s_cur_len; i++) st->cur[i] = s_cur[i];
    }
}

static void save_json_host(const std::string &path, int n, const std::vector<std::pair<int,int>> &pref, const Op *ops, int len) {
    std::vector<std::pair<int,int>> nw = pref;
    for (int k = 0; k < len; k++) {
        nw.push_back({ops[k].ai, ops[k].aj});
        if (ops[k].nce() == 2) nw.push_back({ops[k].bi, ops[k].bj});
    }
    int wl[32] = {0}, d = 0;
    for (auto &c : nw) {
        int ly = std::max(wl[c.first], wl[c.second]) + 1;
        wl[c.first] = wl[c.second] = ly;
        if (ly > d) d = ly;
    }
    std::ofstream f(path);
    f << "{\"N\": " << n << ", \"L\": " << nw.size() << ", \"D\": " << d << ", \"nw\": [";
    for (size_t i = 0; i < nw.size(); i++) {
        if (i) f << ", ";
        f << "[" << nw[i].first << ", " << nw[i].second << "]";
    }
    f << "]}\n";
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "Usage: sortforge_gpu <states.bin> <target_l> <seconds> <out_dir> [options]\n");
        fprintf(stderr, "Options: --islands N --max-depth D --tag T --seed S --steps-per-batch K\n");
        return 1;
    }
    std::string bin_path = argv[1];
    int target_l = atoi(argv[2]);
    double max_sec = atof(argv[3]);
    std::string out_dir = argv[4];
    int n_islands = 0; // auto-size to 4 * SMs!
    int max_depth = 999;
    std::string tag = "GPU";
    uint64_t base_seed = 20261205ULL;
    int batch_steps = 40000;

    for (int i = 5; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--islands" && i + 1 < argc) n_islands = atoi(argv[++i]);
        else if (a == "--max-depth" && i + 1 < argc) max_depth = atoi(argv[++i]);
        else if (a == "--tag" && i + 1 < argc) tag = argv[++i];
        else if (a == "--seed" && i + 1 < argc) base_seed = strtoull(argv[++i], nullptr, 10);
        else if (a == "--steps-per-batch" && i + 1 < argc) batch_steps = atoi(argv[++i]);
    }

    // Load binary states exported by `sortforge export-states`
    std::ifstream in(bin_path, std::ios::binary);
    if (!in) { fprintf(stderr, "failed to open %s\n", bin_path.c_str()); return 1; }
    uint32_t hdr[8];
    in.read(reinterpret_cast<char*>(hdr), sizeof(hdr));
    if (hdr[0] != 0x53464731) { fprintf(stderr, "bad magic in %s\n", bin_path.c_str()); return 1; }
    int n = hdr[1], mode = hdr[2], sym = hdr[3], pref_len = hdr[4], seed_len = hdr[5], s1_len = hdr[6], s2_len = hdr[7];

    std::vector<std::pair<int,int>> pref(pref_len);
    for (int i = 0; i < pref_len; i++) {
        uint32_t v; in.read(reinterpret_cast<char*>(&v), 4);
        pref[i] = {(int)(v & 0xFF), (int)((v >> 8) & 0xFF)};
    }
    std::vector<Op> seed_ops(seed_len);
    for (int i = 0; i < seed_len; i++) {
        uint32_t v; in.read(reinterpret_cast<char*>(&v), 4);
        seed_ops[i] = Op{(uint8_t)(v & 0xFF), (uint8_t)((v >> 8) & 0xFF), (uint8_t)((v >> 16) & 0xFF), (uint8_t)((v >> 24) & 0xFF)};
    }
    std::vector<uint32_t> s1(s1_len), s2(s2_len);
    if (s1_len) in.read(reinterpret_cast<char*>(s1.data()), s1_len * 4);
    if (s2_len) in.read(reinterpret_cast<char*>(s2.data()), s2_len * 4);

    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    if (n_islands <= 0) n_islands = prop.multiProcessorCount * 4;

    int w1 = (s1_len + 31) / 32;
    int w2 = (s2_len + 31) / 32;
    int n_words = w1 + w2;

    // Pack bitplanes [wire * n_words + widx] for 100% coalesced GPU reads
    std::vector<uint32_t> h_bp((size_t)MAX_WIRES * n_words, 0);
    std::vector<uint32_t> h_vm(n_words, 0);
    std::vector<uint8_t> h_ck(n_words, 0);
    uint8_t k0 = (mode == 0) ? 0 : 1;
    for (int wi = 0; wi < w1; wi++) {
        h_ck[wi] = k0;
        int cnt = std::min(32, s1_len - wi * 32);
        h_vm[wi] = (cnt == 32) ? 0xffffffffu : ((1u << cnt) - 1u);
        for (int k = 0; k < cnt; k++) {
            uint32_t x = s1[wi * 32 + k];
            for (int b = 0; b < n; b++) if ((x >> b) & 1) h_bp[b * n_words + wi] |= (1u << k);
        }
    }
    for (int wi = 0; wi < w2; wi++) {
        int gw = w1 + wi;
        h_ck[gw] = 2;
        int cnt = std::min(32, s2_len - wi * 32);
        h_vm[gw] = (cnt == 32) ? 0xffffffffu : ((1u << cnt) - 1u);
        for (int k = 0; k < cnt; k++) {
            uint32_t x = s2[wi * 32 + k];
            for (int b = 0; b < n; b++) if ((x >> b) & 1) h_bp[b * n_words + gw] |= (1u << k);
        }
    }

    // Build op catalog
    std::vector<Op> catalog;
    bool seen[32][32] = {};
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        if (!sym) catalog.push_back(make_single(i, j));
        else if (!seen[i][j]) {
            Op op = make_sym_even(i, j, n);
            seen[op.ai][op.aj] = seen[op.bi][op.bj] = true;
            catalog.push_back(op);
        }
    }

    GpuConfig cfg{};
    cfg.n = n; cfg.mode = mode; cfg.sym = sym;
    cfg.target_l = target_l; cfg.max_depth = max_depth;
    cfg.pref_len = pref_len; cfg.n_words = n_words; cfg.n_words_s1 = w1;
    cfg.catalog_len = (int)catalog.size();
    for (auto &c : pref) {
        uint8_t ly = std::max(cfg.pref_wl[c.first], cfg.pref_wl[c.second]) + 1;
        cfg.pref_wl[c.first] = cfg.pref_wl[c.second] = ly;
        if (ly > cfg.base_d) cfg.base_d = ly;
    }

    // Initialize diverse islands at exact target_l by randomized deletion/splitting from seed_ops
    std::vector<IslandState> h_islands(n_islands);
    for (int b = 0; b < n_islands; b++) {
        IslandState &st = h_islands[b];
        memset(&st, 0, sizeof(st));
        uint64_t r = base_seed ^ ((uint64_t)(b + 1) * 0x9e3779b97f4a7c15ULL);
        auto next_r = [&]() {
            r += 0x9e3779b97f4a7c15ULL;
            uint64_t z = r;
            z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
            z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
            return z ^ (z >> 31);
        };
        std::vector<Op> ops = seed_ops;
        auto cur_l_fn = [&]() { int s = pref_len; for (auto &o : ops) s += o.nce(); return s; };
        while (cur_l_fn() > target_l && !ops.empty()) {
            int drop = cur_l_fn() - target_l;
            int idx = (int)(next_r() % ops.size());
            if (ops[idx].nce() <= drop) {
                ops.erase(ops.begin() + idx);
            } else if (sym && drop == 1 && ops[idx].nce() == 2) {
                int w = (int)(next_r() % (n / 2));
                ops[idx] = make_single(w, n - 1 - w);
            } else {
                ops.erase(ops.begin() + idx);
                if (cur_l_fn() < target_l) {
                    int w = (int)(next_r() % (n / 2));
                    ops.push_back(make_single(w, n - 1 - w));
                }
            }
        }
        st.cur_len = st.best_len = (int)ops.size();
        for (int i = 0; i < st.cur_len; i++) st.cur[i] = st.best[i] = ops[i];
        st.cur_fail = st.best_fail = 999999;
        st.cur_e = 99999999ULL;
        for (int i = 0; i < LAHC_LEN; i++) st.lahc[i] = st.cur_e;
        st.rng = next_r();
    }

    uint32_t *d_bp, *d_vm;
    uint8_t *d_ck;
    Op *d_cat;
    IslandState *d_islands;
    uint16_t *d_gls;
    int *d_solved;
    CUDA_CHECK(cudaMalloc(&d_bp, h_bp.size() * 4));
    CUDA_CHECK(cudaMalloc(&d_vm, h_vm.size() * 4));
    CUDA_CHECK(cudaMalloc(&d_ck, h_ck.size()));
    CUDA_CHECK(cudaMalloc(&d_cat, catalog.size() * sizeof(Op)));
    CUDA_CHECK(cudaMalloc(&d_islands, n_islands * sizeof(IslandState)));
    CUDA_CHECK(cudaMalloc(&d_gls, (size_t)n_islands * n_words * sizeof(uint16_t)));
    CUDA_CHECK(cudaMalloc(&d_solved, sizeof(int)));

    CUDA_CHECK(cudaMemcpy(d_bp, h_bp.data(), h_bp.size() * 4, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_vm, h_vm.data(), h_vm.size() * 4, cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_ck, h_ck.data(), h_ck.size(), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_cat, catalog.data(), catalog.size() * sizeof(Op), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemcpy(d_islands, h_islands.data(), n_islands * sizeof(IslandState), cudaMemcpyHostToDevice));
    std::vector<uint16_t> init_gls((size_t)n_islands * n_words, 100);
    CUDA_CHECK(cudaMemcpy(d_gls, init_gls.data(), init_gls.size() * sizeof(uint16_t), cudaMemcpyHostToDevice));
    CUDA_CHECK(cudaMemset(d_solved, 0, sizeof(int)));

    printf("=== SORTFORGE CUDA GPU (%s, %d SMs): N=%d mode=%s sym=%d TARGET_L=%d MAX_D=%d |O|=%d (%d words, %s) islands=%d time=%.1fs ===\n",
        prop.name, prop.multiProcessorCount, n, mode == 0 ? "Sort" : "Median", sym,
        target_l, max_depth, s1_len + s2_len, n_words,
        n_words <= BLOCK_THREADS ? "SINGLE-PASS SMEM+MIDCKPT" : "MULTI-PASS L2",
        n_islands, max_sec);
    fflush(stdout);

    auto t0 = std::chrono::steady_clock::now();
    uint64_t tot_evals = 0;
    uint32_t g_min_fail = 999999;
    std::unordered_set<uint64_t> saved_hashes;
    int saved_near = 0;

    while (true) {
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (dt >= max_sec) break;

        repair_sa_gls_kernel<<<n_islands, BLOCK_THREADS>>>(
            cfg, d_bp, d_vm, d_ck, d_cat, d_islands, d_gls, batch_steps, d_solved
        );
        CUDA_CHECK(cudaDeviceSynchronize());
        tot_evals += (uint64_t)n_islands * (uint64_t)batch_steps;

        int h_solved = 0;
        CUDA_CHECK(cudaMemcpy(&h_solved, d_solved, sizeof(int), cudaMemcpyDeviceToHost));
        CUDA_CHECK(cudaMemcpy(h_islands.data(), d_islands, n_islands * sizeof(IslandState), cudaMemcpyDeviceToHost));

        dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        uint32_t batch_min = 999999;
        int best_b = 0;
        uint64_t tot_gls = 0;
        for (int b = 0; b < n_islands; b++) {
            tot_gls += h_islands[b].gls_bumps;
            if (h_islands[b].best_fail < batch_min) {
                batch_min = h_islands[b].best_fail;
                best_b = b;
            }
            // Save distinct fails <= 4 candidates for CPU CaDiCaL Endgame Sniper!
            if (h_islands[b].best_fail > 0 && h_islands[b].best_fail <= 4 && saved_near < 16) {
                uint64_t h = 0xcbf29ce484222325ULL;
                for (int k = 0; k < h_islands[b].best_len; k++) h = (h ^ h_islands[b].best[k].to_u32()) * 0x100000001b3ULL;
                if (saved_hashes.insert(h).second) {
                    char buf[256];
                    snprintf(buf, sizeof(buf), "%s/%s_GPU_NEAR_N%d_L%d_D%u_F%u_%02d.json",
                        out_dir.c_str(), tag.c_str(), n, target_l, h_islands[b].best_depth, h_islands[b].best_fail, saved_near++);
                    save_json_host(buf, n, pref, h_islands[b].best, h_islands[b].best_len);
                }
            }
        }
        if (batch_min < g_min_fail) g_min_fail = batch_min;
        printf("  [@%5.1fs] %.2fM soft-evals (%.2fM/s) | min_fails=%u (island %d, D=%u) | gls_bumps=%llu | near_saved=%d\n",
            dt, tot_evals / 1e6, tot_evals / dt / 1e6, g_min_fail, best_b, h_islands[best_b].best_depth,
            (unsigned long long)tot_gls, saved_near);
        fflush(stdout);

        if (h_solved > 0) {
            int sb = h_solved - 1;
            char buf[256];
            snprintf(buf, sizeof(buf), "%s/%s_GPU_SOLVED_N%d_L%d_D%u.json",
                out_dir.c_str(), tag.c_str(), n, target_l, h_islands[sb].best_depth);
            save_json_host(buf, n, pref, h_islands[sb].best, h_islands[sb].best_len);
            printf("  ****** GPU CRACKED TARGET=(%d, %u) on island %d -> %s ******\n",
                target_l, h_islands[sb].best_depth, sb, buf);
            break;
        }
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("=== GPU DONE (%.2fs): %.2fM soft-evals (%.2fM/s) | min_fails=%u | near_saved=%d ===\n",
        dt, tot_evals / 1e6, tot_evals / dt / 1e6, g_min_fail, saved_near);
    return 0;
}
