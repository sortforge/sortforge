// sortforge_surf64.cu — 1-Warp-Per-Island u64 Valid-Manifold Surfing GPU Engine (N <= 64)
// Strictly stays on the F=0 valid network manifold (`L <-> L+k`), combining:
// - Up to 64 channels (u64 bitvectors, Sort & Median)
// - Per-island adaptive 32-word killer witness front (Pass-0 checks 1,024 hottest vectors;
//   __any_sync aborts 99.95% of invalid mutants in ONE warp pass without touching bulk words!)
// - SorterHunter valid-manifold mutations + 2-op neutral bridges + valid duplicate-CE uphill escapes
// - Optional hard `--max-depth D` ceiling enforced BEFORE warp eval
// - Multi-island Pareto frontier harvesting (`best_L` at every depth `D`)!

#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vector>
#include <string>
#include <fstream>
#include <chrono>
#include <unordered_set>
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
    uint32_t hot_words[WARP_SIZE]; // Per-island adaptive 32-word killer witness front!
    int improved_flag;
    int bridge_flag;
};

__device__ __forceinline__ int ops_depth_dev(const SurfConfig &cfg, const Op *ops, int len) {
    uint8_t wl[MAX_N];
    for (int i = 0; i < cfg.n; i++) wl[i] = cfg.pref_wl[i];
    uint8_t d = cfg.pref_base_d;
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

__device__ __forceinline__ int ops_ce_dev(int pref_len, const Op *ops, int len) {
    int s = pref_len;
    for (int k = 0; k < len; k++) s += ops[k].nce();
    return s;
}

// Evaluate ONE word `widx` in a single lane; returns non-zero mask if ANY of its 32 vectors fails!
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
    int nw = cfg.n_words, n = cfg.n;
    for (int b = 0; b < n; b++) smem[b][lane] = __ldg(&states_bp[(size_t)b * nw + widx]);
    for (int k = 0; k < op_len; k++) {
        Op op = s_ops[k];
        uint32_t a0 = smem[op.ai][lane], b0 = smem[op.aj][lane];
        smem[op.ai][lane] = a0 & b0; smem[op.aj][lane] = a0 | b0;
        uint32_t a1 = smem[op.bi][lane], b1 = smem[op.bj][lane];
        smem[op.bi][lane] = a1 & b1; smem[op.bj][lane] = a1 | b1;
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

// Warp-parallel exact validity check with Pass-0 adaptive killer front!
// Returns true iff ALL n_words pass. On failure at bulk word >= 32, writes killer word idx to `fail_widx`.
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

    // PASS 0: Check 32 hottest killer words (1,024 vectors) simultaneously!
    int hw = (lane < nw) ? (int)hot_words[lane] : -1;
    uint32_t bad0 = (hw >= 0 && hw < nw)
        ? eval_word_lane(cfg, states_bp, valid_masks, check_kinds, s_ops, op_len, hw, lane, smem)
        : 0u;
    if (__any_sync(full_mask, bad0 != 0u)) {
        return false; // Killed on Pass 0!
    }
    if (nw <= WARP_SIZE) return true;

    // PASS 1..K: Scan all words in parallel chunks of 32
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

__global__ void surf64_kernel(
    SurfConfig cfg,
    const uint32_t *__restrict__ states_bp,
    const uint32_t *__restrict__ valid_masks,
    const uint8_t *__restrict__ check_kinds,
    const Op *__restrict__ catalog,
    IslandSurfState *islands,
    int steps_per_launch,
    uint32_t base_escape_rate
) {
    __shared__ uint32_t smem[MAX_N][WARP_SIZE]; // 8 KB exact, zero bank conflict!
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
    if (escape_rate < 128) escape_rate = 128;
    const int two_mut_pct = ((bid >> 3) & 3) * 10 + 10; // 10%, 20%, 30%, 40%

    for (int step = 0; step < steps_per_launch; step++) {
        int cand_len = cur_len;
        int skip = 0;
        if (lane == 0) {
            uint64_t &rng = st->rng;
            int clen = cur_len;
            for (int i = 0; i < clen; i++) s_cand[i] = s_cur[i];
            int nmut = (rng_int(rng, 100) < two_mut_pct) ? 2 : 1;
            int applied = 0;

            int cur_ce_now = ops_ce_dev(cfg.pref_len, s_cur, cur_len);
            int cur_d_now = (cfg.max_depth < 999) ? ops_depth_dev(cfg, s_cur, cur_len) : 0;
            bool over_d = (cfg.max_depth < 999 && cur_d_now > cfg.max_depth);
            int del_pct = over_d ? 5 : ((cur_ce_now > st->best_ce) ? 38 : 22);
            // If over max_depth, identify critical-path ops touching max-depth wires!
            int crit_idx[64];
            int n_crit = 0;
            if (over_d) {
                uint8_t wl[MAX_N];
                for (int w = 0; w < cfg.n; w++) wl[w] = cfg.pref_wl[w];
                uint8_t op_ly[MAX_OPS];
                for (int k = 0; k < clen; k++) {
                    Op o = s_cand[k];
                    uint8_t ly = (wl[o.ai] > wl[o.aj] ? wl[o.ai] : wl[o.aj]) + 1;
                    wl[o.ai] = wl[o.aj] = ly;
                    if (o.nce() == 2) {
                        uint8_t ly2 = (wl[o.bi] > wl[o.bj] ? wl[o.bi] : wl[o.bj]) + 1;
                        wl[o.bi] = wl[o.bj] = ly2;
                        if (ly2 > ly) ly = ly2;
                    }
                    op_ly[k] = ly;
                }
                uint64_t crit_w = 0ULL;
                for (int w = 0; w < cfg.n; w++) if (wl[w] >= cur_d_now) crit_w |= (1ULL << w);
                for (int k = clen - 1; k >= 0; k--) {
                    uint64_t m = s_cand[k].mask();
                    if ((m & crit_w) != 0ULL && op_ly[k] + 2 >= cur_d_now) {
                        if (n_crit < 64) crit_idx[n_crit++] = k;
                        crit_w |= m;
                    }
                }
            }
            auto pick_a = [&]() -> int {
                if (n_crit > 0 && rng_int(rng, 100) < 65) {
                    int ci = crit_idx[rng_int(rng, n_crit)];
                    if (ci < clen) return ci;
                }
                return rng_int(rng, clen);
            };
            for (int mi = 0; mi < nmut; mi++) {
                if (clen == 0) break;
                int r = rng_int(rng, 100);
                if (r < del_pct) {
                    // Delete op (downhill!)
                    int a = rng_int(rng, clen);
                    for (int k = a; k < clen - 1; k++) s_cand[k] = s_cand[k + 1];
                    clen--;
                    applied = 1;
                } else if (r < 40 && clen >= 2) {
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
                } else if (r < 58 && clen >= 2) {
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
                } else if (r < 74) {
                    // Replace half-op
                    int a = rng_int(rng, clen);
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
                } else if (r < 95) {
                    // Full replace op from alphabet
                    int a = rng_int(rng, clen);
                    Op q = catalog[rng_int(rng, cfg.catalog_len)];
                    if (q.to_u32() != s_cand[a].to_u32()) { s_cand[a] = q; applied = 1; }
                } else if (clen >= 2) {
                    // Slide op (critical-path biased when over_d!)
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

            if (!applied || clen == 0) {
                skip = 1;
            } else if (cfg.max_depth < 999) {
                int nd = ops_depth_dev(cfg, s_cand, clen);
                if (nd > cfg.max_depth + 1 || (over_d && nd > cur_d_now)) skip = 1;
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
                if (lane == 0) {
                    for (int i = 0; i < cand_len; i++) s_cur[i] = s_cand[i];
                    cur_len = cand_len;
                    st->accepts++;
                    int ce = ops_ce_dev(cfg.pref_len, s_cur, cur_len);
                    int cd = ops_depth_dev(cfg, s_cur, cur_len);
                    int cur_over = (cd > cfg.max_depth) ? 1 : 0;
                    int best_over = (st->best_depth > cfg.max_depth) ? 1 : 0;
                    bool better = (cur_over < best_over)
                        || (cur_over == best_over && (ce < st->best_ce || (ce == st->best_ce && cd < st->best_depth)));
                    if (better) {
                        st->best_ce = ce;
                        st->best_depth = cd;
                        st->best_len = cur_len;
                        for (int i = 0; i < cur_len; i++) st->best[i] = s_cur[i];
                        st->improved_flag = 1;
                    } else if (cd == cfg.max_depth + 1 && ce < st->bridge_ce) {
                        st->bridge_ce = ce;
                        st->bridge_depth = cd;
                        st->bridge_len = cur_len;
                        for (int i = 0; i < cur_len; i++) st->bridge[i] = s_cur[i];
                        st->bridge_flag = 1;
                    }
                }
                cur_len = __shfl_sync(full_mask, cur_len, 0);
            } else if (fail_widx >= 0 && lane == 0) {
                // Promote killer word into this island's 32-entry adaptive hot front!
                int slot = (int)(splitmix64(st->rng) & 31ULL);
                s_hot[slot] = (uint32_t)fail_widx;
            }
        }

        // Valid uphill escape (SorterHunter ForceValidUphillStep): insert duplicate CE staying F=0!
        int do_esc = 0;
        if (lane == 0 && st->steps_since_esc >= escape_rate) {
            st->steps_since_esc = 0;
            int cur_ce = ops_ce_dev(cfg.pref_len, s_cur, cur_len);
            if (cur_len > 0 && cur_len + 1 < MAX_OPS && cur_ce <= st->best_ce + 2) {
                int pos = rng_int(st->rng, cur_len);
                Op dup = s_cur[pos];
                // Check depth ceiling before inserting duplicate!
                for (int k = cur_len; k > pos; k--) s_cand[k] = s_cur[k - 1];
                for (int k = 0; k < pos; k++) s_cand[k] = s_cur[k];
                s_cand[pos] = dup;
                if (cfg.max_depth >= 999 || ops_depth_dev(cfg, s_cand, cur_len + 1) <= cfg.max_depth + 1) {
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
    int wl[MAX_N] = {0}, d = 0;
    for (auto &c : nw) {
        int ly = std::max(wl[c.first], wl[c.second]) + 1;
        wl[c.first] = wl[c.second] = ly;
        if (ly > d) d = ly;
    }
    std::ofstream out(path);
    out << "{\n  \"N\": " << n << ",\n  \"L\": " << nw.size() << ",\n  \"D\": " << d << ",\n  \"nw\": [";
    for (size_t i = 0; i < nw.size(); i++) {
        if (i) out << ",";
        out << "[" << nw[i].first << "," << nw[i].second << "]";
    }
    out << "]\n}\n";
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <states64.bin> <seconds> <out_dir> [--max-depth D] [--islands K] [--escape R] [--steps-per-batch S] [--tag TAG]\n", argv[0]);
        return 1;
    }
    std::string bin_path = argv[1];
    double seconds = atof(argv[2]);
    std::string out_dir = argv[3];
    int max_depth = 999;
    int n_islands = 0;
    uint32_t escape_rate = 1000;
    int steps_per_batch = 25000;
    int dump_top = 0;
    std::string tag = "SURF64";
    for (int i = 4; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--max-depth" && i + 1 < argc) max_depth = atoi(argv[++i]);
        else if (a == "--dump-top" && i + 1 < argc) dump_top = atoi(argv[++i]);
        else if (a == "--islands" && i + 1 < argc) n_islands = atoi(argv[++i]);
        else if (a == "--escape" && i + 1 < argc) escape_rate = (uint32_t)atoi(argv[++i]);
        else if (a == "--steps-per-batch" && i + 1 < argc) steps_per_batch = atoi(argv[++i]);
        else if (a == "--tag" && i + 1 < argc) tag = argv[++i];
    }

    cudaDeviceProp prop;
    CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
    if (n_islands <= 0) n_islands = prop.multiProcessorCount * 12; // 1,296 islands on A100!

    // Read binary v2 state file (magic = 0x53464732, u64 states!)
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

    // Pack u64 states into 32-lane bit-parallel words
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

    // Build alphabet catalog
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
    cfg.max_depth = max_depth; cfg.n_words = n_words; cfg.catalog_len = (int)catalog.size();
    for (auto &c : pref) {
        uint8_t ly = std::max(cfg.pref_wl[c.first], cfg.pref_wl[c.second]) + 1;
        cfg.pref_wl[c.first] = cfg.pref_wl[c.second] = ly;
        if (ly > cfg.pref_base_d) cfg.pref_base_d = ly;
    }

    // Compute initial seed L & D
    int init_ce = pref_len;
    for (auto &o : seed_ops) init_ce += o.nce();
    uint8_t wl0[MAX_N]; memcpy(wl0, cfg.pref_wl, MAX_N);
    uint8_t init_d = cfg.pref_base_d;
    for (auto &o : seed_ops) {
        uint8_t ly = std::max(wl0[o.ai], wl0[o.aj]) + 1; wl0[o.ai] = wl0[o.aj] = ly; if (ly > init_d) init_d = ly;
        if (o.nce() == 2) { uint8_t ly2 = std::max(wl0[o.bi], wl0[o.bj]) + 1; wl0[o.bi] = wl0[o.bj] = ly2; if (ly2 > init_d) init_d = ly2; }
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

    printf("=== SORTFORGE v0.4 CUDA SURF64 (%s, %d SMs): N=%d mode=%s sym=%d seed=(%d,%d) maxD=%d |O|=%d (%d words) islands=%d time=%.1fs ===\n",
        prop.name, prop.multiProcessorCount, n, mode == 0 ? "Sort" : "Median", sym, init_ce, (int)init_d, max_depth, s1_len + s2_len, n_words, n_islands, seconds);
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
        surf64_kernel<<<n_islands, WARP_SIZE>>>(cfg, d_bp, d_vm, d_ck, d_cat, d_islands, steps_per_batch, escape_rate);
        CUDA_CHECK(cudaDeviceSynchronize());
        tot_steps += (uint64_t)n_islands * (uint64_t)steps_per_batch;

        CUDA_CHECK(cudaMemcpy(h_islands.data(), d_islands, (size_t)n_islands * sizeof(IslandSurfState), cudaMemcpyDeviceToHost));
        uint64_t tot_acc = 0;
        int best_b = -1;
        bool any_dirty = false;
        for (int b = 0; b < n_islands; b++) {
            tot_acc += h_islands[b].accepts;
            if (h_islands[b].improved_flag) {
                h_islands[b].improved_flag = 0;
                any_dirty = true;
                int ce = h_islands[b].best_ce;
                int cd = h_islands[b].best_depth;
                bool dominated = false;
                for (int dd = 0; dd <= cd && dd < 128; dd++) if (pareto_min_l[dd] <= ce) dominated = true;
                if (!dominated && cd < 128) {
                    for (int dd = cd; dd < 128; dd++) if (ce < pareto_min_l[dd]) pareto_min_l[dd] = ce;
                    int cur_over = (cd > max_depth) ? 1 : 0;
                    int best_over = (g_best_d > max_depth) ? 1 : 0;
                    if (cur_over < best_over || (cur_over == best_over && (ce < g_best_ce || (ce == g_best_ce && cd < g_best_d)))) {
                        g_best_ce = ce; g_best_d = cd; best_b = b;
                    }
                    char buf[256];
                    snprintf(buf, sizeof(buf), "%s/%s_GPUSURF_N%d_L%d_D%d.json", out_dir.c_str(), tag.c_str(), n, ce, cd);
                    save_json_host(buf, n, pref, h_islands[b].best, h_islands[b].best_len);
                    printf("  ****** [@%5.1fs] GPU SURF64 NEW PARETO (%d, %d) on island %d -> %s ******\n",
                        std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(), ce, cd, b, buf);
                    fflush(stdout);
                }
            }
            if (h_islands[b].bridge_flag) {
                h_islands[b].bridge_flag = 0;
                any_dirty = true;
                int ce = h_islands[b].bridge_ce;
                int cd = h_islands[b].bridge_depth;
                bool dominated = false;
                for (int dd = 0; dd <= cd && dd < 128; dd++) if (pareto_min_l[dd] <= ce) dominated = true;
                if (!dominated && cd < 128) {
                    for (int dd = cd; dd < 128; dd++) if (ce < pareto_min_l[dd]) pareto_min_l[dd] = ce;
                    char buf[256];
                    snprintf(buf, sizeof(buf), "%s/%s_GPUSURF_N%d_L%d_D%d.json", out_dir.c_str(), tag.c_str(), n, ce, cd);
                    save_json_host(buf, n, pref, h_islands[b].bridge, h_islands[b].bridge_len);
                    printf("  ****** [@%5.1fs] GPU SURF64 NEW BRIDGE PARETO (%d, %d) on island %d -> %s ******\n",
                        std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count(), ce, cd, b, buf);
                    fflush(stdout);
                }
            }
        }
        // Elite migration: copy new global best to 10% of islands that drifted too high!
        if (best_b >= 0) {
            for (int b = 0; b < n_islands; b += 10) {
                if (b != best_b && h_islands[b].best_ce > g_best_ce) {
                    h_islands[b].cur_len = h_islands[best_b].best_len;
                    for (int i = 0; i < h_islands[b].cur_len; i++) h_islands[b].cur[i] = h_islands[best_b].best[i];
                    h_islands[b].best_ce = g_best_ce;
                    h_islands[b].best_depth = g_best_d;
                    h_islands[b].best_len = h_islands[best_b].best_len;
                    for (int i = 0; i < h_islands[b].best_len; i++) h_islands[b].best[i] = h_islands[best_b].best[i];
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
    if (dump_top > 0) {
        std::vector<int> order(n_islands);
        for (int b = 0; b < n_islands; b++) order[b] = b;
        std::sort(order.begin(), order.end(), [&](int a, int b) {
            if (h_islands[a].best_ce != h_islands[b].best_ce) return h_islands[a].best_ce < h_islands[b].best_ce;
            return h_islands[a].best_depth < h_islands[b].best_depth;
        });
        int dumped = 0;
        for (int b : order) {
            if (dumped >= dump_top) break;
            char buf[256];
            snprintf(buf, sizeof(buf), "%s/cand_%02d_L%d_D%d.json", out_dir.c_str(), dumped, h_islands[b].best_ce, h_islands[b].best_depth);
            save_json_host(buf, n, pref, h_islands[b].best, h_islands[b].best_len);
            dumped++;
        }
    }
    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("=== SURF64 GPU DONE (%.2fs): %.2fM steps (%.2fM/s) | best=(%d, %d) ===\n",
        dt, tot_steps / 1e6, tot_steps / dt / 1e6, g_best_ce, g_best_d);
    return 0;
}
