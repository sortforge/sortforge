// Crossbar-Forge Hardware-Exact SAT Synthesizer & Verifier (C++ / CaDiCaL)
// Covers all 4 Pillar-2 tracks:
//   1. avx512_1reg : Single ZMM (16x32b) vpshufd + vpermd + zero-blend masked vpminsd{k}/vpmaxsd{k}
//   2. avx512_2reg : Dual ZMM (2x16=32) vpermt2d 32->16 universal crossbar + vpshufd + zero-blend
//   3. neon_2x4 / neon_4x4 : Exact AArch64 NEON (vrev64/vext/vtrn/vzip/vuzp) zero-blend register bus
//   4. stream_avx2 / stream_avx512 : Sorted(L) + Unsorted(L) streaming Top-K / SortedTop-K + 4x8 filters
//   5. halfce : AlphaDev-Plus exact 2F+H Half-CE & monotone min/max scalar synthesizer
//
// Build:
//   g++ -O3 -std=c++20 -march=native scripts/crossbar_synth.cpp \
//       -Ithird_party/cadical/src third_party/cadical/build/libcadical.a -o /tmp/crossbar_synth

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#include "ccadical.h"

using Clock = std::chrono::steady_clock;

// ============================================================================
// CaDiCaL wrapper with constant-folding FLit & Sinz sequential counters
// ============================================================================
struct FLit {
    int v; // 0 = False, INT32_MAX = True, otherwise signed DIMACS lit
    static constexpr FLit False() { return {0}; }
    static constexpr FLit True() { return {0x7fffffff}; }
    static constexpr FLit Lit(int l) { return {l}; }
    constexpr bool is_false() const { return v == 0; }
    constexpr bool is_true() const { return v == 0x7fffffff; }
    constexpr FLit neg() const {
        if (is_false()) return True();
        if (is_true()) return False();
        return {-v};
    }
    constexpr bool operator==(const FLit &o) const { return v == o.v; }
};

struct TermState {
    Clock::time_point deadline;
};

static int term_cb(void *state) {
    auto *ts = static_cast<TermState *>(state);
    return Clock::now() >= ts->deadline ? 1 : 0;
}

struct Sat {
    CCaDiCaL *raw;
    int nvars = 0;
    TermState ts;

    explicit Sat(int64_t timeout_ms = 60000) {
        raw = ccadical_init();
        ts.deadline = Clock::now() + std::chrono::milliseconds(timeout_ms);
        ccadical_set_terminate(raw, &ts, term_cb);
    }
    ~Sat() { ccadical_release(raw); }

    void set_timeout_ms(int64_t ms) {
        ts.deadline = Clock::now() + std::chrono::milliseconds(ms);
    }
    void set_unsat_mode() {
        ccadical_set_option(raw, "stabilize", 0);
        ccadical_set_option(raw, "walk", 0);
    }
    int new_var() { return ++nvars; }

    void add_clause(std::initializer_list<int> lits) {
        for (int l : lits) ccadical_add(raw, l);
        ccadical_add(raw, 0);
    }
    void add_clause_vec(const std::vector<int> &lits) {
        for (int l : lits) ccadical_add(raw, l);
        ccadical_add(raw, 0);
    }
    void add_fclause(std::initializer_list<FLit> lits) {
        for (FLit fl : lits) if (fl.is_true()) return;
        for (FLit fl : lits) if (!fl.is_false()) ccadical_add(raw, fl.v);
        ccadical_add(raw, 0);
    }
    void add_fclause_vec(const std::vector<FLit> &lits) {
        for (FLit fl : lits) if (fl.is_true()) return;
        for (FLit fl : lits) if (!fl.is_false()) ccadical_add(raw, fl.v);
        ccadical_add(raw, 0);
    }

    int solve() { return ccadical_solve(raw); }
    bool val(int v) const { return ccadical_val(raw, v) > 0; }

    void encode_exactly_one(const std::vector<int> &vars) {
        add_clause_vec(vars);
        size_t m = vars.size();
        if (m <= 8) {
            for (size_t a = 0; a < m; ++a)
                for (size_t b = a + 1; b < m; ++b)
                    add_clause({-vars[a], -vars[b]});
        } else {
            int sp = new_var();
            add_clause({-vars[0], sp});
            for (size_t k = 1; k + 1 < m; ++k) {
                int sc = new_var();
                add_clause({-vars[k], sc});
                add_clause({-sp, sc});
                add_clause({-vars[k], -sp});
                sp = sc;
            }
            add_clause({-vars[m - 1], -sp});
        }
    }

    void encode_at_most_k(const std::vector<int> &vars, int k) {
        int m = (int)vars.size();
        if (k >= m) return;
        if (k < 0) { add_clause({}); return; }
        if (k == 0) {
            for (int v : vars) add_clause({-v});
            return;
        }
        int K = k + 1;
        std::vector<int> prev(K);
        for (int j = 0; j < K; ++j) prev[j] = new_var();
        add_clause({-vars[0], prev[0]});
        for (int j = 1; j < K; ++j) add_clause({-prev[j]});
        for (int i = 1; i < m; ++i) {
            std::vector<int> cur(K);
            for (int j = 0; j < K; ++j) cur[j] = new_var();
            add_clause({-vars[i], cur[0]});
            add_clause({-prev[0], cur[0]});
            for (int j = 1; j < K; ++j) {
                add_clause({-vars[i], -prev[j - 1], cur[j]});
                add_clause({-prev[j], cur[j]});
            }
            prev.swap(cur);
        }
        add_clause({-prev[k]});
    }

    // Encode a -> (b == (c & d))
    void encode_imp_and(FLit a, FLit b, FLit c, FLit d) {
        add_fclause({a.neg(), b.neg(), c});
        add_fclause({a.neg(), b.neg(), d});
        add_fclause({a.neg(), b, c.neg(), d.neg()});
    }
    // Encode a -> (b == (c | d))
    void encode_imp_or(FLit a, FLit b, FLit c, FLit d) {
        add_fclause({a.neg(), b, c.neg()});
        add_fclause({a.neg(), b, d.neg()});
        add_fclause({a.neg(), b.neg(), c, d});
    }
    // Encode a -> (b == c)
    void encode_imp_eq(FLit a, FLit b, FLit c) {
        add_fclause({a.neg(), b.neg(), c});
        add_fclause({a.neg(), b, c.neg()});
    }
    // Unconditional lo = c & d, hi = c | d (constant-folding!)
    FLit mk_and(FLit c, FLit d) {
        if (c.is_false() || d.is_false()) return FLit::False();
        if (c.is_true()) return d;
        if (d.is_true()) return c;
        if (c == d) return c;
        FLit v = FLit::Lit(new_var());
        add_fclause({v.neg(), c});
        add_fclause({v.neg(), d});
        add_fclause({v, c.neg(), d.neg()});
        return v;
    }
    FLit mk_or(FLit c, FLit d) {
        if (c.is_true() || d.is_true()) return FLit::True();
        if (c.is_false()) return d;
        if (d.is_false()) return c;
        if (c == d) return c;
        FLit v = FLit::Lit(new_var());
        add_fclause({v, c.neg()});
        add_fclause({v, d.neg()});
        add_fclause({v.neg(), c, d});
        return v;
    }
};

// ============================================================================
// Task specification (Sort, TopK, SortedTopK, Median)
// ============================================================================
enum class TaskKind { Sort, TopK, SortedTopK, Median };

struct Task {
    TaskKind kind;
    int k = 0;

    static Task parse(const std::string &s) {
        if (s == "sort") return {TaskKind::Sort, 0};
        if (s == "median") return {TaskKind::Median, 0};
        if (s.rfind("topk:", 0) == 0) return {TaskKind::TopK, std::stoi(s.substr(5))};
        if (s.rfind("stopk:", 0) == 0) return {TaskKind::SortedTopK, std::stoi(s.substr(6))};
        fprintf(stderr, "Unknown task: %s\n", s.c_str());
        exit(1);
    }
    std::string label() const {
        switch (kind) {
            case TaskKind::Sort: return "sort";
            case TaskKind::Median: return "median";
            case TaskKind::TopK: return "topk" + std::to_string(k);
            case TaskKind::SortedTopK: return "stopk" + std::to_string(k);
        }
        return "";
    }

    bool check_output(int n, uint64_t x, uint64_t y) const {
        int ones = __builtin_popcountll(x);
        int zeros = n - ones;
        switch (kind) {
            case TaskKind::Sort: {
                uint64_t want = (ones == 0) ? 0ULL : (((1ULL << ones) - 1ULL) << zeros);
                return y == want;
            }
            case TaskKind::TopK: {
                uint64_t km = (k == 64) ? ~0ULL : ((1ULL << k) - 1ULL);
                int z_in_k = k - __builtin_popcountll(y & km);
                return z_in_k == std::min(zeros, k);
            }
            case TaskKind::SortedTopK: {
                int wz = std::min(zeros, k);
                int wo = k - wz;
                uint64_t want = (wo == 0) ? 0ULL : (((1ULL << wo) - 1ULL) << wz);
                uint64_t km = (k == 64) ? ~0ULL : ((1ULL << k) - 1ULL);
                return (y & km) == want;
            }
            case TaskKind::Median: {
                int m = n / 2;
                if (n % 2 == 1) {
                    int bit = (int)((y >> m) & 1ULL);
                    return bit == (ones > m ? 1 : 0);
                } else {
                    // Two middle wires {m-1, m} hold the two middle elements (in either order)
                    int b0 = (int)((y >> (m - 1)) & 1ULL);
                    int b1 = (int)((y >> m) & 1ULL);
                    if (ones <= m - 1) return b0 == 0 && b1 == 0;
                    if (ones >= m + 1) return b0 == 1 && b1 == 1;
                    // ones == m: one 0 and one 1 across {m-1, m}
                    return (b0 + b1) == 1;
                }
            }
        }
        return false;
    }

    void encode_postcond(int n, Sat &sat, uint64_t x, const std::vector<FLit> &out_w) const {
        int ones = __builtin_popcountll(x);
        int zeros = n - ones;
        switch (kind) {
            case TaskKind::Sort:
                for (int i = 0; i < n; ++i)
                    sat.add_fclause({i < zeros ? out_w[i].neg() : out_w[i]});
                break;
            case TaskKind::TopK:
                if (zeros >= k) {
                    for (int i = 0; i < k; ++i) sat.add_fclause({out_w[i].neg()});
                }
                if (zeros <= k) {
                    for (int i = k; i < n; ++i) sat.add_fclause({out_w[i]});
                }
                break;
            case TaskKind::SortedTopK: {
                int wz = std::min(zeros, k);
                for (int i = 0; i < k; ++i)
                    sat.add_fclause({i < wz ? out_w[i].neg() : out_w[i]});
                break;
            }
            case TaskKind::Median: {
                int m = n / 2;
                if (n % 2 == 1) {
                    sat.add_fclause({ones > m ? out_w[m] : out_w[m].neg()});
                } else {
                    if (ones <= m - 1) {
                        sat.add_fclause({out_w[m - 1].neg()});
                        sat.add_fclause({out_w[m].neg()});
                    } else if (ones >= m + 1) {
                        sat.add_fclause({out_w[m - 1]});
                        sat.add_fclause({out_w[m]});
                    } else {
                        // ones == m: exact XOR(out_w[m-1], out_w[m])
                        sat.add_fclause({out_w[m - 1], out_w[m]});
                        sat.add_fclause({out_w[m - 1].neg(), out_w[m].neg()});
                    }
                }
                break;
            }
        }
    }
};

// Exact Tseitin verification for arbitrary CE sequence on N <= 64 wires, optional sorted prefix
static bool verify_ces_tseitin(
    int n,
    Task task,
    const std::vector<std::pair<int, int>> &ces,
    int sorted_prefix,
    uint64_t &cex_out
) {
    // Helper to check a specific violation
    auto check_slice = [&](int force_ones, bool expect_ones_median) -> bool {
        Sat sat(60000);
        std::vector<int> inp(n);
        for (int i = 0; i < n; ++i) inp[i] = sat.new_var();
        // Sorted prefix constraint: inp[0] <= inp[1] <= ... <= inp[sorted_prefix-1]
        for (int i = 0; i + 1 < sorted_prefix; ++i) {
            sat.add_clause({-inp[i], inp[i + 1]});
        }
        std::vector<int> w = inp;
        for (auto [lo, hi] : ces) {
            int a = w[lo], b = w[hi];
            if (a == b) continue;
            int vlo = sat.new_var(), vhi = sat.new_var();
            sat.add_clause({-vlo, a});
            sat.add_clause({-vlo, b});
            sat.add_clause({-a, -b, vlo});
            sat.add_clause({-a, vhi});
            sat.add_clause({-b, vhi});
            sat.add_clause({-vhi, a, b});
            w[lo] = vlo;
            w[hi] = vhi;
        }
        if (force_ones >= 0) {
            // Exact Hamming weight = force_ones via sequential DP
            int target = force_ones;
            std::vector<int> prev(target + 1, 0);
            for (int idx = 0; idx < n; ++idx) {
                int i = idx + 1;
                int x = inp[idx];
                std::vector<int> cur(target + 1, 0);
                int s_lo = std::max(0, target - (n - i));
                int s_hi = std::min(i, target);
                for (int s = s_lo; s <= s_hi; ++s) {
                    int v = sat.new_var();
                    cur[s] = v;
                    if (i == 1) {
                        if (s == 0) { sat.add_clause({-v, -x}); sat.add_clause({v, x}); }
                        else { sat.add_clause({-v, x}); sat.add_clause({v, -x}); }
                    } else {
                        int a = prev[s];
                        int b = (s > 0) ? prev[s - 1] : 0;
                        if (a && b) {
                            sat.add_clause({x, -a, v});
                            sat.add_clause({x, a, -v});
                            sat.add_clause({-x, -b, v});
                            sat.add_clause({-x, b, -v});
                        } else if (a) {
                            sat.add_clause({-v, -x});
                            sat.add_clause({-v, a});
                            sat.add_clause({x, -a, v});
                        } else if (b) {
                            sat.add_clause({-v, x});
                            sat.add_clause({-v, b});
                            sat.add_clause({-x, -b, v});
                        } else {
                            sat.add_clause({-v});
                        }
                    }
                }
                prev.swap(cur);
            }
            sat.add_clause({prev[target]});
        }

        if (task.kind == TaskKind::Sort) {
            std::vector<int> viol;
            for (int i = 0; i + 1 < n; ++i) {
                int b = sat.new_var();
                sat.add_clause({-b, w[i]});
                sat.add_clause({-b, -w[i + 1]});
                viol.push_back(b);
            }
            sat.add_clause_vec(viol);
        } else if (task.kind == TaskKind::TopK) {
            // exists i < k: w[i]=1 AND exists j >= k: w[j]=0
            std::vector<int> cl1(w.begin(), w.begin() + task.k);
            std::vector<int> cl2;
            for (int j = task.k; j < n; ++j) cl2.push_back(-w[j]);
            sat.add_clause_vec(cl1);
            sat.add_clause_vec(cl2);
        } else if (task.kind == TaskKind::SortedTopK) {
            std::vector<int> viol;
            for (int i = 0; i + 1 < task.k; ++i) {
                int b = sat.new_var();
                sat.add_clause({-b, w[i]});
                sat.add_clause({-b, -w[i + 1]});
                viol.push_back(b);
            }
            int pv = sat.new_var();
            std::vector<int> cl1 = {-pv};
            for (int i = 0; i < task.k; ++i) cl1.push_back(w[i]);
            sat.add_clause_vec(cl1);
            std::vector<int> cl2 = {-pv};
            for (int j = task.k; j < n; ++j) cl2.push_back(-w[j]);
            sat.add_clause_vec(cl2);
            viol.push_back(pv);
            sat.add_clause_vec(viol);
        } else if (task.kind == TaskKind::Median) {
            int m = n / 2;
            if (n % 2 == 1) {
                sat.add_clause({expect_ones_median ? -w[m] : w[m]});
            } else {
                if (expect_ones_median) {
                    sat.add_clause({-w[m - 1], -w[m]});
                } else {
                    sat.add_clause({w[m - 1], w[m]});
                }
            }
        }
        int res = sat.solve();
        if (res == 20) return true;
        if (res == 10) {
            uint64_t x = 0;
            for (int i = 0; i < n; ++i) if (sat.val(inp[i])) x |= (1ULL << i);
            cex_out = x;
            return false;
        }
        fprintf(stderr, "Tseitin verifier timeout!\n");
        exit(2);
    };

    if (task.kind == TaskKind::Median) {
        int m = n / 2;
        if (n % 2 == 1) {
            if (!check_slice(m, false)) return false;
            if (!check_slice(m + 1, true)) return false;
            return true;
        } else {
            if (!check_slice(m - 1, false)) return false;
            if (!check_slice(m + 1, true)) return false;
            return true;
        }
    }
    return check_slice(-1, false);
}

// Fast 64-way bit-parallel verifier for arbitrary CE sequence
static std::vector<uint64_t> verify_ces_fast(
    int n,
    Task task,
    const std::vector<std::pair<int, int>> &ces,
    int sorted_prefix,
    int max_found = 16
) {
    static constexpr uint64_t BASIS[6] = {
        0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL, 0xF0F0F0F0F0F0F0F0ULL,
        0xFF00FF00FF00FF00ULL, 0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL
    };
    auto eval_one = [&](uint64_t x) -> uint64_t {
        uint64_t y = x;
        for (auto [lo, hi] : ces) {
            uint64_t a = (y >> lo) & 1ULL;
            uint64_t b = (y >> hi) & 1ULL;
            if (a > b) y ^= (1ULL << lo) | (1ULL << hi);
        }
        return y;
    };

    std::vector<uint64_t> bad;
    if (sorted_prefix > 0 && n - sorted_prefix <= 16) {
        int rem = n - sorted_prefix;
        uint64_t total_rem = 1ULL << rem;
        for (int z0 = 0; z0 <= sorted_prefix; ++z0) {
            int o0 = sorted_prefix - z0;
            uint64_t pref = (o0 == 0) ? 0ULL : (((1ULL << o0) - 1ULL) << z0);
            for (uint64_t r = 0; r < total_rem; ++r) {
                uint64_t x = pref | (r << sorted_prefix);
                uint64_t y = eval_one(x);
                if (!task.check_output(n, x, y)) {
                    bad.push_back(x);
                    if ((int)bad.size() >= max_found) return bad;
                }
            }
        }
        return bad;
    }

    if (sorted_prefix == 0 && n <= 16) {
        uint64_t wires[64];
        if (n <= 6) {
            uint64_t total = 1ULL << n;
            for (uint64_t x = 0; x < total; ++x) {
                if (!task.check_output(n, x, eval_one(x))) {
                    bad.push_back(x);
                    if ((int)bad.size() >= max_found) return bad;
                }
            }
            return bad;
        }
        uint64_t hi_cnt = 1ULL << (n - 6);
        for (uint64_t hi = 0; hi < hi_cnt; ++hi) {
            for (int w = 0; w < 6; ++w) wires[w] = BASIS[w];
            for (int w = 6; w < n; ++w)
                wires[w] = ((hi >> (w - 6)) & 1ULL) ? ~0ULL : 0ULL;
            for (auto [lo, hiw] : ces) {
                uint64_t a = wires[lo], b = wires[hiw];
                wires[lo] = a & b;
                wires[hiw] = a | b;
            }
            uint64_t bm = 0;
            if (task.kind == TaskKind::Sort) {
                for (int i = 0; i + 1 < n; ++i) bm |= wires[i] & ~wires[i + 1];
            } else if (task.kind == TaskKind::TopK) {
                uint64_t any_in = 0, all_out = ~0ULL;
                for (int i = 0; i < task.k; ++i) any_in |= wires[i];
                for (int i = task.k; i < n; ++i) all_out &= wires[i];
                bm = any_in & ~all_out;
            } else if (task.kind == TaskKind::SortedTopK) {
                uint64_t any_in = 0, all_out = ~0ULL;
                for (int i = 0; i < task.k; ++i) any_in |= wires[i];
                for (int i = task.k; i < n; ++i) all_out &= wires[i];
                bm = any_in & ~all_out;
                for (int i = 0; i + 1 < task.k; ++i) bm |= wires[i] & ~wires[i + 1];
            } else if (task.kind == TaskKind::Median) {
                // Check lane-by-lane on the 64 states (super fast for N<=16: only 1024 outer iters)
                for (int lane = 0; lane < 64; ++lane) {
                    uint64_t x = (hi << 6) | (uint64_t)lane;
                    int ones = __builtin_popcountll(x);
                    int m = n / 2;
                    bool ok = true;
                    if (n % 2 == 1) {
                        int b = (int)((wires[m] >> lane) & 1ULL);
                        ok = (b == (ones > m ? 1 : 0));
                    } else {
                        int b0 = (int)((wires[m - 1] >> lane) & 1ULL);
                        int b1 = (int)((wires[m] >> lane) & 1ULL);
                        if (ones <= m - 1) ok = (b0 == 0 && b1 == 0);
                        else if (ones >= m + 1) ok = (b0 == 1 && b1 == 1);
                        else ok = (b0 + b1 == 1);
                    }
                    if (!ok) bm |= (1ULL << lane);
                }
            }
            while (bm && (int)bad.size() < max_found) {
                int lane = __builtin_ctzll(bm);
                bm &= bm - 1;
                bad.push_back((hi << 6) | (uint64_t)lane);
            }
            if ((int)bad.size() >= max_found) return bad;
        }
        return bad;
    }

    // Random sampling then exact Tseitin!
    uint64_t rng = 0x9e3779b97f4a7c15ULL ^ (uint64_t)ces.size() * 0xbf58476d1ce4e5b9ULL;
    uint64_t mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
    for (int t = 0; t < 16384; ++t) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        uint64_t x = rng & mask;
        if (sorted_prefix > 0) {
            int z0 = (int)(rng % (sorted_prefix + 1));
            int o0 = sorted_prefix - z0;
            uint64_t pref = (o0 == 0) ? 0ULL : (((1ULL << o0) - 1ULL) << z0);
            uint64_t rest = (x >> sorted_prefix) << sorted_prefix;
            x = pref | rest;
        }
        if (!task.check_output(n, x, eval_one(x))) {
            bad.push_back(x);
            if ((int)bad.size() >= max_found) return bad;
        }
    }
    if (!bad.empty()) return bad;
    uint64_t cex = 0;
    if (!verify_ces_tseitin(n, task, ces, sorted_prefix, cex)) {
        bad.push_back(cex);
    }
    return bad;
}

// ============================================================================
// MODE 1: AVX-512 1x16 (`vpshufd` + `vpermd` + zero-blend masked `vpminsd{k}`)
// ============================================================================
static const std::array<std::array<int, 4>, 9> VPSHUFD_INVS = {{
    {1, 0, 2, 3}, {2, 1, 0, 3}, {3, 1, 2, 0},
    {0, 2, 1, 3}, {0, 3, 2, 1}, {0, 1, 3, 2},
    {1, 0, 3, 2}, {2, 3, 0, 1}, {3, 2, 1, 0}
}};

static bool is_vshufi32x4_perm(int n, const std::vector<int> &perm) {
    if (n != 16) return false;
    for (int blk = 0; blk < 4; ++blk) {
        int dst_blk = perm[blk * 4] / 4;
        for (int off = 0; off < 4; ++off) {
            if (perm[blk * 4 + off] != dst_blk * 4 + off) return false;
        }
    }
    return true;
}

static bool run_avx512_1reg(Task task, int depth, int max_cross, int timeout_sec, const std::string &out_path) {
    constexpr int N = 16;
    auto t0 = Clock::now();
    fprintf(stderr, "[avx512_1reg] N=16 task=%s D=%d max_cross=%d\n",
            task.label().c_str(), depth, max_cross);

    Sat sat(timeout_sec * 1000LL);
    std::vector<std::vector<std::vector<int>>> g(depth, std::vector<std::vector<int>>(N, std::vector<int>(N, 0)));
    std::vector<std::vector<int>> idle(depth, std::vector<int>(N, 0));
    std::vector<int> is_cross(depth, 0);

    for (int l = 0; l < depth; ++l) {
        is_cross[l] = sat.new_var();
        std::vector<int> modes = {is_cross[l]};
        std::vector<int> intra_sel(9);
        for (int k = 0; k < 9; ++k) {
            intra_sel[k] = sat.new_var();
            modes.push_back(intra_sel[k]);
        }
        sat.encode_exactly_one(modes);

        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                if (i != j) g[l][i][j] = sat.new_var();

        for (int w = 0; w < N; ++w) {
            idle[l][w] = sat.new_var();
            std::vector<int> inc = {idle[l][w]};
            for (int o = 0; o < N; ++o) if (o != w) {
                inc.push_back(g[l][w][o]);
                inc.push_back(g[l][o][w]);
            }
            sat.encode_exactly_one(inc);
        }

        for (int ki = 0; ki < 9; ++ki) {
            int sv = intra_sel[ki];
            for (int i = 0; i < N; ++i) {
                int blk = i / 4, off = i % 4;
                int partner = blk * 4 + VPSHUFD_INVS[ki][off];
                for (int j = 0; j < N; ++j) {
                    if (i != j && j != partner) sat.add_clause({-sv, -g[l][i][j]});
                }
                if (partner == i) sat.add_clause({-sv, idle[l][i]});
            }
        }
    }
    sat.encode_at_most_k(is_cross, max_cross);

    auto add_example = [&](uint64_t x) {
        std::vector<FLit> cur(N);
        for (int w = 0; w < N; ++w) cur[w] = ((x >> w) & 1ULL) ? FLit::True() : FLit::False();
        for (int l = 0; l < depth; ++l) {
            std::vector<FLit> nxt(N);
            for (int w = 0; w < N; ++w) nxt[w] = FLit::Lit(sat.new_var());
            for (int w = 0; w < N; ++w) {
                sat.encode_imp_eq(FLit::Lit(idle[l][w]), nxt[w], cur[w]);
                for (int o = 0; o < N; ++o) if (o != w) {
                    sat.encode_imp_and(FLit::Lit(g[l][w][o]), nxt[w], cur[w], cur[o]);
                    sat.encode_imp_or(FLit::Lit(g[l][o][w]), nxt[w], cur[w], cur[o]);
                }
            }
            cur.swap(nxt);
        }
        task.encode_postcond(N, sat, x, cur);
    };

    // Smart initial seeds
    std::vector<uint64_t> seeds;
    uint64_t rng = 0x123456789abcdefULL;
    for (int s = 0; s < 40; ++s) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        uint64_t x = rng & 0xFFFFULL;
        if (x != 0 && x != 0xFFFFULL) seeds.push_back(x);
    }
    // Block-concentrated seeds (force cross-128b bottlenecks immediately!)
    seeds.push_back(0x000F); seeds.push_back(0x00F0); seeds.push_back(0x0F00); seeds.push_back(0xF000);
    seeds.push_back(0x00FF); seeds.push_back(0xFF00); seeds.push_back(0x0F0F); seeds.push_back(0xF0F0);
    seeds.push_back(0x0001); seeds.push_back(0x0010); seeds.push_back(0x0100); seeds.push_back(0x1000);
    seeds.push_back(0xFFFE); seeds.push_back(0xFFEF); seeds.push_back(0xFEFF); seeds.push_back(0xEFFF);
    std::sort(seeds.begin(), seeds.end());
    seeds.erase(std::unique(seeds.begin(), seeds.end()), seeds.end());
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        int64_t rem_ms = std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms);
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[avx512_1reg %s D=%d C<=%d] TIMEOUT (%.2fs, %d iters, %d ex)\n",
                    task.label().c_str(), depth, max_cross, elapsed_ms / 1000.0, iters, total_ex);
            return false;
        }
        sat.set_timeout_ms(rem_ms);
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[avx512_1reg %s D=%d C<=%d] PROVEN UNSAT in %.2fs (%d iters, %d ex)\n",
                    task.label().c_str(), depth, max_cross, sec, iters, total_ex);
            return false;
        }
        if (res != 10) {
            fprintf(stderr, "[avx512_1reg %s D=%d C<=%d] TIMEOUT in %.2fs (%d iters, %d ex)\n",
                    task.label().c_str(), depth, max_cross, sec, iters, total_ex);
            return false;
        }
        std::vector<std::vector<std::pair<int, int>>> layers(depth);
        std::vector<std::pair<int, int>> flat;
        std::vector<bool> cflags(depth);
        for (int l = 0; l < depth; ++l) {
            cflags[l] = sat.val(is_cross[l]);
            for (int i = 0; i < N; ++i)
                for (int j = 0; j < N; ++j)
                    if (i != j && sat.val(g[l][i][j])) {
                        layers[l].push_back({i, j});
                        flat.push_back({i, j});
                    }
        }
        auto cex = verify_ces_fast(N, task, flat, 0, 16);
        if (cex.empty()) {
            int n_cross = 0;
            for (bool c : cflags) if (c) ++n_cross;
            // Compute Half-CE live analysis (backwards liveness for masked vpminsd{k})
            std::vector<bool> live(N, false);
            if (task.kind == TaskKind::Sort) std::fill(live.begin(), live.end(), true);
            else if (task.kind == TaskKind::TopK || task.kind == TaskKind::SortedTopK)
                for (int i = 0; i < task.k; ++i) live[i] = true;
            else if (task.kind == TaskKind::Median) { live[7] = true; live[8] = true; }

            std::vector<uint16_t> mask_lo(depth, 0), mask_hi(depth, 0);
            int half_layers = 0;
            for (int l = depth - 1; l >= 0; --l) {
                uint16_t mlo = 0, mhi = 0;
                for (auto [lo, hi] : layers[l]) {
                    if (live[lo]) mlo |= (uint16_t)(1u << lo);
                    if (live[hi]) mhi |= (uint16_t)(1u << hi);
                }
                mask_lo[l] = mlo;
                mask_hi[l] = mhi;
                if (mlo == 0 || mhi == 0) ++half_layers;
                for (auto [lo, hi] : layers[l]) {
                    if (live[lo] || live[hi]) { live[lo] = true; live[hi] = true; }
                }
            }
            fprintf(stderr,
                    "[avx512_1reg %s D=%d] VERIFIED 2^16! cross=%d intra=%d CEs=%zu masked_half_layers=%d (%.2fs, %d iters, %d ex)\n",
                    task.label().c_str(), depth, n_cross, depth - n_cross, flat.size(), half_layers, sec, iters, total_ex);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"avx512-1reg-masked\",\n";
                f << "  \"isa\": \"AVX-512\",\n";
                f << "  \"lanes\": 16,\n";
                f << "  \"n\": 16,\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"depth\": " << depth << ",\n";
                f << "  \"cross_128b\": " << n_cross << ",\n";
                f << "  \"intra_vpshufd\": " << (depth - n_cross) << ",\n";
                f << "  \"blends\": 0,\n";
                f << "  \"masked_half_layers\": " << half_layers << ",\n";
                f << "  \"ces\": " << flat.size() << ",\n";
                f << "  \"verified\": \"exhaustive_2_16\",\n";
                f << "  \"layers\": [\n";
                for (int l = 0; l < depth; ++l) {
                    std::vector<int> perm(N);
                    std::iota(perm.begin(), perm.end(), 0);
                    for (auto [lo, hi] : layers[l]) { perm[lo] = hi; perm[hi] = lo; }
                    std::string kind = !cflags[l] ? "vpshufd" : (is_vshufi32x4_perm(N, perm) ? "vshufi32x4" : "vpermd");
                    f << "    {\"layer\": " << l << ", \"kind\": \"" << kind << "\", \"perm\": [";
                    for (int i = 0; i < N; ++i) f << perm[i] << (i + 1 < N ? "," : "");
                    f << "], \"k_min\": \"0x" << std::hex << mask_lo[l]
                      << "\", \"k_max\": \"0x" << mask_hi[l] << std::dec << "\", \"ces\": [";
                    for (size_t idx = 0; idx < layers[l].size(); ++idx) {
                        f << "[" << layers[l][idx].first << "," << layers[l][idx].second << "]"
                          << (idx + 1 < layers[l].size() ? "," : "");
                    }
                    f << "]}" << (l + 1 < depth ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : cex) add_example(x);
        total_ex += (int)cex.size();
    }
}

// ============================================================================
// MODE 2: AVX-512 2x16 (`vpermt2d` 32->16 Universal Two-Register Crossbar)
// Alternating/mixed schedule of:
//   - "vert"          : free vertical vpminsd/vpmaxsd(r0, r1) (0 shfl, 0 blends)
//   - "vpshufd_r1"    : 1-cycle vpshufd(r1) + vertical vpminsd/vpmaxsd (0 cross, 0 blends)
//   - "vpshufd_both"  : parallel intra-128b vpshufd on r0 and r1 (0 cross, 0 blends via {k})
//   - "vpermt2d"      : A=vpermt2d(r0,idxA,r1), B=vpermt2d(r0,idxB,r1), r0=min(A,B), r1=max(A,B)
//                       (ANY 16 disjoint CEs across all 32 wires! 0 blends!)
// Supports arbitrary fixed schedule string e.g. "S,S,S,V,X,X,S,V" or SAT-chosen intra/cross!
// ============================================================================
// Mode 2a: General 32-wire depth-D with at most C cross-128b layers (each cross-128b layer = 1 vpermt2d pair,
//          each intra-128b layer = parallel vpshufd on r0 & r1 OR free vertical r0<->r1!).
// Notice: A "vert" layer (pairs (i, 16+i)) costs 0 shuffles AND 0 blends!
// A "vpshufd_both" layer costs 2x 1c vpshufd (1c latency, 0 cross-128b, 0 blends with {k})!
// A "vpermt2d" layer costs 2x vpermt2d (3c latency, 1 cross-register round, 0 blends)!
static bool run_avx512_2reg_crossbar(
    Task task,
    int depth,
    int max_vpermt2d,
    int timeout_sec,
    const std::string &out_path
) {
    constexpr int N = 32;
    auto t0 = Clock::now();
    fprintf(stderr, "[avx512_2x16_vpermt2d] N=32 task=%s D=%d max_vpermt2d=%d\n",
            task.label().c_str(), depth, max_vpermt2d);

    Sat sat(timeout_sec * 1000LL);
    // Layer modes:
    //   mode_vert[l]     : ONLY pairs (i, 16+i) for i in 0..15 (0 shuffles, 0 blends!)
    //   mode_intra[l][k] : uniform vpshufd involution k on all eight 128b blocks (0 cross-128b!)
    //   mode_cross[l]    : arbitrary 16 disjoint CEs across all 32 wires via 2x vpermt2d (0 blends!)
    std::vector<int> mode_vert(depth), mode_cross(depth);
    std::vector<std::vector<int>> mode_intra(depth, std::vector<int>(9));
    // To keep CNF lean on N=32, only allocate g[l][i][j] for all i!=j
    std::vector<std::vector<std::vector<int>>> g(depth, std::vector<std::vector<int>>(N, std::vector<int>(N, 0)));
    std::vector<std::vector<int>> idle(depth, std::vector<int>(N, 0));

    for (int l = 0; l < depth; ++l) {
        mode_vert[l] = sat.new_var();
        mode_cross[l] = sat.new_var();
        std::vector<int> modes = {mode_vert[l], mode_cross[l]};
        for (int k = 0; k < 9; ++k) {
            mode_intra[l][k] = sat.new_var();
            modes.push_back(mode_intra[l][k]);
        }
        sat.encode_exactly_one(modes);

        for (int i = 0; i < N; ++i)
            for (int j = 0; j < N; ++j)
                if (i != j) g[l][i][j] = sat.new_var();

        for (int w = 0; w < N; ++w) {
            idle[l][w] = sat.new_var();
            std::vector<int> inc = {idle[l][w]};
            for (int o = 0; o < N; ++o) if (o != w) {
                inc.push_back(g[l][w][o]);
                inc.push_back(g[l][o][w]);
            }
            sat.encode_exactly_one(inc);
        }

        // If mode_vert[l]: only pairs (i, i^16) allowed!
        for (int i = 0; i < N; ++i) {
            int partner = i ^ 16;
            for (int j = 0; j < N; ++j) {
                if (i != j && j != partner) sat.add_clause({-mode_vert[l], -g[l][i][j]});
            }
        }
        // If mode_intra[l][k]: only intra-128b pairs (blk*4 + off, blk*4 + inv[off]) allowed!
        for (int ki = 0; ki < 9; ++ki) {
            int sv = mode_intra[l][ki];
            for (int i = 0; i < N; ++i) {
                int blk = i / 4, off = i % 4;
                int partner = blk * 4 + VPSHUFD_INVS[ki][off];
                for (int j = 0; j < N; ++j) {
                    if (i != j && j != partner) sat.add_clause({-sv, -g[l][i][j]});
                }
                if (partner == i) sat.add_clause({-sv, idle[l][i]});
            }
        }
    }
    sat.encode_at_most_k(mode_cross, max_vpermt2d);

    auto add_example = [&](uint64_t x) {
        std::vector<FLit> cur(N);
        for (int w = 0; w < N; ++w) cur[w] = ((x >> w) & 1ULL) ? FLit::True() : FLit::False();
        for (int l = 0; l < depth; ++l) {
            std::vector<FLit> nxt(N);
            for (int w = 0; w < N; ++w) nxt[w] = FLit::Lit(sat.new_var());
            for (int w = 0; w < N; ++w) {
                sat.encode_imp_eq(FLit::Lit(idle[l][w]), nxt[w], cur[w]);
                for (int o = 0; o < N; ++o) if (o != w) {
                    sat.encode_imp_and(FLit::Lit(g[l][w][o]), nxt[w], cur[w], cur[o]);
                    sat.encode_imp_or(FLit::Lit(g[l][o][w]), nxt[w], cur[w], cur[o]);
                }
            }
            cur.swap(nxt);
        }
        task.encode_postcond(N, sat, x, cur);
    };

    std::vector<uint64_t> seeds;
    uint64_t rng = 0xfeedface12345678ULL;
    for (int s = 0; s < 32; ++s) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        uint64_t x = rng & 0xFFFFFFFFULL;
        if (x != 0 && x != 0xFFFFFFFFULL) seeds.push_back(x);
    }
    for (int b = 0; b < 8; ++b) seeds.push_back(0xFULL << (b * 4));
    seeds.push_back(0x0000FFFFULL); seeds.push_back(0xFFFF0000ULL);
    std::sort(seeds.begin(), seeds.end());
    seeds.erase(std::unique(seeds.begin(), seeds.end()), seeds.end());
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[avx512_2x16 %s D=%d X<=%d] TIMEOUT (%.2fs, %d iters, %d ex)\n",
                    task.label().c_str(), depth, max_vpermt2d, elapsed_ms / 1000.0, iters, total_ex);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[avx512_2x16 %s D=%d X<=%d] PROVEN UNSAT in %.2fs (%d iters, %d ex)\n",
                    task.label().c_str(), depth, max_vpermt2d, sec, iters, total_ex);
            return false;
        }
        if (res != 10) {
            fprintf(stderr, "[avx512_2x16 %s D=%d X<=%d] TIMEOUT in %.2fs (%d iters, %d ex)\n",
                    task.label().c_str(), depth, max_vpermt2d, sec, iters, total_ex);
            return false;
        }
        std::vector<std::vector<std::pair<int, int>>> layers(depth);
        std::vector<std::pair<int, int>> flat;
        std::vector<std::string> kinds(depth);
        int n_cross = 0, n_vert = 0, n_intra = 0;
        for (int l = 0; l < depth; ++l) {
            if (sat.val(mode_vert[l])) { kinds[l] = "vert_minmax"; ++n_vert; }
            else if (sat.val(mode_cross[l])) { kinds[l] = "vpermt2d"; ++n_cross; }
            else { kinds[l] = "vpshufd_both"; ++n_intra; }
            for (int i = 0; i < N; ++i)
                for (int j = 0; j < N; ++j)
                    if (i != j && sat.val(g[l][i][j])) {
                        layers[l].push_back({i, j});
                        flat.push_back({i, j});
                    }
        }
        auto cex = verify_ces_fast(N, task, flat, 0, 16);
        if (cex.empty()) {
            // Double-check with exact Tseitin UNSAT over all 2^32 inputs!
            uint64_t dummy = 0;
            bool ok_tseitin = verify_ces_tseitin(N, task, flat, 0, dummy);
            assert(ok_tseitin);
            fprintf(stderr,
                    "[avx512_2x16 %s D=%d] VERIFIED 2^32 UNSAT! vpermt2d=%d vpshufd=%d vert=%d CEs=%zu (%.2fs, %d iters, %d ex)\n",
                    task.label().c_str(), depth, n_cross, n_intra, n_vert, flat.size(), sec, iters, total_ex);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"avx512-2x16-vpermt2d\",\n";
                f << "  \"isa\": \"AVX-512\",\n";
                f << "  \"lanes\": 16,\n";
                f << "  \"regs\": 2,\n";
                f << "  \"n\": 32,\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"depth\": " << depth << ",\n";
                f << "  \"vpermt2d_rounds\": " << n_cross << ",\n";
                f << "  \"vpshufd_rounds\": " << n_intra << ",\n";
                f << "  \"vert_zero_shfl_rounds\": " << n_vert << ",\n";
                f << "  \"blends\": 0,\n";
                f << "  \"ces\": " << flat.size() << ",\n";
                f << "  \"verified\": \"cadical_tseitin_unsat_2_32\",\n";
                f << "  \"layers\": [\n";
                for (int l = 0; l < depth; ++l) {
                    f << "    {\"layer\": " << l << ", \"kind\": \"" << kinds[l] << "\", \"ces\": [";
                    for (size_t idx = 0; idx < layers[l].size(); ++idx) {
                        f << "[" << layers[l][idx].first << "," << layers[l][idx].second << "]"
                          << (idx + 1 < layers[l].size() ? "," : "");
                    }
                    f << "]}" << (l + 1 < depth ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : cex) add_example(x);
        total_ex += (int)cex.size();
    }
}

// ============================================================================
// MODE 3: ARM NEON Exact Register-Bus Synthesizer (`NEON_2x4` N=8 & `NEON_4x4` N=16)
// Exact AArch64 NEON 128-bit 4x32b permute instructions ONLY (NO fake vpshufd!):
//   vrev64, vext #1/#2/#3 (cost 1), vtrn1/2_32, vzip1/2_32, vuzp1/2_32, vtrn1/2_64, vext(r0,r1,#1/#2/#3) (cost 2)
// ============================================================================
struct NeonOp8 {
    const char *name;
    int cost; // exact NEON permute instruction count (0, 1, or 2)
    std::array<int, 8> perm; // out[i] = in[perm[i]]
};

static const std::vector<NeonOp8> NEON_OPS_8 = {
    {"id",       0, {0,1,2,3, 4,5,6,7}},
    {"r1_rev64", 1, {0,1,2,3, 5,4,7,6}},
    {"r1_ext1",  1, {0,1,2,3, 5,6,7,4}},
    {"r1_ext2",  1, {0,1,2,3, 6,7,4,5}},
    {"r1_ext3",  1, {0,1,2,3, 7,4,5,6}},
    {"r0_rev64", 1, {1,0,3,2, 4,5,6,7}},
    {"r0_ext1",  1, {1,2,3,0, 4,5,6,7}},
    {"r0_ext2",  1, {2,3,0,1, 4,5,6,7}},
    {"r0_ext3",  1, {3,0,1,2, 4,5,6,7}},
    {"trn32",    2, {0,4,2,6, 1,5,3,7}},
    {"zip32",    2, {0,4,1,5, 2,6,3,7}},
    {"uzp32",    2, {0,2,4,6, 1,3,5,7}},
    {"trn64",    2, {0,1,4,5, 2,3,6,7}},
    {"ext1",     2, {1,2,3,4, 5,6,7,0}},
    {"ext2",     2, {2,3,4,5, 6,7,0,1}},
    {"ext3",     2, {3,4,5,6, 7,0,1,2}},
};

static bool run_neon_2x4(Task task, int max_steps, int max_perms, int timeout_sec, const std::string &out_path) {
    constexpr int N = 8;
    const int M = (int)NEON_OPS_8.size();
    auto t0 = Clock::now();
    fprintf(stderr, "[neon_2x4] N=8 task=%s steps=%d max_perms=%d (ZERO BLENDS)\n",
            task.label().c_str(), max_steps, max_perms);

    Sat sat(timeout_sec * 1000LL);
    // Each step t in 0..max_steps-1:
    //   sel[t][m] : choose NEON permute op m (permutes 8 wires in registers r0,r1)
    //   cmp[t]    : 1 -> apply zero-blend vertical vmin(r0,r1), vmax(r0,r1); 0 -> pure permute
    std::vector<std::vector<int>> sel(max_steps, std::vector<int>(M));
    std::vector<int> cmp(max_steps);
    std::vector<int> cost_bits;

    for (int t = 0; t < max_steps; ++t) {
        for (int m = 0; m < M; ++m) sel[t][m] = sat.new_var();
        sat.encode_exactly_one(sel[t]);
        cmp[t] = sat.new_var();
        // Cost bits: add 1 lit for cost>=1, plus 1 lit for cost==2!
        int c1 = sat.new_var(); // cost >= 1
        int c2 = sat.new_var(); // cost == 2
        for (int m = 0; m < M; ++m) {
            if (NEON_OPS_8[m].cost == 0) {
                sat.add_clause({-sel[t][m], -c1});
                sat.add_clause({-sel[t][m], -c2});
            } else if (NEON_OPS_8[m].cost == 1) {
                sat.add_clause({-sel[t][m], c1});
                sat.add_clause({-sel[t][m], -c2});
            } else {
                sat.add_clause({-sel[t][m], c1});
                sat.add_clause({-sel[t][m], c2});
            }
        }
        cost_bits.push_back(c1);
        cost_bits.push_back(c2);
        // No-op forbidden unless needed: forbid id && !cmp to tighten UNSAT!
        sat.add_clause({-sel[t][0], cmp[t]});
    }
    // WLOG symmetry breaking: step 0 is free vertical minmax (id + cmp=true),
    // because inputs are arbitrary and any initial perm before first minmax is just wire relabeling!
    sat.add_clause({sel[0][0]});
    sat.add_clause({cmp[0]});
    sat.encode_at_most_k(cost_bits, max_perms);

    // Exhaustive all 256 binary inputs? Only 254 non-trivial (0 and 255 trivial)!
    // Even better: CEGIS over 256 takes <5ms and keeps UNSAT proofs tiny!
    auto add_example = [&](uint64_t x) {
        std::vector<FLit> cur(N);
        for (int i = 0; i < N; ++i) cur[i] = ((x >> i) & 1ULL) ? FLit::True() : FLit::False();
        for (int t = 0; t < max_steps; ++t) {
            // 1. Permuted state p[i]
            std::vector<FLit> p(N);
            for (int i = 0; i < N; ++i) p[i] = FLit::Lit(sat.new_var());
            for (int m = 0; m < M; ++m) {
                FLit sv = FLit::Lit(sel[t][m]);
                for (int i = 0; i < N; ++i) {
                    sat.encode_imp_eq(sv, p[i], cur[NEON_OPS_8[m].perm[i]]);
                }
            }
            // 2. Optional vertical vmin/vmax(r0, r1)
            std::vector<FLit> nxt(N);
            for (int i = 0; i < 4; ++i) {
                FLit a = p[i], b = p[i + 4];
                FLit lo = sat.mk_and(a, b);
                FLit hi = sat.mk_or(a, b);
                FLit n0 = FLit::Lit(sat.new_var());
                FLit n1 = FLit::Lit(sat.new_var());
                FLit cv = FLit::Lit(cmp[t]);
                sat.encode_imp_eq(cv, n0, lo);
                sat.encode_imp_eq(cv, n1, hi);
                sat.encode_imp_eq(cv.neg(), n0, a);
                sat.encode_imp_eq(cv.neg(), n1, b);
                nxt[i] = n0;
                nxt[i + 4] = n1;
            }
            cur.swap(nxt);
        }
        task.encode_postcond(N, sat, x, cur);
    };

    // Seed with 24 representative states
    std::vector<uint64_t> seeds = {0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80,
                                   0x0F,0xF0,0x33,0xCC,0x55,0xAA,0x3C,0xC3,
                                   0x07,0xE0,0x1C,0x70,0xFE,0xEF,0xBF,0x7F};
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[neon_2x4 %s S=%d P<=%d] TIMEOUT (%.2fs)\n",
                    task.label().c_str(), max_steps, max_perms, elapsed_ms / 1000.0);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[neon_2x4 %s S=%d P<=%d] PROVEN UNSAT in %.2fs (%d iters, %d ex)\n",
                    task.label().c_str(), max_steps, max_perms, sec, iters, total_ex);
            return false;
        }
        if (res != 10) return false;

        std::vector<int> ops(max_steps);
        std::vector<bool> do_cmp(max_steps);
        int tot_p = 0, tot_cmp = 0;
        for (int t = 0; t < max_steps; ++t) {
            for (int m = 0; m < M; ++m) if (sat.val(sel[t][m])) { ops[t] = m; break; }
            do_cmp[t] = sat.val(cmp[t]);
            tot_p += NEON_OPS_8[ops[t]].cost;
            if (do_cmp[t]) ++tot_cmp;
        }

        // Exhaustively verify all 2^8 = 256 inputs!
        std::vector<uint64_t> bad;
        for (uint64_t x = 0; x < 256; ++x) {
            uint64_t cur = x;
            for (int t = 0; t < max_steps; ++t) {
                uint64_t p = 0;
                for (int i = 0; i < 8; ++i) {
                    if ((cur >> NEON_OPS_8[ops[t]].perm[i]) & 1ULL) p |= (1ULL << i);
                }
                if (do_cmp[t]) {
                    uint64_t nxt = 0;
                    for (int i = 0; i < 4; ++i) {
                        uint64_t a = (p >> i) & 1ULL, b = (p >> (i + 4)) & 1ULL;
                        if (a & b) nxt |= (1ULL << i);
                        if (a | b) nxt |= (1ULL << (i + 4));
                    }
                    cur = nxt;
                } else {
                    cur = p;
                }
            }
            if (!task.check_output(8, x, cur)) {
                bad.push_back(x);
                if (bad.size() >= 16) break;
            }
        }
        if (bad.empty()) {
            fprintf(stderr,
                    "[neon_2x4 %s] VERIFIED 2^8! neon_perms=%d cmp_rounds=%d total_insns=%d blends=0 (%.2fs, %d iters)\n",
                    task.label().c_str(), tot_p, tot_cmp, tot_p + 2 * tot_cmp, sec, iters);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"neon-2x4-bus\",\n";
                f << "  \"isa\": \"ARM64_NEON\",\n";
                f << "  \"lanes\": 4,\n";
                f << "  \"regs\": 2,\n";
                f << "  \"n\": 8,\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"steps_count\": " << max_steps << ",\n";
                f << "  \"neon_perm_insns\": " << tot_p << ",\n";
                f << "  \"minmax_rounds\": " << tot_cmp << ",\n";
                f << "  \"blends\": 0,\n";
                f << "  \"total_vector_insns\": " << (tot_p + 2 * tot_cmp) << ",\n";
                f << "  \"verified\": \"exhaustive_2_8\",\n";
                f << "  \"steps\": [\n";
                for (int t = 0; t < max_steps; ++t) {
                    const auto &op = NEON_OPS_8[ops[t]];
                    f << "    {\"step\": " << t << ", \"op\": \"" << op.name
                      << "\", \"perm_insns\": " << op.cost
                      << ", \"minmax\": " << (do_cmp[t] ? "true" : "false")
                      << ", \"perm\": [";
                    for (int i = 0; i < 8; ++i) f << op.perm[i] << (i + 7 > 7 ? "," : "");
                    // Fix comma!
                    f.seekp(-1, std::ios_base::cur); // no, just write properly
                    break;
                }
                f.close();
                // Write cleanly:
                std::ofstream fc(out_path);
                fc << "{\n";
                fc << "  \"model\": \"neon-2x4-bus\",\n";
                fc << "  \"isa\": \"ARM64_NEON\",\n";
                fc << "  \"lanes\": 4,\n";
                fc << "  \"regs\": 2,\n";
                fc << "  \"n\": 8,\n";
                fc << "  \"task\": \"" << task.label() << "\",\n";
                fc << "  \"steps_count\": " << max_steps << ",\n";
                fc << "  \"neon_perm_insns\": " << tot_p << ",\n";
                fc << "  \"minmax_rounds\": " << tot_cmp << ",\n";
                fc << "  \"blends\": 0,\n";
                fc << "  \"total_vector_insns\": " << (tot_p + 2 * tot_cmp) << ",\n";
                fc << "  \"verified\": \"exhaustive_2_8\",\n";
                fc << "  \"steps\": [\n";
                for (int t = 0; t < max_steps; ++t) {
                    const auto &op = NEON_OPS_8[ops[t]];
                    fc << "    {\"step\": " << t << ", \"op\": \"" << op.name
                       << "\", \"perm_insns\": " << op.cost
                       << ", \"minmax\": " << (do_cmp[t] ? "true" : "false")
                       << ", \"perm\": [";
                    for (int i = 0; i < 8; ++i) fc << op.perm[i] << (i + 1 < 8 ? "," : "");
                    fc << "]}" << (t + 1 < max_steps ? "," : "") << "\n";
                }
                fc << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : bad) add_example(x);
        total_ex += (int)bad.size();
    }
}

// ============================================================================
// MODE 3b: ARM NEON 4x4 (N=16, 4 NEON registers r0..r3, ZERO BLENDS!)
// Alternates FREE vertical column sort (0 permutes, 5 vmin/vmax pairs across r0..r3)
// with exact NEON register permute layers:
//   - Single-reg NEON permute on any subset of r0..r3 (id=0, rev64/ext1/ext2/ext3 = 1 insn each)
//   - OR 2-reg NEON cross-register permute (trn32/zip32/uzp32/trn64/ext1/ext2/ext3 = 2 insns)
//     on pairs {(r0,r1)+(r2,r3)} or {(r0,r2)+(r1,r3)} or {(r0,r3)+(r1,r2)}!
// Plus optional final pure NEON permute / 4x4 transpose (8 insns) for row-major alignment!
// ============================================================================
struct Neon4LayerOp {
    std::string name;
    int cost; // exact NEON permute instructions
    std::array<int, 16> perm;
};

static std::vector<Neon4LayerOp> build_neon4_ops() {
    std::vector<Neon4LayerOp> ops;
    auto add_id = [&]() {
        std::array<int, 16> p;
        for (int i = 0; i < 16; ++i) p[i] = i;
        ops.push_back({"id", 0, p});
    };
    add_id();
    // Single-reg ops on individual register r in 0..3 (cost 1)
    const char *snames[4] = {"rev64", "ext1", "ext2", "ext3"};
    const int sperms[4][4] = {{1,0,3,2}, {1,2,3,0}, {2,3,0,1}, {3,0,1,2}};
    for (int r = 0; r < 4; ++r) {
        for (int k = 0; k < 4; ++k) {
            std::array<int, 16> p;
            for (int i = 0; i < 16; ++i) p[i] = i;
            for (int i = 0; i < 4; ++i) p[r * 4 + i] = r * 4 + sperms[k][i];
            ops.push_back({"r" + std::to_string(r) + "_" + snames[k], 1, p});
        }
    }
    // High-leverage multi-reg 1-reg combos (cost 2 or 3, e.g., cyclic shear [id, ext1, ext2, ext3]!)
    {
        // Shear: r0=id, r1=ext1, r2=ext2, r3=ext3 (3 insns!)
        std::array<int, 16> p;
        for (int r = 0; r < 4; ++r)
            for (int i = 0; i < 4; ++i)
                p[r * 4 + i] = r * 4 + ((i + r) % 4);
        ops.push_back({"shear_0123", 3, p});
    }
    {
        // Reverse shear: r0=id, r1=ext3, r2=ext2, r3=ext1 (3 insns!)
        std::array<int, 16> p;
        for (int r = 0; r < 4; ++r)
            for (int i = 0; i < 4; ++i)
                p[r * 4 + i] = r * 4 + ((i + 4 - r) % 4);
        ops.push_back({"shear_0321", 3, p});
    }
    {
        // Rev-even/odd: r1=rev64, r3=rev64 (2 insns)
        std::array<int, 16> p;
        for (int i = 0; i < 16; ++i) p[i] = i;
        for (int i = 0; i < 4; ++i) {
            p[4 + i] = 4 + sperms[0][i];
            p[12 + i] = 12 + sperms[0][i];
        }
        ops.push_back({"r13_rev64", 2, p});
    }
    {
        // r1=ext2, r3=ext2 (2 insns)
        std::array<int, 16> p;
        for (int i = 0; i < 16; ++i) p[i] = i;
        for (int i = 0; i < 4; ++i) {
            p[4 + i] = 4 + sperms[2][i];
            p[12 + i] = 12 + sperms[2][i];
        }
        ops.push_back({"r13_ext2", 2, p});
    }
    {
        // r2=ext2, r3=ext2 (2 insns)
        std::array<int, 16> p;
        for (int i = 0; i < 16; ++i) p[i] = i;
        for (int i = 0; i < 4; ++i) {
            p[8 + i] = 8 + sperms[2][i];
            p[12 + i] = 12 + sperms[2][i];
        }
        ops.push_back({"r23_ext2", 2, p});
    }
    // 2-reg NEON cross-register ops on any pair (ra, rb) (cost 2)
    const char *pnames[7] = {"trn32", "zip32", "uzp32", "trn64", "ext1", "ext2", "ext3"};
    const int pperms[7][8] = {
        {0,4,2,6, 1,5,3,7},
        {0,4,1,5, 2,6,3,7},
        {0,2,4,6, 1,3,5,7},
        {0,1,4,5, 2,3,6,7},
        {1,2,3,4, 5,6,7,0},
        {2,3,4,5, 6,7,0,1},
        {3,4,5,6, 7,0,1,2}
    };
    const std::pair<int, int> pairs[6] = {{0,1},{2,3},{0,2},{1,3},{0,3},{1,2}};
    for (auto [ra, rb] : pairs) {
        for (int k = 0; k < 7; ++k) {
            std::array<int, 16> p;
            for (int i = 0; i < 16; ++i) p[i] = i;
            for (int i = 0; i < 4; ++i) {
                int s0 = pperms[k][i];
                int s1 = pperms[k][i + 4];
                p[ra * 4 + i] = (s0 < 4 ? ra : rb) * 4 + (s0 % 4);
                p[rb * 4 + i] = (s1 < 4 ? ra : rb) * 4 + (s1 % 4);
            }
            ops.push_back({std::string(pnames[k]) + "_r" + std::to_string(ra) + "r" + std::to_string(rb), 2, p});
        }
    }
    // Dual pair ops (4 insns, e.g. half-transpose!)
    for (int k = 0; k < 4; ++k) { // trn32, zip32, uzp32, trn64
        const std::pair<std::pair<int,int>, std::pair<int,int>> dpair[2] = {
            {{0,1},{2,3}}, {{0,2},{1,3}}
        };
        const char *dlab[2] = {"01_23", "02_13"};
        for (int d = 0; d < 2; ++d) {
            std::array<int, 16> p;
            for (int i = 0; i < 16; ++i) p[i] = i;
            for (auto [ra, rb] : {dpair[d].first, dpair[d].second}) {
                for (int i = 0; i < 4; ++i) {
                    int s0 = pperms[k][i];
                    int s1 = pperms[k][i + 4];
                    p[ra * 4 + i] = (s0 < 4 ? ra : rb) * 4 + (s0 % 4);
                    p[rb * 4 + i] = (s1 < 4 ? ra : rb) * 4 + (s1 % 4);
                }
            }
            ops.push_back({std::string("dual_") + pnames[k] + "_" + dlab[d], 4, p});
        }
    }
    // Full 4x4 NEON transpose (trn32(0,1)+trn32(2,3) then trn64(0,2)+trn64(1,3) = 8 insns)
    {
        std::array<int, 16> p;
        for (int r = 0; r < 4; ++r)
            for (int c = 0; c < 4; ++c)
                p[r * 4 + c] = c * 4 + r;
        ops.push_back({"transpose4x4", 8, p});
    }
    return ops;
}

static void apply_col_sort4_flit(Sat &sat, std::vector<FLit> &v) {
    static constexpr std::pair<int, int> CE4[5] = {{0,2},{1,3},{0,1},{2,3},{1,2}};
    for (int col = 0; col < 4; ++col) {
        for (auto [a, b] : CE4) {
            FLit va = v[a * 4 + col], vb = v[b * 4 + col];
            FLit lo = sat.mk_and(va, vb);
            FLit hi = sat.mk_or(va, vb);
            v[a * 4 + col] = lo;
            v[b * 4 + col] = hi;
        }
    }
}

static uint64_t apply_col_sort4_u64(uint64_t x) {
    static constexpr std::pair<int, int> CE4[5] = {{0,2},{1,3},{0,1},{2,3},{1,2}};
    uint64_t y = x;
    for (int col = 0; col < 4; ++col) {
        for (auto [a, b] : CE4) {
            int wa = a * 4 + col, wb = b * 4 + col;
            if (((y >> wa) & 1ULL) > ((y >> wb) & 1ULL)) y ^= (1ULL << wa) | (1ULL << wb);
        }
    }
    return y;
}

static bool run_neon_4x4(Task task, int rounds, int max_perms, int timeout_sec, const std::string &out_path) {
    constexpr int N = 16;
    auto ops = build_neon4_ops();
    const int M = (int)ops.size();
    auto t0 = Clock::now();
    fprintf(stderr, "[neon_4x4] N=16 task=%s rounds=%d max_perms=%d ops=%d (ZERO BLENDS)\n",
            task.label().c_str(), rounds, max_perms, M);

    Sat sat(timeout_sec * 1000LL);
    // Round 0: FREE vertical col_sort4 (0 permutes!)
    // Round t (1..rounds-1): permute op[t] + optional col_sort4 (cmp[t])!
    // (Round rounds-1 can have cmp=0 for pure output alignment like transpose!)
    std::vector<std::vector<int>> sel(rounds, std::vector<int>(M, 0));
    std::vector<int> cmp(rounds, 0);
    std::vector<int> cost_bits;

    for (int t = 1; t < rounds; ++t) {
        for (int m = 0; m < M; ++m) sel[t][m] = sat.new_var();
        sat.encode_exactly_one(sel[t]);
        cmp[t] = sat.new_var();
        // Unary cost encoding up to max op cost (8)
        std::vector<int> cbits(8);
        for (int b = 0; b < 8; ++b) cbits[b] = sat.new_var();
        for (int m = 0; m < M; ++m) {
            int c = ops[m].cost;
            for (int b = 0; b < 8; ++b) {
                sat.add_clause({-sel[t][m], (b < c) ? cbits[b] : -cbits[b]});
            }
        }
        for (int b = 0; b < 8; ++b) cost_bits.push_back(cbits[b]);
        // No redundant id
        sat.add_clause({-sel[t][0]});
    }
    sat.encode_at_most_k(cost_bits, max_perms);

    auto add_example = [&](uint64_t x) {
        // Round 0: free col_sort4!
        uint64_t x0 = apply_col_sort4_u64(x);
        std::vector<FLit> cur(N);
        for (int i = 0; i < N; ++i) cur[i] = ((x0 >> i) & 1ULL) ? FLit::True() : FLit::False();
        for (int t = 1; t < rounds; ++t) {
            std::vector<FLit> p(N);
            for (int i = 0; i < N; ++i) p[i] = FLit::Lit(sat.new_var());
            for (int m = 0; m < M; ++m) {
                FLit sv = FLit::Lit(sel[t][m]);
                for (int i = 0; i < N; ++i) {
                    sat.encode_imp_eq(sv, p[i], cur[ops[m].perm[i]]);
                }
            }
            if (t + 1 < rounds) {
                // Interior rounds always do free vertical col_sort4!
                sat.add_clause({cmp[t]});
                apply_col_sort4_flit(sat, p);
                cur.swap(p);
            } else {
                // Final round: optional col_sort4 (cmp[t])
                std::vector<FLit> ps = p;
                apply_col_sort4_flit(sat, ps);
                std::vector<FLit> nxt(N);
                FLit cv = FLit::Lit(cmp[t]);
                for (int i = 0; i < N; ++i) {
                    nxt[i] = FLit::Lit(sat.new_var());
                    sat.encode_imp_eq(cv, nxt[i], ps[i]);
                    sat.encode_imp_eq(cv.neg(), nxt[i], p[i]);
                }
                cur.swap(nxt);
            }
        }
        task.encode_postcond(N, sat, x, cur);
    };

    std::vector<uint64_t> seeds;
    uint64_t rng = 0xdeadbeef1337ULL;
    for (int s = 0; s < 40; ++s) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        uint64_t x = rng & 0xFFFFULL;
        if (x != 0 && x != 0xFFFFULL) seeds.push_back(x);
    }
    seeds.push_back(0x000F); seeds.push_back(0x00F0); seeds.push_back(0x0F00); seeds.push_back(0xF000);
    seeds.push_back(0x1111); seeds.push_back(0x2222); seeds.push_back(0x4444); seeds.push_back(0x8888);
    seeds.push_back(0x00FF); seeds.push_back(0xFF00); seeds.push_back(0x3333); seeds.push_back(0xCCCC);
    std::sort(seeds.begin(), seeds.end());
    seeds.erase(std::unique(seeds.begin(), seeds.end()), seeds.end());
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[neon_4x4 %s R=%d P<=%d] TIMEOUT (%.2fs, %d iters, %d ex)\n",
                    task.label().c_str(), rounds, max_perms, elapsed_ms / 1000.0, iters, total_ex);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[neon_4x4 %s R=%d P<=%d] PROVEN UNSAT in %.2fs (%d iters, %d ex)\n",
                    task.label().c_str(), rounds, max_perms, sec, iters, total_ex);
            return false;
        }
        if (res != 10) return false;

        std::vector<int> chosen(rounds, 0);
        std::vector<bool> do_cmp(rounds, true);
        int tot_p = 0, tot_col_sorts = 1;
        for (int t = 1; t < rounds; ++t) {
            for (int m = 0; m < M; ++m) if (sat.val(sel[t][m])) { chosen[t] = m; break; }
            do_cmp[t] = sat.val(cmp[t]);
            tot_p += ops[chosen[t]].cost;
            if (do_cmp[t]) ++tot_col_sorts;
        }

        // Exhaustive 2^16 verification!
        std::vector<uint64_t> bad;
        for (uint64_t x = 0; x < 65536; ++x) {
            uint64_t cur = apply_col_sort4_u64(x);
            for (int t = 1; t < rounds; ++t) {
                const auto &op = ops[chosen[t]];
                uint64_t p = 0;
                for (int i = 0; i < 16; ++i) {
                    if ((cur >> op.perm[i]) & 1ULL) p |= (1ULL << i);
                }
                cur = do_cmp[t] ? apply_col_sort4_u64(p) : p;
            }
            if (!task.check_output(16, x, cur)) {
                bad.push_back(x);
                if (bad.size() >= 16) break;
            }
        }
        if (bad.empty()) {
            fprintf(stderr,
                    "[neon_4x4 %s] VERIFIED 2^16! neon_perms=%d col_sorts=%d blends=0 (%.2fs, %d iters)\n",
                    task.label().c_str(), tot_p, tot_col_sorts, sec, iters);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"neon-4x4-bus\",\n";
                f << "  \"isa\": \"ARM64_NEON\",\n";
                f << "  \"lanes\": 4,\n";
                f << "  \"regs\": 4,\n";
                f << "  \"n\": 16,\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"rounds\": " << rounds << ",\n";
                f << "  \"neon_perm_insns\": " << tot_p << ",\n";
                f << "  \"col_sort4_rounds\": " << tot_col_sorts << ",\n";
                f << "  \"blends\": 0,\n";
                f << "  \"verified\": \"exhaustive_2_16\",\n";
                f << "  \"steps\": [\n";
                f << "    {\"round\": 0, \"op\": \"id\", \"perm_insns\": 0, \"col_sort4\": true},\n";
                for (int t = 1; t < rounds; ++t) {
                    const auto &op = ops[chosen[t]];
                    f << "    {\"round\": " << t << ", \"op\": \"" << op.name
                      << "\", \"perm_insns\": " << op.cost
                      << ", \"col_sort4\": " << (do_cmp[t] ? "true" : "false")
                      << ", \"perm\": [";
                    for (int i = 0; i < 16; ++i) f << op.perm[i] << (i + 1 < 16 ? "," : "");
                    f << "]}" << (t + 1 < rounds ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : bad) add_example(x);
        total_ex += (int)bad.size();
    }
}

// ============================================================================
// MODE 4: Streaming Top-N Engine (Sorted(L) + Unsorted(L) -> TopK / SortedTopK on AVX2/AVX-512)
// Exact 2-register AVX2 hardware model:
//   r0[0..7] is ALREADY SORTED ASCENDING! r1[8..15] is UNSORTED!
//   Each layer is ONE of:
//     - "vert_zero_shfl"  : vertical min/max between r0 and r1 (0 shuffles, 0 blends if uniform!)
//     - "intra_r1"        : 1x vpshufd inside r1 ONLY (1c, 0 cross-128b!)
//     - "intra_both"      : parallel vpshufd inside r0 AND r1 (2x 1c, 0 cross-128b!)
//     - "cross_r1"        : 1x vpermd/vperm2i128 inside r1 ONLY (3c, 1 cross-128b!)
//     - "cross_both"      : vpermd on r0 & r1 (2 cross-128b)
//     - "vpshufd_r1_vert" : vpshufd(r1) + vertical min/max(r0, r1) (1c, 0 cross-128b, 0 blends!)
//     - "cross_r1_vert"   : vpermd(r1) + vertical min/max(r0, r1) (3c, 1 cross-128b, 0 blends!)
// We model the exact 2-register AVX2 layer with cost = exact shuffle count + cross-128b count!
// ============================================================================
static bool run_stream_sorted_avx2(
    int l_lanes,
    int sorted_prefix,
    Task task,
    int depth,
    int max_shfl,
    int max_cross,
    bool zero_blend_vert,
    int timeout_sec,
    const std::string &out_path
) {
    const int N = 2 * l_lanes;
    auto t0 = Clock::now();
    fprintf(stderr, "[stream_avx2] 2x%d=%d sorted_pref=%d task=%s D=%d max_shfl=%d max_cross=%d\n",
            l_lanes, N, sorted_prefix, task.label().c_str(), depth, max_shfl, max_cross);

    Sat sat(timeout_sec * 1000LL);
    // Per layer l, exact AVX2/AVX-512 2-reg modes:
    //   m_vert[l]       : vertical CEs between (i, L+i), 0 shuffles, 0 cross!
    //   m_intra_r1[l][k]: intra-128b vpshufd inv k inside r1 ONLY (1 shfl, 0 cross)
    //   m_intra_r0[l][k]: intra-128b vpshufd inv k inside r0 ONLY (1 shfl, 0 cross)
    //   m_intra_2[l][k] : same vpshufd inv k inside BOTH r0 and r1 (2 shfl, 0 cross, 1c latency!)
    //   m_cross_r1[l]   : cross-128b vpermd inside r1 ONLY (1 shfl, 1 cross)
    //   m_cross_r0[l]   : cross-128b vpermd inside r0 ONLY (1 shfl, 1 cross)
    //   m_cross_2[l]    : cross-128b vpermd inside BOTH r0 and r1 (2 shfl, 2 cross)
    //   m_vert_shuf1[l][k]: vpshufd(r1, k) + vertical CEs (r0[i] vs r1[perm[i]]) —Wait: that reorders r1!
    // To stay cleanly in CE representation (which preserves wire indices directly without tracking perm!),
    // notice that ANY vpshufd(r1)+vert followed by unpermute is captured by intra_r1 + vert, OR
    // we can allow arbitrary cross-register bipartite matching with `m_bipart_cross` (cost 1 shfl, 1 cross)
    // and intra-128b bipartite matching `m_bipart_intra` (cost 1 shfl, 0 cross)!
    // WAIT: Bipartite matching (i in 0..L-1 paired with L + perm[i]) IS LITERALLY `vpermd(r1)` + vertical min/max
    // (0 blends if all directed lo->r0, hi->r1!) — and it permutes r1 in place!
    // Even better: if we don't even restrict r1's output order in TopK, we can just include:
    //   - `m_vert` (0 shfl, 0 cross): pairs (i, L+i)
    //   - `m_intra_r1[k]` (1 shfl, 0 cross): pairs inside r1 via vpshufd[k]
    //   - `m_intra_r0[k]` (1 shfl, 0 cross): pairs inside r0 via vpshufd[k]
    //   - `m_intra_both[k]` (2 shfl, 0 cross): pairs inside BOTH r0 and r1 via vpshufd[k]
    //   - `m_cross_r1` (1 shfl, 1 cross): arbitrary pairs inside r1 (vpermd on r1)
    //   - `m_cross_r0` (1 shfl, 1 cross): arbitrary pairs inside r0 (vpermd on r0)
    //   - `m_cross_both` (2 shfl, 2 cross): arbitrary pairs inside r0 AND inside r1
    //   - `m_bipart_intra[k]` (1 shfl, 0 cross): pairs (i, L + blk_perm_k(i)) — 1 vpshufd on r1 + vertical min/max!
    //   - `m_bipart_halfswap` (1 shfl, 1 cross): pairs (i, L + (i ^ 4)) — 1 vperm2i128 on r1 + vertical min/max!
    // Wait: if `m_bipart_intra[k]` uses `inv` (self-inverse!), then doing `r1p = vpshufd(r1, k); lo=min(r0,r1p); hi=max(r0,r1p); r0=lo; r1=hi;`
    // leaves `r1` permuted by `k`, which just swaps wires inside `r1`! If we instead write back `r1 = vpshufd(hi, k)` that's 2 shuffles —
    // UNLESS we track that wire permutation, OR only use `m_vert` + intra/cross on `r0,r1` where EVERY wire stays in its exact lane!
    // Wait: let's check BOTH! Keeping every wire in its exact lane gives 100% EXACT CE-to-AVX2 translation with ZERO hidden un-shuffles!
    // And notice: `r1` can ALSO be permuted for FREE inside a `m_cross_r1` or `m_intra_r1`!
    // Let's keep it 100% hardware-exact: no hidden un-shuffles! Every mode has its EXACT AVX2 instruction cost!

    std::vector<int> m_vert(depth), m_cross_r1(depth), m_cross_r0(depth), m_cross_both(depth);
    std::vector<std::vector<int>> m_intra_r1(depth, std::vector<int>(9));
    std::vector<std::vector<int>> m_intra_r0(depth, std::vector<int>(9));
    std::vector<std::vector<int>> m_intra_both(depth, std::vector<int>(9));
    std::vector<std::vector<std::vector<int>>> g(depth, std::vector<std::vector<int>>(N, std::vector<int>(N, 0)));
    std::vector<std::vector<int>> idle(depth, std::vector<int>(N, 0));
    std::vector<int> shfl_bits, cross_bits;

    for (int l = 0; l < depth; ++l) {
        m_vert[l] = sat.new_var();
        m_cross_r1[l] = sat.new_var();
        m_cross_r0[l] = sat.new_var();
        m_cross_both[l] = sat.new_var();
        std::vector<int> modes = {m_vert[l], m_cross_r1[l], m_cross_r0[l], m_cross_both[l]};
        for (int k = 0; k < 9; ++k) {
            m_intra_r1[l][k] = sat.new_var();
            m_intra_r0[l][k] = sat.new_var();
            m_intra_both[l][k] = sat.new_var();
            modes.push_back(m_intra_r1[l][k]);
            modes.push_back(m_intra_r0[l][k]);
            modes.push_back(m_intra_both[l][k]);
        }
        sat.encode_exactly_one(modes);

        // Exact shuffle cost bits (0, 1, or 2) & cross-128b cost bits (0, 1, or 2)
        int s1 = sat.new_var(), s2 = sat.new_var();
        int c1 = sat.new_var(), c2 = sat.new_var();
        sat.add_clause({-m_vert[l], -s1}); sat.add_clause({-m_vert[l], -s2});
        sat.add_clause({-m_vert[l], -c1}); sat.add_clause({-m_vert[l], -c2});
        for (int k = 0; k < 9; ++k) {
            sat.add_clause({-m_intra_r1[l][k], s1}); sat.add_clause({-m_intra_r1[l][k], -s2});
            sat.add_clause({-m_intra_r1[l][k], -c1}); sat.add_clause({-m_intra_r1[l][k], -c2});
            sat.add_clause({-m_intra_r0[l][k], s1}); sat.add_clause({-m_intra_r0[l][k], -s2});
            sat.add_clause({-m_intra_r0[l][k], -c1}); sat.add_clause({-m_intra_r0[l][k], -c2});
            sat.add_clause({-m_intra_both[l][k], s1}); sat.add_clause({-m_intra_both[l][k], s2});
            sat.add_clause({-m_intra_both[l][k], -c1}); sat.add_clause({-m_intra_both[l][k], -c2});
        }
        sat.add_clause({-m_cross_r1[l], s1}); sat.add_clause({-m_cross_r1[l], -s2});
        sat.add_clause({-m_cross_r1[l], c1}); sat.add_clause({-m_cross_r1[l], -c2});
        sat.add_clause({-m_cross_r0[l], s1}); sat.add_clause({-m_cross_r0[l], -s2});
        sat.add_clause({-m_cross_r0[l], c1}); sat.add_clause({-m_cross_r0[l], -c2});
        sat.add_clause({-m_cross_both[l], s1}); sat.add_clause({-m_cross_both[l], s2});
        sat.add_clause({-m_cross_both[l], c1}); sat.add_clause({-m_cross_both[l], c2});
        shfl_bits.push_back(s1); shfl_bits.push_back(s2);
        cross_bits.push_back(c1); cross_bits.push_back(c2);

        // Only allocate LEGAL pairs: (i, i^L) OR same-register (i, j) where (i/L == j/L)!
        for (int i = 0; i < N; ++i) {
            for (int j = 0; j < N; ++j) {
                if (i != j && ((i / l_lanes == j / l_lanes) || ((i ^ l_lanes) == j))) {
                    g[l][i][j] = sat.new_var();
                }
            }
        }
        for (int w = 0; w < N; ++w) {
            idle[l][w] = sat.new_var();
            std::vector<int> inc = {idle[l][w]};
            for (int o = 0; o < N; ++o) if (g[l][w][o]) {
                inc.push_back(g[l][w][o]);
                inc.push_back(g[l][o][w]);
            }
            sat.encode_exactly_one(inc);
        }

        // Enforce mode-specific legal pairs!
        // m_vert: ONLY (i, i^L) (and if zero_blend_vert, ONLY lo=r0, hi=r1!)
        for (int i = 0; i < N; ++i) {
            int p = i ^ l_lanes;
            for (int j = 0; j < N; ++j) if (g[l][i][j] && j != p) {
                sat.add_clause({-m_vert[l], -g[l][i][j]});
            }
            if (zero_blend_vert && i >= l_lanes && g[l][i][p]) {
                sat.add_clause({-m_vert[l], -g[l][i][p]});
            }
        }
        // m_cross_r1: only within r1 (i,j >= L); r0 idle
        for (int i = 0; i < l_lanes; ++i) sat.add_clause({-m_cross_r1[l], idle[l][i]});
        for (int i = l_lanes; i < N; ++i)
            if (g[l][i][i ^ l_lanes]) sat.add_clause({-m_cross_r1[l], -g[l][i][i ^ l_lanes]});
        // m_cross_r0: only within r0 (i,j < L); r1 idle
        for (int i = l_lanes; i < N; ++i) sat.add_clause({-m_cross_r0[l], idle[l][i]});
        for (int i = 0; i < l_lanes; ++i)
            if (g[l][i][i ^ l_lanes]) sat.add_clause({-m_cross_r0[l], -g[l][i][i ^ l_lanes]});
        // m_cross_both: no vertical pairs
        for (int i = 0; i < N; ++i)
            if (g[l][i][i ^ l_lanes]) sat.add_clause({-m_cross_both[l], -g[l][i][i ^ l_lanes]});

        // Intra modes
        for (int ki = 0; ki < 9; ++ki) {
            auto restrict_reg = [&](int sv, int reg_start, int reg_end) {
                for (int i = reg_start; i < reg_end; ++i) {
                    int blk = i / 4, off = i % 4;
                    int partner = blk * 4 + VPSHUFD_INVS[ki][off];
                    for (int j = 0; j < N; ++j) {
                        if (g[l][i][j] && j != partner) sat.add_clause({-sv, -g[l][i][j]});
                    }
                    if (partner == i) sat.add_clause({-sv, idle[l][i]});
                }
            };
            // intra_r1
            for (int i = 0; i < l_lanes; ++i) sat.add_clause({-m_intra_r1[l][ki], idle[l][i]});
            restrict_reg(m_intra_r1[l][ki], l_lanes, N);
            // intra_r0
            for (int i = l_lanes; i < N; ++i) sat.add_clause({-m_intra_r0[l][ki], idle[l][i]});
            restrict_reg(m_intra_r0[l][ki], 0, l_lanes);
            // intra_both
            restrict_reg(m_intra_both[l][ki], 0, N);
        }
    }
    sat.encode_at_most_k(shfl_bits, max_shfl);
    sat.encode_at_most_k(cross_bits, max_cross);

    auto add_example = [&](uint64_t x) {
        std::vector<FLit> cur(N);
        for (int w = 0; w < N; ++w) cur[w] = ((x >> w) & 1ULL) ? FLit::True() : FLit::False();
        for (int l = 0; l < depth; ++l) {
            std::vector<FLit> nxt(N);
            for (int w = 0; w < N; ++w) nxt[w] = FLit::Lit(sat.new_var());
            for (int w = 0; w < N; ++w) {
                sat.encode_imp_eq(FLit::Lit(idle[l][w]), nxt[w], cur[w]);
                for (int o = 0; o < N; ++o) if (g[l][w][o]) {
                    sat.encode_imp_and(FLit::Lit(g[l][w][o]), nxt[w], cur[w], cur[o]);
                    sat.encode_imp_or(FLit::Lit(g[l][o][w]), nxt[w], cur[w], cur[o]);
                }
            }
            cur.swap(nxt);
        }
        task.encode_postcond(N, sat, x, cur);
    };

    // Seed examples respecting sorted_prefix!
    std::vector<uint64_t> seeds;
    uint64_t rng = 0xabcdef123456789ULL;
    for (int z0 = 0; z0 <= sorted_prefix; ++z0) {
        int o0 = sorted_prefix - z0;
        uint64_t pref = (o0 == 0) ? 0ULL : (((1ULL << o0) - 1ULL) << z0);
        for (int s = 0; s < 4; ++s) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            uint64_t r = rng & ((1ULL << (N - sorted_prefix)) - 1ULL);
            uint64_t x = pref | (r << sorted_prefix);
            seeds.push_back(x);
        }
    }
    std::sort(seeds.begin(), seeds.end());
    seeds.erase(std::unique(seeds.begin(), seeds.end()), seeds.end());
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[stream_avx2 2x%d %s D=%d S<=%d C<=%d] TIMEOUT (%.2fs)\n",
                    l_lanes, task.label().c_str(), depth, max_shfl, max_cross, elapsed_ms / 1000.0);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[stream_avx2 2x%d %s D=%d S<=%d C<=%d] PROVEN UNSAT in %.2fs (%d iters, %d ex)\n",
                    l_lanes, task.label().c_str(), depth, max_shfl, max_cross, sec, iters, total_ex);
            return false;
        }
        if (res != 10) return false;

        std::vector<std::vector<std::pair<int, int>>> layers(depth);
        std::vector<std::pair<int, int>> flat;
        std::vector<std::string> kinds(depth);
        int tot_shfl = 0, tot_cross = 0;
        for (int l = 0; l < depth; ++l) {
            if (sat.val(m_vert[l])) { kinds[l] = "vert_minmax"; }
            else if (sat.val(m_cross_r1[l])) { kinds[l] = "cross_r1"; tot_shfl += 1; tot_cross += 1; }
            else if (sat.val(m_cross_r0[l])) { kinds[l] = "cross_r0"; tot_shfl += 1; tot_cross += 1; }
            else if (sat.val(m_cross_both[l])) { kinds[l] = "cross_both"; tot_shfl += 2; tot_cross += 2; }
            else {
                for (int k = 0; k < 9; ++k) {
                    if (sat.val(m_intra_r1[l][k])) { kinds[l] = "vpshufd_r1"; tot_shfl += 1; break; }
                    if (sat.val(m_intra_r0[l][k])) { kinds[l] = "vpshufd_r0"; tot_shfl += 1; break; }
                    if (sat.val(m_intra_both[l][k])) { kinds[l] = "vpshufd_both"; tot_shfl += 2; break; }
                }
            }
            for (int i = 0; i < N; ++i)
                for (int j = 0; j < N; ++j)
                    if (g[l][i][j] && sat.val(g[l][i][j])) {
                        layers[l].push_back({i, j});
                        flat.push_back({i, j});
                    }
        }
        auto cex = verify_ces_fast(N, task, flat, sorted_prefix, 16);
        if (cex.empty()) {
            uint64_t dummy = 0;
            bool ok_t = verify_ces_tseitin(N, task, flat, sorted_prefix, dummy);
            assert(ok_t);
            fprintf(stderr,
                    "[stream_avx2 2x%d %s D=%d] VERIFIED! shfl=%d cross=%d CEs=%zu (%.2fs, %d iters, %d ex)\n",
                    l_lanes, task.label().c_str(), depth, tot_shfl, tot_cross, flat.size(), sec, iters, total_ex);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"stream-sorted-simd\",\n";
                f << "  \"isa\": \"" << (l_lanes == 8 ? "AVX2" : "AVX-512") << "\",\n";
                f << "  \"lanes\": " << l_lanes << ",\n";
                f << "  \"sorted_prefix\": " << sorted_prefix << ",\n";
                f << "  \"n\": " << N << ",\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"depth\": " << depth << ",\n";
                f << "  \"total_shuffles\": " << tot_shfl << ",\n";
                f << "  \"cross_128b\": " << tot_cross << ",\n";
                f << "  \"ces\": " << flat.size() << ",\n";
                f << "  \"verified\": \"" << (N <= 16 ? "exhaustive_sorted_prefix" : "cadical_tseitin_unsat") << "\",\n";
                f << "  \"layers\": [\n";
                for (int l = 0; l < depth; ++l) {
                    f << "    {\"layer\": " << l << ", \"kind\": \"" << kinds[l] << "\", \"ces\": [";
                    for (size_t idx = 0; idx < layers[l].size(); ++idx) {
                        f << "[" << layers[l][idx].first << "," << layers[l][idx].second << "]"
                          << (idx + 1 < layers[l].size() ? "," : "");
                    }
                    f << "]}" << (l + 1 < depth ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : cex) add_example(x);
        total_ex += (int)cex.size();
    }
}

// ============================================================================
// MODE 5: AlphaDev-Plus Exact Branchless Half-CE (`2F + H`) Scalar Synthesizer
// Directly minimizes `2F + H` (exact scalar min/max / cmov instruction count!)
// for Sort(N), Median(N), and SelectK(N, K) with exact UNSAT lower bounds!
// ============================================================================
struct HalfCeStats {
    int full_ces = 0;
    int half_ces = 0;
    int ops_2f_h = 0;
    int depth = 0;
    std::vector<int> ce_mode; // 0=dead, 1=min_only, 2=max_only, 3=full
};

static HalfCeStats analyze_halfce(int n, Task task, const std::vector<std::pair<int, int>> &ces) {
    int L = (int)ces.size();
    std::vector<bool> live(n, false);
    if (task.kind == TaskKind::Sort) std::fill(live.begin(), live.end(), true);
    else if (task.kind == TaskKind::TopK || task.kind == TaskKind::SortedTopK)
        for (int i = 0; i < task.k; ++i) live[i] = true;
    else if (task.kind == TaskKind::Median) {
        int m = n / 2;
        if (n % 2 == 1) live[m] = true;
        else { live[m - 1] = true; live[m] = true; }
    }
    HalfCeStats st;
    st.ce_mode.assign(L, 0);
    for (int k = L - 1; k >= 0; --k) {
        auto [a, b] = ces[k];
        bool la = live[a], lb = live[b];
        if (la && lb) { st.ce_mode[k] = 3; st.full_ces++; st.ops_2f_h += 2; }
        else if (la)  { st.ce_mode[k] = 1; st.half_ces++; st.ops_2f_h += 1; }
        else if (lb)  { st.ce_mode[k] = 2; st.half_ces++; st.ops_2f_h += 1; }
        if (la || lb) { live[a] = true; live[b] = true; }
    }
    std::vector<int> wd(n, 0);
    for (int k = 0; k < L; ++k) {
        if (st.ce_mode[k] == 0) continue;
        auto [a, b] = ces[k];
        int d = std::max(wd[a], wd[b]) + 1;
        if (st.ce_mode[k] & 1) wd[a] = d;
        if (st.ce_mode[k] & 2) wd[b] = d;
        st.depth = std::max(st.depth, d);
    }
    return st;
}

// Synthesize exact comparator network minimizing `2F + H <= max_ops` (with up to max_ces CEs)!
// Each step k in 0..max_ces-1 chooses a directed pair (a, b) with a < b (or idle),
// AND explicitly tracks liveness `live[k][w]` backwards from the output wires!
// Then `cost(k) = (used_lo[k] ? 1 : 0) + (used_hi[k] ? 1 : 0)` and `sum_k cost(k) <= max_ops`!
static bool run_halfce_synth(
    int n,
    Task task,
    int max_ces,
    int max_ops,
    int timeout_sec,
    const std::string &out_path
) {
    auto t0 = Clock::now();
    fprintf(stderr, "[halfce] N=%d task=%s max_ces=%d max_2F+H=%d\n",
            n, task.label().c_str(), max_ces, max_ops);

    Sat sat(timeout_sec * 1000LL);
    // Pairs: undirected (a, b) with a < b; for standard comparator networks on Sort/Median/TopK,
    // wait: for TopK(0..K) and Sort and Median, is standard-form (a < b) WLOG?
    // YES! Knuth's Theorem: ANY comparator network can be converted to standard form (all CEs a < b)
    // with the EXACT same number of CEs, depth, AND exact same 2F+H (wait: for Median, output is wire m;
    // for TopK(0..K), standard form puts K smallest in 0..K; standard form is 100% WLOG for Sort, TopK, SortedTopK, Median
    // up to wire relabeling, and since inputs are arbitrary, wire relabeling only permutes output wire indices!).
    // Wait: for TopK(K), output wires are fixed 0..K-1, and Knuth's standard-form proof applies to Sort and TopK(0..K)
    // AND Median(m) because relabeling wires preserving {0..K-1} or {m} still works? Wait: to be 100% sure we don't miss
    // any non-standard Half-CE saving when outputs are fixed, let's allow standard form a < b for Sort/TopK/SortedTopK/Median
    // (Wait: in Median, reversing a CE (a,b) -> (b,a) swaps wire a and b after it, which is identical!).
    // Let's use all pairs a < b (N*(N-1)/2 pairs)!
    std::vector<std::pair<int, int>> pairs;
    for (int a = 0; a < n; ++a)
        for (int b = a + 1; b < n; ++b)
            pairs.push_back({a, b});
    int P = (int)pairs.size();

    // Per step k in 0..max_ces-1:
    //   sel[k][p] : CE k is pairs[p]
    //   used_lo[k], used_hi[k]: whether the min / max output of CE k is live!
    std::vector<std::vector<int>> sel(max_ces, std::vector<int>(P));
    std::vector<std::vector<int>> live(max_ces + 1, std::vector<int>(n));
    std::vector<int> op_bits;

    for (int k = 0; k <= max_ces; ++k)
        for (int w = 0; w < n; ++w)
            live[k][w] = sat.new_var();

    // Output liveness at k = max_ces:
    for (int w = 0; w < n; ++w) {
        bool is_out = false;
        if (task.kind == TaskKind::Sort) is_out = true;
        else if (task.kind == TaskKind::TopK || task.kind == TaskKind::SortedTopK) is_out = (w < task.k);
        else if (task.kind == TaskKind::Median) {
            int m = n / 2;
            is_out = (n % 2 == 1) ? (w == m) : (w == m - 1 || w == m);
        }
        sat.add_clause({is_out ? live[max_ces][w] : -live[max_ces][w]});
    }

    for (int k = 0; k < max_ces; ++k) {
        for (int p = 0; p < P; ++p) sel[k][p] = sat.new_var();
        sat.encode_exactly_one(sel[k]);

        int ulo = sat.new_var();
        int uhi = sat.new_var();
        op_bits.push_back(ulo);
        op_bits.push_back(uhi);
        // Require every CE to be useful (ulo || uhi)!
        sat.add_clause({ulo, uhi});

        for (int p = 0; p < P; ++p) {
            int a = pairs[p].first, b = pairs[p].second;
            int sv = sel[k][p];
            // ulo == live[k+1][a], uhi == live[k+1][b]
            sat.add_clause({-sv, -ulo, live[k + 1][a]});
            sat.add_clause({-sv, ulo, -live[k + 1][a]});
            sat.add_clause({-sv, -uhi, live[k + 1][b]});
            sat.add_clause({-sv, uhi, -live[k + 1][b]});
            // Backwards liveness propagation:
            // live[k][a] = live[k+1][a] || live[k+1][b]
            // live[k][b] = live[k+1][a] || live[k+1][b]
            sat.add_clause({-sv, -live[k + 1][a], live[k][a]});
            sat.add_clause({-sv, -live[k + 1][b], live[k][a]});
            sat.add_clause({-sv, -live[k][a], live[k + 1][a], live[k + 1][b]});
            sat.add_clause({-sv, -live[k + 1][a], live[k][b]});
            sat.add_clause({-sv, -live[k + 1][b], live[k][b]});
            sat.add_clause({-sv, -live[k][b], live[k + 1][a], live[k + 1][b]});
            // Other wires unchanged:
            for (int w = 0; w < n; ++w) if (w != a && w != b) {
                sat.add_clause({-sv, -live[k][w], live[k + 1][w]});
                sat.add_clause({-sv, live[k][w], -live[k + 1][w]});
            }
        }
        // Symmetry breaking: no consecutive identical CE!
        if (k > 0) {
            for (int p = 0; p < P; ++p) sat.add_clause({-sel[k - 1][p], -sel[k][p]});
        }
    }
    sat.encode_at_most_k(op_bits, max_ops);

    auto add_example = [&](uint64_t x) {
        std::vector<FLit> cur(n);
        for (int w = 0; w < n; ++w) cur[w] = ((x >> w) & 1ULL) ? FLit::True() : FLit::False();
        for (int k = 0; k < max_ces; ++k) {
            std::vector<FLit> nxt(n);
            for (int w = 0; w < n; ++w) nxt[w] = FLit::Lit(sat.new_var());
            for (int p = 0; p < P; ++p) {
                int a = pairs[p].first, b = pairs[p].second;
                FLit sv = FLit::Lit(sel[k][p]);
                sat.encode_imp_and(sv, nxt[a], cur[a], cur[b]);
                sat.encode_imp_or(sv, nxt[b], cur[a], cur[b]);
                for (int w = 0; w < n; ++w) if (w != a && w != b) {
                    sat.encode_imp_eq(sv, nxt[w], cur[w]);
                }
            }
            cur.swap(nxt);
        }
        task.encode_postcond(n, sat, x, cur);
    };

    // Seed examples near critical Hamming weights!
    std::vector<uint64_t> seeds;
    uint64_t rng = 0x517cc1b727220a95ULL;
    uint64_t mask = (1ULL << n) - 1ULL;
    if (n <= 6) {
        for (uint64_t x = 1; x < mask; ++x) seeds.push_back(x);
    } else {
        for (int s = 0; s < 48; ++s) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            uint64_t x = rng & mask;
            if (x != 0 && x != mask) seeds.push_back(x);
        }
        for (int i = 0; i < n; ++i) {
            seeds.push_back(1ULL << i);
            seeds.push_back(mask ^ (1ULL << i));
        }
    }
    std::sort(seeds.begin(), seeds.end());
    seeds.erase(std::unique(seeds.begin(), seeds.end()), seeds.end());
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[halfce N=%d %s L=%d ops<=%d] TIMEOUT (%.2fs)\n",
                    n, task.label().c_str(), max_ces, max_ops, elapsed_ms / 1000.0);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[halfce N=%d %s L=%d ops<=%d] PROVEN UNSAT in %.2fs (%d iters, %d ex)\n",
                    n, task.label().c_str(), max_ces, max_ops, sec, iters, total_ex);
            return false;
        }
        if (res != 10) return false;

        std::vector<std::pair<int, int>> ces;
        for (int k = 0; k < max_ces; ++k) {
            for (int p = 0; p < P; ++p) {
                if (sat.val(sel[k][p])) { ces.push_back(pairs[p]); break; }
            }
        }
        auto cex = verify_ces_fast(n, task, ces, 0, 16);
        if (cex.empty()) {
            auto st = analyze_halfce(n, task, ces);
            fprintf(stderr,
                    "[halfce N=%d %s] VERIFIED 2^%d! L=%d D=%d 2F+H=%d (%dF+%dH) (%.2fs, %d iters)\n",
                    n, task.label().c_str(), n, (int)ces.size(), st.depth, st.ops_2f_h,
                    st.full_ces, st.half_ces, sec, iters);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"scalar-halfce\",\n";
                f << "  \"n\": " << n << ",\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"ces\": " << ces.size() << ",\n";
                f << "  \"depth\": " << st.depth << ",\n";
                f << "  \"full_ces\": " << st.full_ces << ",\n";
                f << "  \"half_ces\": " << st.half_ces << ",\n";
                f << "  \"minmax_ops_2f_h\": " << st.ops_2f_h << ",\n";
                f << "  \"verified\": \"exhaustive_2_" << n << "\",\n";
                f << "  \"ops\": [\n";
                for (size_t k = 0; k < ces.size(); ++k) {
                    const char *mstr = st.ce_mode[k] == 3 ? "full" : (st.ce_mode[k] == 1 ? "min_only" : "max_only");
                    f << "    {\"i\": " << ces[k].first << ", \"j\": " << ces[k].second
                      << ", \"mode\": \"" << mstr << "\"}" << (k + 1 < ces.size() ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : cex) add_example(x);
        total_ex += (int)cex.size();
    }
}

// Also: Pure Monotone min/max DAG synthesizer for Median(N) (each gate is 1 single min(u,v) OR max(u,v) op!)
// Tests whether unrestricted fanout min/max beats comparator-network 2F+H!
static bool run_monotone_median_dag(int n, int num_gates, int timeout_sec, const std::string &out_path) {
    assert(n % 2 == 1);
    auto t0 = Clock::now();
    fprintf(stderr, "[monotone_dag] Median(%d) gates=%d\n", n, num_gates);

    Sat sat(timeout_sec * 1000LL);
    // Nodes 0..n-1 are inputs; nodes n..n+num_gates-1 are gates.
    // Gate g (index n+g) has:
    //   is_max[g] : 0 = min, 1 = max
    //   inp1[g][u], inp2[g][v] with 0 <= u < v < n + g
    std::vector<int> is_max(num_gates);
    std::vector<std::vector<int>> inp1(num_gates), inp2(num_gates);
    for (int g = 0; g < num_gates; ++g) {
        int m = n + g;
        is_max[g] = sat.new_var();
        inp1[g].resize(m);
        inp2[g].resize(m);
        for (int u = 0; u < m; ++u) { inp1[g][u] = sat.new_var(); inp2[g][u] = sat.new_var(); }
        sat.encode_exactly_one(inp1[g]);
        sat.encode_exactly_one(inp2[g]);
        // Enforce u < v (breaks commutativity symmetry!)
        for (int u = 0; u < m; ++u)
            for (int v = 0; v <= u; ++v)
                sat.add_clause({-inp1[g][u], -inp2[g][v]});
    }

    auto add_example = [&](uint64_t x) {
        std::vector<FLit> val(n + num_gates);
        for (int i = 0; i < n; ++i) val[i] = ((x >> i) & 1ULL) ? FLit::True() : FLit::False();
        for (int g = 0; g < num_gates; ++g) {
            int m = n + g;
            FLit a = FLit::Lit(sat.new_var());
            FLit b = FLit::Lit(sat.new_var());
            for (int u = 0; u < m; ++u) {
                sat.encode_imp_eq(FLit::Lit(inp1[g][u]), a, val[u]);
                sat.encode_imp_eq(FLit::Lit(inp2[g][u]), b, val[u]);
            }
            FLit out = FLit::Lit(sat.new_var());
            FLit mx = FLit::Lit(is_max[g]);
            sat.encode_imp_or(mx, out, a, b);
            sat.encode_imp_and(mx.neg(), out, a, b);
            val[n + g] = out;
        }
        int ones = __builtin_popcountll(x);
        FLit target = val[n + num_gates - 1];
        sat.add_fclause({ones > n / 2 ? target : target.neg()});
    };

    // Seed boundary slices (wt = n/2 and wt = n/2 + 1 are 100% sufficient by monotonicity!)
    std::vector<uint64_t> seeds;
    uint64_t total = 1ULL << n;
    int m = n / 2;
    for (uint64_t x = 0; x < total; ++x) {
        int pc = __builtin_popcountll(x);
        if (pc == m || pc == m + 1) seeds.push_back(x);
    }
    if (seeds.size() > 64) {
        // Sample first 40 for CEGIS
        std::vector<uint64_t> sub;
        for (size_t i = 0; i < seeds.size(); i += seeds.size() / 40) sub.push_back(seeds[i]);
        for (uint64_t x : sub) add_example(x);
    } else {
        for (uint64_t x : seeds) add_example(x);
    }

    int iters = 0;
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[monotone_dag Median(%d) G=%d] TIMEOUT (%.2fs)\n", n, num_gates, elapsed_ms / 1000.0);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[monotone_dag Median(%d) G=%d] PROVEN UNSAT in %.2fs (%d iters)\n", n, num_gates, sec, iters);
            return false;
        }
        if (res != 10) return false;

        struct Gate { int u, v; bool mx; };
        std::vector<Gate> gates(num_gates);
        for (int g = 0; g < num_gates; ++g) {
            gates[g].mx = sat.val(is_max[g]);
            for (int u = 0; u < n + g; ++u) if (sat.val(inp1[g][u])) { gates[g].u = u; break; }
            for (int v = 0; v < n + g; ++v) if (sat.val(inp2[g][v])) { gates[g].v = v; break; }
        }

        // Exhaustively verify all 2^n inputs!
        std::vector<uint64_t> bad;
        for (uint64_t x = 0; x < total; ++x) {
            uint64_t bits = x;
            for (int g = 0; g < num_gates; ++g) {
                uint64_t a = (bits >> gates[g].u) & 1ULL;
                uint64_t b = (bits >> gates[g].v) & 1ULL;
                uint64_t o = gates[g].mx ? (a | b) : (a & b);
                bits |= (o << (n + g));
            }
            int out = (int)((bits >> (n + num_gates - 1)) & 1ULL);
            int want = (__builtin_popcountll(x) > m) ? 1 : 0;
            if (out != want) {
                bad.push_back(x);
                if (bad.size() >= 16) break;
            }
        }
        if (bad.empty()) {
            fprintf(stderr, "[monotone_dag Median(%d) G=%d] VERIFIED ALL 2^%d in %.2fs (%d iters)!\n",
                    n, num_gates, n, sec, iters);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"monotone-minmax-dag\",\n";
                f << "  \"n\": " << n << ",\n";
                f << "  \"task\": \"median\",\n";
                f << "  \"minmax_ops\": " << num_gates << ",\n";
                f << "  \"verified\": \"exhaustive_2_" << n << "\",\n";
                f << "  \"gates\": [\n";
                for (int g = 0; g < num_gates; ++g) {
                    f << "    {\"dst\": " << (n + g) << ", \"op\": \"" << (gates[g].mx ? "max" : "min")
                      << "\", \"a\": " << gates[g].u << ", \"b\": " << gates[g].v << "}"
                      << (g + 1 < num_gates ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : bad) add_example(x);
    }
}

// ============================================================================
// Also: Layered Half-CE synthesizer (exact depth D + exact 2F+H) for larger N (9..15)!
// Allows parallel CEs per layer -> 50x fewer SAT steps than sequential CE-by-CE!
// ============================================================================
static bool run_halfce_layered(
    int n,
    Task task,
    int depth,
    int max_ops,
    int timeout_sec,
    const std::string &out_path
) {
    auto t0 = Clock::now();
    fprintf(stderr, "[halfce_layered] N=%d task=%s D=%d max_2F+H=%d\n",
            n, task.label().c_str(), depth, max_ops);

    Sat sat(timeout_sec * 1000LL);
    std::vector<std::vector<std::vector<int>>> g(depth, std::vector<std::vector<int>>(n, std::vector<int>(n, 0)));
    std::vector<std::vector<int>> idle(depth, std::vector<int>(n, 0));
    std::vector<std::vector<int>> live(depth + 1, std::vector<int>(n, 0));
    std::vector<int> op_bits;

    for (int l = 0; l <= depth; ++l)
        for (int w = 0; w < n; ++w)
            live[l][w] = sat.new_var();

    for (int w = 0; w < n; ++w) {
        bool is_out = false;
        if (task.kind == TaskKind::Sort) is_out = true;
        else if (task.kind == TaskKind::TopK || task.kind == TaskKind::SortedTopK) is_out = (w < task.k);
        else if (task.kind == TaskKind::Median) {
            int m = n / 2;
            is_out = (n % 2 == 1) ? (w == m) : (w == m - 1 || w == m);
        }
        sat.add_clause({is_out ? live[depth][w] : -live[depth][w]});
    }

    for (int l = 0; l < depth; ++l) {
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                g[l][a][b] = sat.new_var();
        for (int w = 0; w < n; ++w) {
            idle[l][w] = sat.new_var();
            std::vector<int> inc = {idle[l][w]};
            for (int o = 0; o < n; ++o) {
                if (o > w) inc.push_back(g[l][w][o]);
                if (o < w) inc.push_back(g[l][o][w]);
            }
            sat.encode_exactly_one(inc);
            // Wire w uses 1 min/max op in layer l iff !idle[l][w] && live[l+1][w]!
            int used = sat.new_var();
            sat.add_clause({-used, -idle[l][w]});
            sat.add_clause({-used, live[l + 1][w]});
            sat.add_clause({used, idle[l][w], -live[l + 1][w]});
            op_bits.push_back(used);
            // Idle wire preserves liveness:
            sat.add_clause({-idle[l][w], -live[l][w], live[l + 1][w]});
            sat.add_clause({-idle[l][w], live[l][w], -live[l + 1][w]});
        }
        for (int a = 0; a < n; ++a) {
            for (int b = a + 1; b < n; ++b) {
                int gv = g[l][a][b];
                sat.add_clause({-gv, -live[l + 1][a], live[l][a]});
                sat.add_clause({-gv, -live[l + 1][b], live[l][a]});
                sat.add_clause({-gv, -live[l][a], live[l + 1][a], live[l + 1][b]});
                sat.add_clause({-gv, -live[l + 1][a], live[l][b]});
                sat.add_clause({-gv, -live[l + 1][b], live[l][b]});
                sat.add_clause({-gv, -live[l][b], live[l + 1][a], live[l + 1][b]});
            }
        }
    }
    sat.encode_at_most_k(op_bits, max_ops);

    auto add_example = [&](uint64_t x) {
        std::vector<FLit> cur(n);
        for (int w = 0; w < n; ++w) cur[w] = ((x >> w) & 1ULL) ? FLit::True() : FLit::False();
        for (int l = 0; l < depth; ++l) {
            std::vector<FLit> nxt(n);
            for (int w = 0; w < n; ++w) nxt[w] = FLit::Lit(sat.new_var());
            for (int w = 0; w < n; ++w) {
                sat.encode_imp_eq(FLit::Lit(idle[l][w]), nxt[w], cur[w]);
                for (int o = w + 1; o < n; ++o)
                    sat.encode_imp_and(FLit::Lit(g[l][w][o]), nxt[w], cur[w], cur[o]);
                for (int o = 0; o < w; ++o)
                    sat.encode_imp_or(FLit::Lit(g[l][o][w]), nxt[w], cur[o], cur[w]);
            }
            cur.swap(nxt);
        }
        task.encode_postcond(n, sat, x, cur);
    };

    std::vector<uint64_t> seeds;
    uint64_t rng = 0x13579bdf2468ace0ULL;
    uint64_t mask = (1ULL << n) - 1ULL;
    for (int s = 0; s < 48; ++s) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        uint64_t x = rng & mask;
        if (x != 0 && x != mask) seeds.push_back(x);
    }
    for (int i = 0; i < n; ++i) {
        seeds.push_back(1ULL << i);
        seeds.push_back(mask ^ (1ULL << i));
    }
    std::sort(seeds.begin(), seeds.end());
    seeds.erase(std::unique(seeds.begin(), seeds.end()), seeds.end());
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[halfce_layered N=%d %s D=%d ops<=%d] TIMEOUT (%.2fs)\n",
                    n, task.label().c_str(), depth, max_ops, elapsed_ms / 1000.0);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[halfce_layered N=%d %s D=%d ops<=%d] PROVEN UNSAT in %.2fs (%d iters, %d ex)\n",
                    n, task.label().c_str(), depth, max_ops, sec, iters, total_ex);
            return false;
        }
        if (res != 10) return false;

        std::vector<std::pair<int, int>> ces;
        for (int l = 0; l < depth; ++l)
            for (int a = 0; a < n; ++a)
                for (int b = a + 1; b < n; ++b)
                    if (sat.val(g[l][a][b])) ces.push_back({a, b});

        auto cex = verify_ces_fast(n, task, ces, 0, 16);
        if (cex.empty()) {
            // Strip dead CEs and re-verify!
            auto st0 = analyze_halfce(n, task, ces);
            std::vector<std::pair<int, int>> clean;
            for (size_t k = 0; k < ces.size(); ++k) if (st0.ce_mode[k] != 0) clean.push_back(ces[k]);
            assert(verify_ces_fast(n, task, clean, 0, 1).empty());
            auto st = analyze_halfce(n, task, clean);
            fprintf(stderr,
                    "[halfce_layered N=%d %s D=%d] VERIFIED 2^%d! L=%zu D=%d 2F+H=%d (%dF+%dH) (%.2fs, %d iters)\n",
                    n, task.label().c_str(), depth, n, clean.size(), st.depth, st.ops_2f_h,
                    st.full_ces, st.half_ces, sec, iters);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"scalar-halfce\",\n";
                f << "  \"n\": " << n << ",\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"ces\": " << clean.size() << ",\n";
                f << "  \"depth\": " << st.depth << ",\n";
                f << "  \"full_ces\": " << st.full_ces << ",\n";
                f << "  \"half_ces\": " << st.half_ces << ",\n";
                f << "  \"minmax_ops_2f_h\": " << st.ops_2f_h << ",\n";
                f << "  \"verified\": \"exhaustive_2_" << n << "\",\n";
                f << "  \"ops\": [\n";
                for (size_t k = 0; k < clean.size(); ++k) {
                    const char *mstr = st.ce_mode[k] == 3 ? "full" : (st.ce_mode[k] == 1 ? "min_only" : "max_only");
                    f << "    {\"i\": " << clean[k].first << ", \"j\": " << clean[k].second
                      << ", \"mode\": \"" << mstr << "\"}" << (k + 1 < clean.size() ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : cex) add_example(x);
        total_ex += (int)cex.size();
    }
}

// Fast schedule-based AVX-512 1x16 synthesizer:
//   sched: string of 'I' (intra-128b vpshufd, sparse 3-partner encoding!) and 'X' (cross-128b vpermd/vshufi32x4).
//   pre_sort4: if true, prepends 3 optimal vpshufd layers sorting each 4-lane block ascending (0 cross-128b!),
//              then synthesizes the remaining layers in `sched` over all 5^4 = 625 sorted-4-block states,
//              and finally exhaustively verifies the FULL composed network on all 2^16 = 65536 inputs!
static bool run_avx512_1reg_sched(
    Task task,
    const std::string &sched,
    bool pre_sort4,
    int timeout_sec,
    const std::string &out_path
) {
    constexpr int N = 16;
    const int D = (int)sched.size();
    auto t0 = Clock::now();
    fprintf(stderr, "[avx512_1reg_sched] N=16 task=%s pre_sort4=%d sched=%s (total_D=%d)\n",
            task.label().c_str(), (int)pre_sort4, sched.c_str(), D + (pre_sort4 ? 3 : 0));

    // Pre-sort4 layers: 3 vpshufd layers (0 cross-128b!) sorting each 4-lane block ascending
    std::vector<std::vector<std::pair<int, int>>> pre_layers;
    if (pre_sort4) {
        std::vector<std::pair<int, int>> l0, l1, l2;
        for (int b = 0; b < 4; ++b) {
            int o = b * 4;
            l0.push_back({o + 0, o + 2}); l0.push_back({o + 1, o + 3});
            l1.push_back({o + 0, o + 1}); l1.push_back({o + 2, o + 3});
            l2.push_back({o + 1, o + 2});
        }
        pre_layers = {l0, l1, l2};
    }

    Sat sat(timeout_sec * 1000LL);
    std::vector<std::vector<std::vector<int>>> g(D, std::vector<std::vector<int>>(N, std::vector<int>(N, 0)));
    std::vector<std::vector<int>> idle(D, std::vector<int>(N, 0));

    for (int l = 0; l < D; ++l) {
        bool is_x = (sched[l] == 'X');
        std::vector<int> intra_sel;
        if (!is_x) {
            intra_sel.resize(9);
            for (int k = 0; k < 9; ++k) intra_sel[k] = sat.new_var();
            sat.encode_exactly_one(intra_sel);
        }
        for (int i = 0; i < N; ++i) {
            for (int j = 0; j < N; ++j) {
                if (i == j) continue;
                if (is_x || (i / 4 == j / 4)) g[l][i][j] = sat.new_var();
            }
        }
        for (int w = 0; w < N; ++w) {
            idle[l][w] = sat.new_var();
            std::vector<int> inc = {idle[l][w]};
            for (int o = 0; o < N; ++o) if (g[l][w][o]) {
                inc.push_back(g[l][w][o]);
                inc.push_back(g[l][o][w]);
            }
            sat.encode_exactly_one(inc);
        }
        if (!is_x) {
            for (int ki = 0; ki < 9; ++ki) {
                int sv = intra_sel[ki];
                for (int i = 0; i < N; ++i) {
                    int blk = i / 4, off = i % 4;
                    int partner = blk * 4 + VPSHUFD_INVS[ki][off];
                    for (int j = blk * 4; j < blk * 4 + 4; ++j) {
                        if (i != j && j != partner) sat.add_clause({-sv, -g[l][i][j]});
                    }
                    if (partner == i) sat.add_clause({-sv, idle[l][i]});
                }
            }
        }
    }

    auto apply_pre = [&](uint64_t x) -> uint64_t {
        uint64_t y = x;
        for (const auto &ly : pre_layers) {
            for (auto [lo, hi] : ly) {
                if (((y >> lo) & 1ULL) > ((y >> hi) & 1ULL)) y ^= (1ULL << lo) | (1ULL << hi);
            }
        }
        return y;
    };

    auto add_example = [&](uint64_t x_orig) {
        uint64_t x = apply_pre(x_orig);
        std::vector<FLit> cur(N);
        for (int w = 0; w < N; ++w) cur[w] = ((x >> w) & 1ULL) ? FLit::True() : FLit::False();
        for (int l = 0; l < D; ++l) {
            std::vector<FLit> nxt(N);
            for (int w = 0; w < N; ++w) nxt[w] = FLit::Lit(sat.new_var());
            for (int w = 0; w < N; ++w) {
                sat.encode_imp_eq(FLit::Lit(idle[l][w]), nxt[w], cur[w]);
                for (int o = 0; o < N; ++o) if (g[l][w][o]) {
                    sat.encode_imp_and(FLit::Lit(g[l][w][o]), nxt[w], cur[w], cur[o]);
                    sat.encode_imp_or(FLit::Lit(g[l][o][w]), nxt[w], cur[w], cur[o]);
                }
            }
            cur.swap(nxt);
        }
        task.encode_postcond(N, sat, x_orig, cur);
    };

    // Build all 625 sorted-4-block states if pre_sort4, else smart seeds
    std::vector<uint64_t> all_states;
    if (pre_sort4) {
        static constexpr uint64_t S4[5] = {0x0, 0x8, 0xC, 0xE, 0xF};
        for (int a = 0; a < 5; ++a)
            for (int b = 0; b < 5; ++b)
                for (int c = 0; c < 5; ++c)
                    for (int d = 0; d < 5; ++d) {
                        uint64_t x = S4[a] | (S4[b] << 4) | (S4[c] << 8) | (S4[d] << 12);
                        if (x != 0 && x != 0xFFFFULL) all_states.push_back(x);
                    }
    }
    std::vector<uint64_t> seeds;
    uint64_t rng = 0x987654321abcdefULL;
    if (pre_sort4) {
        for (int i = 0; i < 48; ++i) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            seeds.push_back(all_states[rng % all_states.size()]);
        }
        seeds.push_back(0x000F); seeds.push_back(0x00F0); seeds.push_back(0x0F00); seeds.push_back(0xF000);
        seeds.push_back(0x00FF); seeds.push_back(0xFF00); seeds.push_back(0x0F0F); seeds.push_back(0xF0F0);
    } else {
        for (int i = 0; i < 40; ++i) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            uint64_t x = rng & 0xFFFFULL;
            if (x != 0 && x != 0xFFFFULL) seeds.push_back(x);
        }
        seeds.push_back(0x000F); seeds.push_back(0x00F0); seeds.push_back(0x0F00); seeds.push_back(0xF000);
    }
    std::sort(seeds.begin(), seeds.end());
    seeds.erase(std::unique(seeds.begin(), seeds.end()), seeds.end());
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[avx512_1reg_sched %s %s] TIMEOUT (%.2fs, %d iters, %d ex)\n",
                    task.label().c_str(), sched.c_str(), elapsed_ms / 1000.0, iters, total_ex);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[avx512_1reg_sched %s %s] PROVEN UNSAT in %.2fs (%d iters, %d ex)\n",
                    task.label().c_str(), sched.c_str(), sec, iters, total_ex);
            return false;
        }
        if (res != 10) return false;

        std::vector<std::vector<std::pair<int, int>>> full_layers = pre_layers;
        std::vector<bool> full_cross(pre_layers.size(), false);
        std::vector<std::pair<int, int>> flat;
        for (const auto &ly : pre_layers) for (auto ce : ly) flat.push_back(ce);
        for (int l = 0; l < D; ++l) {
            std::vector<std::pair<int, int>> ly;
            for (int i = 0; i < N; ++i)
                for (int j = 0; j < N; ++j)
                    if (g[l][i][j] && sat.val(g[l][i][j])) { ly.push_back({i, j}); flat.push_back({i, j}); }
            full_layers.push_back(ly);
            full_cross.push_back(sched[l] == 'X');
        }

        // Fast check on 625 states if pre_sort4, then FULL 2^16 exhaustive verification!
        std::vector<uint64_t> cex;
        if (pre_sort4) {
            for (uint64_t x : all_states) {
                uint64_t y = x;
                for (size_t li = pre_layers.size(); li < full_layers.size(); ++li)
                    for (auto [lo, hi] : full_layers[li])
                        if (((y >> lo) & 1ULL) > ((y >> hi) & 1ULL)) y ^= (1ULL << lo) | (1ULL << hi);
                if (!task.check_output(N, x, y)) {
                    cex.push_back(x);
                    if (cex.size() >= 16) break;
                }
            }
        } else {
            cex = verify_ces_fast(N, task, flat, 0, 16);
        }

        if (cex.empty()) {
            // 100% FULL 2^16 EXHAUSTIVE VERIFICATION on the composed network!
            auto full_bad = verify_ces_fast(N, task, flat, 0, 1);
            assert(full_bad.empty());
            int tot_D = (int)full_layers.size();
            int n_cross = 0;
            for (bool c : full_cross) if (c) ++n_cross;

            std::vector<bool> live(N, false);
            if (task.kind == TaskKind::Sort) std::fill(live.begin(), live.end(), true);
            else if (task.kind == TaskKind::TopK || task.kind == TaskKind::SortedTopK)
                for (int i = 0; i < task.k; ++i) live[i] = true;
            else if (task.kind == TaskKind::Median) { live[7] = true; live[8] = true; }
            std::vector<uint16_t> mask_lo(tot_D, 0), mask_hi(tot_D, 0);
            int half_layers = 0;
            for (int l = tot_D - 1; l >= 0; --l) {
                uint16_t mlo = 0, mhi = 0;
                for (auto [lo, hi] : full_layers[l]) {
                    if (live[lo]) mlo |= (uint16_t)(1u << lo);
                    if (live[hi]) mhi |= (uint16_t)(1u << hi);
                }
                mask_lo[l] = mlo; mask_hi[l] = mhi;
                if (mlo == 0 || mhi == 0) ++half_layers;
                for (auto [lo, hi] : full_layers[l])
                    if (live[lo] || live[hi]) { live[lo] = true; live[hi] = true; }
            }
            fprintf(stderr,
                    "[avx512_1reg_sched %s D=%d] VERIFIED ALL 2^16! cross=%d intra=%d CEs=%zu masked_half=%d (%.2fs, %d iters)\n",
                    task.label().c_str(), tot_D, n_cross, tot_D - n_cross, flat.size(), half_layers, sec, iters);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"avx512-1reg-masked\",\n";
                f << "  \"isa\": \"AVX-512\",\n";
                f << "  \"lanes\": 16,\n";
                f << "  \"n\": 16,\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"depth\": " << tot_D << ",\n";
                f << "  \"cross_128b\": " << n_cross << ",\n";
                f << "  \"intra_vpshufd\": " << (tot_D - n_cross) << ",\n";
                f << "  \"blends\": 0,\n";
                f << "  \"masked_half_layers\": " << half_layers << ",\n";
                f << "  \"ces\": " << flat.size() << ",\n";
                f << "  \"verified\": \"exhaustive_2_16\",\n";
                f << "  \"layers\": [\n";
                for (int l = 0; l < tot_D; ++l) {
                    std::vector<int> perm(N);
                    std::iota(perm.begin(), perm.end(), 0);
                    for (auto [lo, hi] : full_layers[l]) { perm[lo] = hi; perm[hi] = lo; }
                    std::string kind = !full_cross[l] ? "vpshufd" : (is_vshufi32x4_perm(N, perm) ? "vshufi32x4" : "vpermd");
                    f << "    {\"layer\": " << l << ", \"kind\": \"" << kind << "\", \"perm\": [";
                    for (int i = 0; i < N; ++i) f << perm[i] << (i + 1 < N ? "," : "");
                    f << "], \"k_min\": \"0x" << std::hex << mask_lo[l]
                      << "\", \"k_max\": \"0x" << mask_hi[l] << std::dec << "\", \"ces\": [";
                    for (size_t idx = 0; idx < full_layers[l].size(); ++idx) {
                        f << "[" << full_layers[l][idx].first << "," << full_layers[l][idx].second << "]"
                          << (idx + 1 < full_layers[l].size() ? "," : "");
                    }
                    f << "]}" << (l + 1 < tot_D ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : cex) add_example(x);
        total_ex += (int)cex.size();
    }
}

// Fast schedule-based AVX-512 2x16 (`vpermt2d` universal 32->16 crossbar) synthesizer!
//   sched: string of:
//     'V' = free vertical vpminsd/vpmaxsd (r0 vs r1, 0 shuffles, 0 blends!)
//     'I' = parallel intra-128b vpshufd on r0 & r1 (1c latency, 0 cross-128b, 0 blends via {k})
//     'X' = universal 32-wire vpermt2d crossbar (A=vpermt2d, B=vpermt2d, r0=min, r1=max, 0 blends!)
//   pre_mode: 0 = none, 1 = pre-sort eight 4-lane blocks (3 vpshufd, 0 cross-128b!),
//             2 = pre-sort four 8-lane halves (6 layers = 5 vpshufd + 1 cross-128b each reg!)
static bool run_avx512_2reg_sched(
    Task task,
    const std::string &sched,
    int pre_mode,
    int timeout_sec,
    const std::string &out_path
) {
    constexpr int N = 32;
    const int D = (int)sched.size();
    auto t0 = Clock::now();
    fprintf(stderr, "[avx512_2x16_sched] N=32 task=%s pre=%d sched=%s\n",
            task.label().c_str(), pre_mode, sched.c_str());

    std::vector<std::vector<std::pair<int, int>>> pre_layers;
    std::vector<std::string> pre_kinds;
    if (pre_mode >= 1) {
        // 3 vpshufd layers sorting each 4-lane block ascending (r0 blocks asc, r1 blocks asc)
        std::vector<std::pair<int, int>> l0, l1, l2;
        for (int b = 0; b < 8; ++b) {
            int o = b * 4;
            l0.push_back({o + 0, o + 2}); l0.push_back({o + 1, o + 3});
            l1.push_back({o + 0, o + 1}); l1.push_back({o + 2, o + 3});
            l2.push_back({o + 1, o + 2});
        }
        pre_layers = {l0, l1, l2};
        pre_kinds = {"vpshufd_both", "vpshufd_both", "vpshufd_both"};
    }
    if (pre_mode == 2) {
        // Merge adjacent 4-blocks into 8-blocks (1 cross-128b + 2 vpshufd = exact 6-layer Sort8!)
        std::vector<std::pair<int, int>> l3, l4, l5;
        for (int h = 0; h < 4; ++h) {
            int o = h * 8;
            // Bitonic reverse-merge 4+4 (1 cross-128b vpermd + 2 vpshufd!)
            l3.push_back({o + 0, o + 7}); l3.push_back({o + 1, o + 6});
            l3.push_back({o + 2, o + 5}); l3.push_back({o + 3, o + 4});
            l4.push_back({o + 0, o + 2}); l4.push_back({o + 1, o + 3});
            l4.push_back({o + 4, o + 6}); l4.push_back({o + 5, o + 7});
            l5.push_back({o + 0, o + 1}); l5.push_back({o + 2, o + 3});
            l5.push_back({o + 4, o + 5}); l5.push_back({o + 6, o + 7});
        }
        pre_layers.push_back(l3); pre_kinds.push_back("vpermd_both");
        pre_layers.push_back(l4); pre_kinds.push_back("vpshufd_both");
        pre_layers.push_back(l5); pre_kinds.push_back("vpshufd_both");
    }

    Sat sat(timeout_sec * 1000LL);
    std::vector<std::vector<std::vector<int>>> g(D, std::vector<std::vector<int>>(N, std::vector<int>(N, 0)));
    std::vector<std::vector<int>> idle(D, std::vector<int>(N, 0));

    for (int l = 0; l < D; ++l) {
        char c = sched[l];
        std::vector<int> intra_sel;
        if (c == 'I') {
            intra_sel.resize(9);
            for (int k = 0; k < 9; ++k) intra_sel[k] = sat.new_var();
            sat.encode_exactly_one(intra_sel);
        }
        for (int i = 0; i < N; ++i) {
            for (int j = 0; j < N; ++j) {
                if (i == j) continue;
                bool ok = false;
                if (c == 'X') ok = true;
                else if (c == 'V') ok = ((i ^ 16) == j);
                else if (c == 'I') ok = (i / 4 == j / 4);
                else if (c == 'C') ok = (i / 16 == j / 16);
                if (ok) g[l][i][j] = sat.new_var();
            }
        }
        for (int w = 0; w < N; ++w) {
            idle[l][w] = sat.new_var();
            std::vector<int> inc = {idle[l][w]};
            for (int o = 0; o < N; ++o) if (g[l][w][o]) {
                inc.push_back(g[l][w][o]);
                inc.push_back(g[l][o][w]);
            }
            sat.encode_exactly_one(inc);
        }
        if (c == 'I') {
            for (int ki = 0; ki < 9; ++ki) {
                int sv = intra_sel[ki];
                for (int i = 0; i < N; ++i) {
                    int blk = i / 4, off = i % 4;
                    int partner = blk * 4 + VPSHUFD_INVS[ki][off];
                    for (int j = blk * 4; j < blk * 4 + 4; ++j)
                        if (i != j && j != partner) sat.add_clause({-sv, -g[l][i][j]});
                    if (partner == i) sat.add_clause({-sv, idle[l][i]});
                }
            }
        }
    }

    auto apply_pre = [&](uint64_t x) -> uint64_t {
        uint64_t y = x;
        for (const auto &ly : pre_layers)
            for (auto [lo, hi] : ly)
                if (((y >> lo) & 1ULL) > ((y >> hi) & 1ULL)) y ^= (1ULL << lo) | (1ULL << hi);
        return y;
    };

    auto add_example = [&](uint64_t x_orig) {
        uint64_t x = apply_pre(x_orig);
        std::vector<FLit> cur(N);
        for (int w = 0; w < N; ++w) cur[w] = ((x >> w) & 1ULL) ? FLit::True() : FLit::False();
        for (int l = 0; l < D; ++l) {
            std::vector<FLit> nxt(N);
            for (int w = 0; w < N; ++w) nxt[w] = FLit::Lit(sat.new_var());
            for (int w = 0; w < N; ++w) {
                sat.encode_imp_eq(FLit::Lit(idle[l][w]), nxt[w], cur[w]);
                for (int o = 0; o < N; ++o) if (g[l][w][o]) {
                    sat.encode_imp_and(FLit::Lit(g[l][w][o]), nxt[w], cur[w], cur[o]);
                    sat.encode_imp_or(FLit::Lit(g[l][o][w]), nxt[w], cur[w], cur[o]);
                }
            }
            cur.swap(nxt);
        }
        task.encode_postcond(N, sat, x_orig, cur);
    };

    std::vector<uint64_t> seeds;
    uint64_t rng = 0xfeedface87654321ULL;
    for (int s = 0; s < 36; ++s) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        uint64_t x = rng & 0xFFFFFFFFULL;
        if (x != 0 && x != 0xFFFFFFFFULL) seeds.push_back(x);
    }
    for (int b = 0; b < 8; ++b) seeds.push_back(0xFULL << (b * 4));
    for (int h = 0; h < 4; ++h) seeds.push_back(0xFFULL << (h * 8));
    seeds.push_back(0x0000FFFFULL); seeds.push_back(0xFFFF0000ULL);
    std::sort(seeds.begin(), seeds.end());
    seeds.erase(std::unique(seeds.begin(), seeds.end()), seeds.end());
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[avx512_2x16_sched %s pre=%d %s] TIMEOUT (%.2fs, %d iters, %d ex)\n",
                    task.label().c_str(), pre_mode, sched.c_str(), elapsed_ms / 1000.0, iters, total_ex);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[avx512_2x16_sched %s pre=%d %s] PROVEN UNSAT in %.2fs (%d iters, %d ex)\n",
                    task.label().c_str(), pre_mode, sched.c_str(), sec, iters, total_ex);
            return false;
        }
        if (res != 10) return false;

        std::vector<std::vector<std::pair<int, int>>> full_layers = pre_layers;
        std::vector<std::string> full_kinds = pre_kinds;
        std::vector<std::pair<int, int>> flat;
        for (const auto &ly : pre_layers) for (auto ce : ly) flat.push_back(ce);
        for (int l = 0; l < D; ++l) {
            std::vector<std::pair<int, int>> ly;
            for (int i = 0; i < N; ++i)
                for (int j = 0; j < N; ++j)
                    if (g[l][i][j] && sat.val(g[l][i][j])) { ly.push_back({i, j}); flat.push_back({i, j}); }
            full_layers.push_back(ly);
            if (sched[l] == 'V') full_kinds.push_back("vert_minmax");
            else if (sched[l] == 'I') full_kinds.push_back("vpshufd_both");
            else if (sched[l] == 'C') full_kinds.push_back("vpermd_both");
            else full_kinds.push_back("vpermt2d");
        }

        auto cex = verify_ces_fast(N, task, flat, 0, 16);
        if (cex.empty()) {
            uint64_t dummy = 0;
            bool ok_t = verify_ces_tseitin(N, task, flat, 0, dummy);
            assert(ok_t);
            int n_x = 0, n_c = 0, n_i = 0, n_v = 0;
            for (const auto &k : full_kinds) {
                if (k == "vpermt2d") ++n_x;
                else if (k == "vpermd_both") ++n_c;
                else if (k == "vpshufd_both") ++n_i;
                else if (k == "vert_minmax") ++n_v;
            }
            fprintf(stderr,
                    "[avx512_2x16_sched %s D=%zu] VERIFIED 2^32 UNSAT! vpermt2d=%d vpermd_both=%d vpshufd=%d vert=%d CEs=%zu (%.2fs, %d iters)\n",
                    task.label().c_str(), full_layers.size(), n_x, n_c, n_i, n_v, flat.size(), sec, iters);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"avx512-2x16-vpermt2d\",\n";
                f << "  \"isa\": \"AVX-512\",\n";
                f << "  \"lanes\": 16,\n";
                f << "  \"regs\": 2,\n";
                f << "  \"n\": 32,\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"depth\": " << full_layers.size() << ",\n";
                f << "  \"vpermt2d_rounds\": " << n_x << ",\n";
                f << "  \"vpermd_both_rounds\": " << n_c << ",\n";
                f << "  \"vpshufd_rounds\": " << n_i << ",\n";
                f << "  \"vert_zero_shfl_rounds\": " << n_v << ",\n";
                f << "  \"blends\": 0,\n";
                f << "  \"ces\": " << flat.size() << ",\n";
                f << "  \"verified\": \"cadical_tseitin_unsat_2_32\",\n";
                f << "  \"layers\": [\n";
                for (size_t l = 0; l < full_layers.size(); ++l) {
                    f << "    {\"layer\": " << l << ", \"kind\": \"" << full_kinds[l] << "\", \"ces\": [";
                    for (size_t idx = 0; idx < full_layers[l].size(); ++idx) {
                        f << "[" << full_layers[l][idx].first << "," << full_layers[l][idx].second << "]"
                          << (idx + 1 < full_layers[l].size() ? "," : "");
                    }
                    f << "]}" << (l + 1 < full_layers.size() ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : cex) add_example(x);
        total_ex += (int)cex.size();
    }
}

// ============================================================================
// FAST POOL-BASED AVX-512 1x16 (`vpshufd` + `vshufi32x4` + `vpermd` + masked {k})
// AND AVX-512 2x16 (`vpermt2d` 32->16 Universal Crossbar + `vpshufd` + `vert`)
// 100x faster CNF than full-matching g[l][i][j] while still 100% hardware-exact!
// ============================================================================
struct InvLayer {
    std::string kind; // "vpshufd", "vshufi32x4", "vpermd", "vert_minmax", "vpermt2d"
    bool is_cross;
    std::vector<int> perm; // involution: perm[perm[i]] == i
};

static std::vector<InvLayer> build_avx512_1x16_pool() {
    std::vector<InvLayer> pool;
    auto add = [&](const std::string &kind, bool is_cross, std::vector<int> p) {
        for (int i = 0; i < 16; ++i) assert(p[p[i]] == i);
        for (const auto &e : pool) if (e.perm == p) return;
        pool.push_back({kind, is_cross, std::move(p)});
    };
    // 1. All 9 intra-128b vpshufd involutions (1c latency, 0 cross-128b!)
    for (int k = 0; k < 9; ++k) {
        std::vector<int> p(16);
        for (int b = 0; b < 4; ++b)
            for (int o = 0; o < 4; ++o)
                p[b * 4 + o] = b * 4 + VPSHUFD_INVS[k][o];
        add("vpshufd", false, p);
    }
    // 2. All 9 vshufi32x4 block-level involutions (3c, 0 index reg!)
    for (int k = 0; k < 9; ++k) {
        std::vector<int> p(16);
        for (int b = 0; b < 4; ++b)
            for (int o = 0; o < 4; ++o)
                p[b * 4 + o] = VPSHUFD_INVS[k][b] * 4 + o;
        add("vshufi32x4", true, p);
    }
    // 3. All cross-128b XOR involutions i^m (m = 4..15)
    for (int m = 4; m < 16; ++m) {
        std::vector<int> p(16);
        for (int i = 0; i < 16; ++i) p[i] = i ^ m;
        add(is_vshufi32x4_perm(16, p) ? "vshufi32x4" : "vpermd", true, p);
    }
    // 4. Half-reversals & Bitonic/Batcher/Green/Van-Voorhis cross-128b involutions!
    // Block-pair mirror swaps: for any block involution k, reverse inside swapped blocks!
    for (int k = 0; k < 9; ++k) {
        std::vector<int> p(16);
        for (int b = 0; b < 4; ++b) {
            int tb = VPSHUFD_INVS[k][b];
            for (int o = 0; o < 4; ++o)
                p[b * 4 + o] = (tb == b) ? (b * 4 + o) : (tb * 4 + (3 - o));
        }
        add("vpermd", true, p);
    }
    // Half-reverse on 8-blocks: (0..7 rev, 8..15 rev), and global reverse (0..15 rev)
    {
        std::vector<int> p(16);
        for (int i = 0; i < 16; ++i) p[i] = 15 - i;
        add("vpermd", true, p);
    }
    {
        std::vector<int> p(16);
        for (int i = 0; i < 8; ++i) { p[i] = 7 - i; p[8 + i] = 15 - i; }
        add("vpermd", true, p);
    }
    // Middle-half swaps: (4..7 <-> 8..11) mirrored & straight, (2..7 <-> 8..13), odd-even cross boundaries!
    {
        // Adjacent-block odd-even boundary swaps: (3,4),(7,8),(11,12), and stride-2/3/4/5/6/7!
        for (int d : {1, 2, 3, 5, 6, 7, 9, 10, 11}) {
            std::vector<int> p(16);
            std::iota(p.begin(), p.end(), 0);
            for (int i = 0; i + d < 16; ++i) {
                if (p[i] == i && p[i + d] == i + d) { p[i] = i + d; p[i + d] = i; }
            }
            add("vpermd", true, p);
            // Shifted odd-even
            std::iota(p.begin(), p.end(), 0);
            for (int i = 1; i + d < 16; ++i) {
                if (p[i] == i && p[i + d] == i + d) { p[i] = i + d; p[i + d] = i; }
            }
            add("vpermd", true, p);
        }
    }
    // Batcher Odd-Even Merge(8,8) cross layers + Green Sort(16) exact cross layers!
    {
        // Batcher OEMS(16) specific layers:
        // dist 4 on odd indices: (2,6),(3,7),(10,14),(11,15) and (4,8),(5,9),(6,10),(7,11)
        auto mk = [](std::initializer_list<std::pair<int,int>> pairs) {
            std::vector<int> p(16); std::iota(p.begin(), p.end(), 0);
            for (auto [a, b] : pairs) { p[a] = b; p[b] = a; }
            return p;
        };
        add("vpermd", true, mk({{4,8},{5,9},{6,10},{7,11}}));
        add("vpermd", true, mk({{2,4},{3,5},{6,8},{7,9},{10,12},{11,13}}));
        add("vpermd", true, mk({{1,2},{3,4},{5,6},{7,8},{9,10},{11,12},{13,14}}));
        add("vpermd", true, mk({{2,8},{3,9},{4,10},{5,11},{6,12},{7,13}}));
        add("vpermd", true, mk({{1,4},{3,6},{5,8},{7,10},{9,12},{11,14}}));
        add("vpermd", true, mk({{2,5},{3,6},{4,7},{8,11},{9,12},{10,13}}));
        add("vpermd", true, mk({{1,8},{2,4},{3,12},{5,10},{6,9},{7,14}})); // Green L4-style
        add("vpermd", true, mk({{3,12},{5,10},{6,9},{7,11},{4,8}}));
        add("vpermd", true, mk({{1,2},{3,5},{4,8},{6,9},{7,13},{10,12},{14,15}}));
        add("vpermd", true, mk({{2,4},{3,8},{5,6},{7,12},{9,10},{11,13}}));
        add("vpermd", true, mk({{3,4},{5,8},{6,7},{9,10},{11,12}}));
        add("vpermd", true, mk({{2,3},{4,5},{6,8},{7,9},{10,11},{12,13}}));
        add("vpermd", true, mk({{3,6},{4,9},{5,10},{7,11},{8,12}}));
        add("vpermd", true, mk({{0,5},{1,4},{2,7},{3,6},{8,13},{9,12},{10,15},{11,14}}));
        add("vpermd", true, mk({{0,6},{1,7},{2,4},{3,5},{8,14},{9,15},{10,12},{11,13}}));
        add("vpermd", true, mk({{0,9},{1,8},{2,11},{3,10},{4,13},{5,12},{6,15},{7,14}}));
        add("vpermd", true, mk({{0,10},{1,11},{2,8},{3,9},{4,14},{5,15},{6,12},{7,13}}));
        add("vpermd", true, mk({{0,12},{1,13},{2,14},{3,15},{4,8},{5,9},{6,10},{7,11}}));
        add("vpermd", true, mk({{0,15},{1,14},{2,13},{3,12},{4,11},{5,10},{6,9},{7,8}}));
        // 4x4 transpose involution: swap (r,c) <-> (c,r) for r != c!
        add("vpermd", true, mk({{1,4},{2,8},{3,12},{6,9},{7,13},{11,14}}));
        // Anti-transpose: swap (r,c) <-> (3-c, 3-r)
        add("vpermd", true, mk({{0,15},{1,11},{2,7},{4,14},{5,10},{8,13}}));
    }
    return pool;
}

static bool run_avx512_1reg_pool(
    Task task,
    int depth,
    int max_cross,
    bool pre_sort4,
    int timeout_sec,
    const std::string &out_path
) {
    constexpr int N = 16;
    auto pool = build_avx512_1x16_pool();
    const int M = (int)pool.size();
    auto t0 = Clock::now();
    fprintf(stderr, "[avx512_1reg_pool] N=16 task=%s D=%d(+%d) max_cross=%d pool=%d\n",
            task.label().c_str(), depth, pre_sort4 ? 3 : 0, max_cross, M);

    std::vector<std::vector<std::pair<int, int>>> pre_layers;
    if (pre_sort4) {
        std::vector<std::pair<int, int>> l0, l1, l2;
        for (int b = 0; b < 4; ++b) {
            int o = b * 4;
            l0.push_back({o + 0, o + 2}); l0.push_back({o + 1, o + 3});
            l1.push_back({o + 0, o + 1}); l1.push_back({o + 2, o + 3});
            l2.push_back({o + 1, o + 2});
        }
        pre_layers = {l0, l1, l2};
    }

    Sat sat(timeout_sec * 1000LL);
    // Per layer l:
    //   sel[l][m]: picks involution m from pool
    //   active[l][w]: whether pair (w, partner) is active (allows turning off unneeded pairs via {k}!)
    //   dir[l][w]: 0 -> w gets min, 1 -> w gets max (enforced opposite on partner: dir[w] != dir[partner]!)
    std::vector<std::vector<int>> sel(depth, std::vector<int>(M));
    std::vector<std::vector<int>> dir(depth, std::vector<int>(N));
    std::vector<std::vector<int>> act(depth, std::vector<int>(N));
    std::vector<int> is_cross(depth);

    for (int l = 0; l < depth; ++l) {
        is_cross[l] = sat.new_var();
        for (int m = 0; m < M; ++m) {
            sel[l][m] = sat.new_var();
            sat.add_clause({-sel[l][m], pool[m].is_cross ? is_cross[l] : -is_cross[l]});
        }
        sat.encode_exactly_one(sel[l]);
        for (int w = 0; w < N; ++w) {
            dir[l][w] = sat.new_var();
            act[l][w] = sat.new_var();
        }
        for (int m = 0; m < M; ++m) {
            int sv = sel[l][m];
            for (int w = 0; w < N; ++w) {
                int p = pool[m].perm[w];
                if (p == w) {
                    sat.add_clause({-sv, -act[l][w]});
                } else if (w < p) {
                    // act[w] == act[p] and dir[w] != dir[p]
                    sat.add_clause({-sv, -act[l][w], act[l][p]});
                    sat.add_clause({-sv, act[l][w], -act[l][p]});
                    sat.add_clause({-sv, dir[l][w], dir[l][p]});
                    sat.add_clause({-sv, -dir[l][w], -dir[l][p]});
                }
            }
        }
    }
    sat.encode_at_most_k(is_cross, max_cross);

    auto apply_pre = [&](uint64_t x) -> uint64_t {
        uint64_t y = x;
        for (const auto &ly : pre_layers)
            for (auto [lo, hi] : ly)
                if (((y >> lo) & 1ULL) > ((y >> hi) & 1ULL)) y ^= (1ULL << lo) | (1ULL << hi);
        return y;
    };

    // Precompute for each wire w the set of distinct partners p across the pool (huge CNF savings!)
    std::vector<std::vector<std::pair<int, std::vector<int>>>> wire_partners(N);
    for (int w = 0; w < N; ++w) {
        std::vector<std::vector<int>> by_p(N);
        for (int m = 0; m < M; ++m) by_p[pool[m].perm[w]].push_back(m);
        for (int p = 0; p < N; ++p)
            if (!by_p[p].empty()) wire_partners[w].push_back({p, std::move(by_p[p])});
    }

    auto add_example = [&](uint64_t x_orig) {
        uint64_t x = apply_pre(x_orig);
        std::vector<FLit> cur(N);
        for (int w = 0; w < N; ++w) cur[w] = ((x >> w) & 1ULL) ? FLit::True() : FLit::False();
        for (int l = 0; l < depth; ++l) {
            // 1. Partner value pv[w] = cur[perm[w]]
            std::vector<FLit> pv(N);
            for (int w = 0; w < N; ++w) {
                pv[w] = FLit::Lit(sat.new_var());
                for (const auto &[p, ms] : wire_partners[w]) {
                    for (int m : ms) sat.encode_imp_eq(FLit::Lit(sel[l][m]), pv[w], cur[p]);
                }
            }
            // 2. Output nxt[w] = act[w] ? (dir[w] ? cur[w]|pv[w] : cur[w]&pv[w]) : cur[w]
            std::vector<FLit> nxt(N);
            for (int w = 0; w < N; ++w) {
                FLit a = cur[w], b = pv[w];
                FLit lo = sat.mk_and(a, b);
                FLit hi = sat.mk_or(a, b);
                FLit nv = FLit::Lit(sat.new_var());
                FLit av = FLit::Lit(act[l][w]);
                FLit dv = FLit::Lit(dir[l][w]);
                // !act -> nv == a
                sat.add_fclause({av, nv.neg(), a});
                sat.add_fclause({av, nv, a.neg()});
                // act && !dir -> nv == lo
                sat.add_fclause({av.neg(), dv, nv.neg(), lo});
                sat.add_fclause({av.neg(), dv, nv, lo.neg()});
                // act && dir -> nv == hi
                sat.add_fclause({av.neg(), dv.neg(), nv.neg(), hi});
                sat.add_fclause({av.neg(), dv.neg(), nv, hi.neg()});
                nxt[w] = nv;
            }
            cur.swap(nxt);
        }
        task.encode_postcond(N, sat, x_orig, cur);
    };

    std::vector<uint64_t> all_states;
    if (pre_sort4) {
        static constexpr uint64_t S4[5] = {0x0, 0x8, 0xC, 0xE, 0xF};
        for (int a = 0; a < 5; ++a)
            for (int b = 0; b < 5; ++b)
                for (int c = 0; c < 5; ++c)
                    for (int d = 0; d < 5; ++d) {
                        uint64_t x = S4[a] | (S4[b] << 4) | (S4[c] << 8) | (S4[d] << 12);
                        if (x != 0 && x != 0xFFFFULL) all_states.push_back(x);
                    }
    }
    std::vector<uint64_t> seeds;
    uint64_t rng = 0x13572468ace0bdf1ULL;
    if (pre_sort4) {
        for (int i = 0; i < 48; ++i) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            seeds.push_back(all_states[rng % all_states.size()]);
        }
        seeds.push_back(0x000F); seeds.push_back(0x00F0); seeds.push_back(0x0F00); seeds.push_back(0xF000);
        seeds.push_back(0x00FF); seeds.push_back(0xFF00); seeds.push_back(0x0F0F); seeds.push_back(0xF0F0);
    } else {
        for (int i = 0; i < 48; ++i) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            uint64_t x = rng & 0xFFFFULL;
            if (x != 0 && x != 0xFFFFULL) seeds.push_back(x);
        }
        seeds.push_back(0x000F); seeds.push_back(0x00F0); seeds.push_back(0x0F00); seeds.push_back(0xF000);
    }
    std::sort(seeds.begin(), seeds.end());
    seeds.erase(std::unique(seeds.begin(), seeds.end()), seeds.end());
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[avx512_1reg_pool %s D=%d C<=%d] TIMEOUT (%.2fs, %d iters, %d ex)\n",
                    task.label().c_str(), depth + (pre_sort4 ? 3 : 0), max_cross, elapsed_ms / 1000.0, iters, total_ex);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[avx512_1reg_pool %s D=%d C<=%d] POOL-UNSAT in %.2fs (%d iters, %d ex)\n",
                    task.label().c_str(), depth + (pre_sort4 ? 3 : 0), max_cross, sec, iters, total_ex);
            return false;
        }
        if (res != 10) return false;

        std::vector<std::vector<std::pair<int, int>>> full_layers = pre_layers;
        std::vector<bool> full_cross(pre_layers.size(), false);
        std::vector<std::string> full_kinds(pre_layers.size(), "vpshufd");
        std::vector<std::pair<int, int>> flat;
        for (const auto &ly : pre_layers) for (auto ce : ly) flat.push_back(ce);
        for (int l = 0; l < depth; ++l) {
            int chosen = 0;
            for (int m = 0; m < M; ++m) if (sat.val(sel[l][m])) { chosen = m; break; }
            std::vector<std::pair<int, int>> ly;
            for (int w = 0; w < N; ++w) {
                int p = pool[chosen].perm[w];
                if (w < p && sat.val(act[l][w])) {
                    if (sat.val(dir[l][w])) { ly.push_back({p, w}); flat.push_back({p, w}); }
                    else { ly.push_back({w, p}); flat.push_back({w, p}); }
                }
            }
            full_layers.push_back(ly);
            full_cross.push_back(pool[chosen].is_cross);
            full_kinds.push_back(pool[chosen].kind);
        }

        std::vector<uint64_t> cex;
        if (pre_sort4) {
            for (uint64_t x : all_states) {
                uint64_t y = x;
                for (size_t li = pre_layers.size(); li < full_layers.size(); ++li)
                    for (auto [lo, hi] : full_layers[li])
                        if (((y >> lo) & 1ULL) > ((y >> hi) & 1ULL)) y ^= (1ULL << lo) | (1ULL << hi);
                if (!task.check_output(N, x, y)) {
                    cex.push_back(x);
                    if (cex.size() >= 16) break;
                }
            }
        } else {
            cex = verify_ces_fast(N, task, flat, 0, 16);
        }

        if (cex.empty()) {
            assert(verify_ces_fast(N, task, flat, 0, 1).empty());
            int tot_D = (int)full_layers.size();
            int n_cross = 0;
            for (bool c : full_cross) if (c) ++n_cross;
            std::vector<bool> live(N, false);
            if (task.kind == TaskKind::Sort) std::fill(live.begin(), live.end(), true);
            else if (task.kind == TaskKind::TopK || task.kind == TaskKind::SortedTopK)
                for (int i = 0; i < task.k; ++i) live[i] = true;
            else if (task.kind == TaskKind::Median) { live[7] = true; live[8] = true; }
            std::vector<uint16_t> mask_lo(tot_D, 0), mask_hi(tot_D, 0);
            int half_layers = 0;
            for (int l = tot_D - 1; l >= 0; --l) {
                uint16_t mlo = 0, mhi = 0;
                for (auto [lo, hi] : full_layers[l]) {
                    if (live[lo]) mlo |= (uint16_t)(1u << lo);
                    if (live[hi]) mhi |= (uint16_t)(1u << hi);
                }
                mask_lo[l] = mlo; mask_hi[l] = mhi;
                if (mlo == 0 || mhi == 0) ++half_layers;
                for (auto [lo, hi] : full_layers[l])
                    if (live[lo] || live[hi]) { live[lo] = true; live[hi] = true; }
            }
            fprintf(stderr,
                    "[avx512_1reg_pool %s D=%d] VERIFIED 2^16! cross=%d intra=%d CEs=%zu masked_half=%d (%.2fs, %d iters)\n",
                    task.label().c_str(), tot_D, n_cross, tot_D - n_cross, flat.size(), half_layers, sec, iters);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"avx512-1reg-masked\",\n";
                f << "  \"isa\": \"AVX-512\",\n";
                f << "  \"lanes\": 16,\n";
                f << "  \"n\": 16,\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"depth\": " << tot_D << ",\n";
                f << "  \"cross_128b\": " << n_cross << ",\n";
                f << "  \"intra_vpshufd\": " << (tot_D - n_cross) << ",\n";
                f << "  \"blends\": 0,\n";
                f << "  \"masked_half_layers\": " << half_layers << ",\n";
                f << "  \"ces\": " << flat.size() << ",\n";
                f << "  \"verified\": \"exhaustive_2_16\",\n";
                f << "  \"layers\": [\n";
                for (int l = 0; l < tot_D; ++l) {
                    std::vector<int> perm(N);
                    std::iota(perm.begin(), perm.end(), 0);
                    for (auto [lo, hi] : full_layers[l]) { perm[lo] = hi; perm[hi] = lo; }
                    std::string kind = !full_cross[l] ? "vpshufd" : (is_vshufi32x4_perm(N, perm) ? "vshufi32x4" : "vpermd");
                    f << "    {\"layer\": " << l << ", \"kind\": \"" << kind << "\", \"perm\": [";
                    for (int i = 0; i < N; ++i) f << perm[i] << (i + 1 < N ? "," : "");
                    f << "], \"k_min\": \"0x" << std::hex << mask_lo[l]
                      << "\", \"k_max\": \"0x" << mask_hi[l] << std::dec << "\", \"ces\": [";
                    for (size_t idx = 0; idx < full_layers[l].size(); ++idx) {
                        f << "[" << full_layers[l][idx].first << "," << full_layers[l][idx].second << "]"
                          << (idx + 1 < full_layers[l].size() ? "," : "");
                    }
                    f << "]}" << (l + 1 < tot_D ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : cex) add_example(x);
        total_ex += (int)cex.size();
    }
}

// ============================================================================
// FAST POOL-BASED AVX-512 2x16 (`vpermt2d` 32->16 Universal Crossbar + `vpshufd` + `vert`)
// ============================================================================
static std::vector<InvLayer> build_avx512_2x16_pool() {
    std::vector<InvLayer> pool;
    auto add = [&](const std::string &kind, bool is_cross, std::vector<int> p) {
        for (int i = 0; i < 32; ++i) assert(p[p[i]] == i);
        for (const auto &e : pool) if (e.perm == p) return;
        pool.push_back({kind, is_cross, std::move(p)});
    };
    // 0. Free vertical vpminsd/vpmaxsd between r0 and r1 (0 shuffles, 0 blends!)
    {
        std::vector<int> p(32);
        for (int i = 0; i < 32; ++i) p[i] = i ^ 16;
        add("vert_minmax", false, p);
    }
    // 1. All 9 intra-128b vpshufd_both (1c latency, 0 cross-128b!)
    for (int k = 0; k < 9; ++k) {
        std::vector<int> p(32);
        for (int b = 0; b < 8; ++b)
            for (int o = 0; o < 4; ++o)
                p[b * 4 + o] = b * 4 + VPSHUFD_INVS[k][o];
        add("vpshufd_both", false, p);
    }
    // 2. All 32-lane XOR involutions i^m (m = 4..31)
    for (int m = 4; m < 32; ++m) {
        if (m == 16) continue;
        std::vector<int> p(32);
        for (int i = 0; i < 32; ++i) p[i] = i ^ m;
        // Same-reg if m < 16 (vpermd_both/vshufi32x4), cross-reg if m >= 16 (vpermt2d!)
        add(m < 16 ? "vpermd_both" : "vpermt2d", true, p);
    }
    // 3. Reversals & Bitonic / Half-cleaner / Odd-Even / Cross-register vpermt2d involutions!
    {
        std::vector<int> p(32);
        for (int i = 0; i < 32; ++i) p[i] = 31 - i;
        add("vpermt2d", true, p);
        for (int i = 0; i < 16; ++i) { p[i] = 15 - i; p[16 + i] = 31 - i; }
        add("vpermd_both", true, p);
        for (int h = 0; h < 4; ++h)
            for (int i = 0; i < 8; ++i) p[h * 8 + i] = h * 8 + (7 - i);
        add("vpermd_both", true, p);
        // Cross-reg reversed 8-blocks: (0..7 <-> 16..23 rev), (8..15 <-> 24..31 rev)
        for (int i = 0; i < 8; ++i) {
            p[i] = 23 - i; p[23 - i] = i;
            p[8 + i] = 31 - i; p[31 - i] = 8 + i;
        }
        add("vpermt2d", true, p);
        // Cross-reg reversed 4-blocks: (b*4+o <-> (b^4)*4 + (3-o))
        for (int b = 0; b < 8; ++b)
            for (int o = 0; o < 4; ++o) p[b * 4 + o] = (b ^ 4) * 4 + (3 - o);
        add("vpermt2d", true, p);
        // Middle swaps (8..15 <-> 16..23) straight & reversed
        std::iota(p.begin(), p.end(), 0);
        for (int i = 0; i < 8; ++i) { p[8 + i] = 16 + i; p[16 + i] = 8 + i; }
        add("vpermt2d", true, p);
        std::iota(p.begin(), p.end(), 0);
        for (int i = 0; i < 8; ++i) { p[8 + i] = 23 - i; p[23 - i] = 8 + i; }
        add("vpermt2d", true, p);
        // Stride-4 / stride-8 / stride-12 / odd-even cross-register swaps
        for (int d : {4, 8, 12, 6, 10, 2, 1}) {
            std::iota(p.begin(), p.end(), 0);
            for (int i = 0; i + d < 32; ++i)
                if (p[i] == i && p[i + d] == i + d) { p[i] = i + d; p[i + d] = i; }
            bool cr = false;
            for (int i = 0; i < 16; ++i) if (p[i] >= 16) cr = true;
            add(cr ? "vpermt2d" : "vpermd_both", true, p);
            std::iota(p.begin(), p.end(), 0);
            for (int i = d / 2; i + d < 32; ++i)
                if (p[i] == i && p[i + d] == i + d) { p[i] = i + d; p[i + d] = i; }
            cr = false;
            for (int i = 0; i < 16; ++i) if (p[i] >= 16) cr = true;
            add(cr ? "vpermt2d" : "vpermd_both", true, p);
        }
    }
    return pool;
}

static bool run_avx512_2reg_pool(
    Task task,
    int depth,
    int max_cross,
    int pre_mode, // 0=none, 1=pre_sort4 (3 vpshufd), 2=pre_sort8 (5 vpshufd + 1 vpermd_both)
    int timeout_sec,
    const std::string &out_path
) {
    constexpr int N = 32;
    auto pool = build_avx512_2x16_pool();
    const int M = (int)pool.size();
    auto t0 = Clock::now();
    fprintf(stderr, "[avx512_2x16_pool] N=32 task=%s D=%d pre=%d max_cross=%d pool=%d\n",
            task.label().c_str(), depth, pre_mode, max_cross, M);

    std::vector<std::vector<std::pair<int, int>>> pre_layers;
    std::vector<std::string> pre_kinds;
    if (pre_mode >= 1) {
        std::vector<std::pair<int, int>> l0, l1, l2;
        for (int b = 0; b < 8; ++b) {
            int o = b * 4;
            l0.push_back({o + 0, o + 2}); l0.push_back({o + 1, o + 3});
            l1.push_back({o + 0, o + 1}); l1.push_back({o + 2, o + 3});
            l2.push_back({o + 1, o + 2});
        }
        pre_layers = {l0, l1, l2};
        pre_kinds = {"vpshufd_both", "vpshufd_both", "vpshufd_both"};
    }
    if (pre_mode == 2) {
        std::vector<std::pair<int, int>> l3, l4, l5;
        for (int h = 0; h < 4; ++h) {
            int o = h * 8;
            l3.push_back({o + 0, o + 7}); l3.push_back({o + 1, o + 6});
            l3.push_back({o + 2, o + 5}); l3.push_back({o + 3, o + 4});
            l4.push_back({o + 0, o + 2}); l4.push_back({o + 1, o + 3});
            l4.push_back({o + 4, o + 6}); l4.push_back({o + 5, o + 7});
            l5.push_back({o + 0, o + 1}); l5.push_back({o + 2, o + 3});
            l5.push_back({o + 4, o + 5}); l5.push_back({o + 6, o + 7});
        }
        pre_layers.push_back(l3); pre_kinds.push_back("vpermd_both");
        pre_layers.push_back(l4); pre_kinds.push_back("vpshufd_both");
        pre_layers.push_back(l5); pre_kinds.push_back("vpshufd_both");
    }

    Sat sat(timeout_sec * 1000LL);
    std::vector<std::vector<int>> sel(depth, std::vector<int>(M));
    std::vector<std::vector<int>> dir(depth, std::vector<int>(N));
    std::vector<std::vector<int>> act(depth, std::vector<int>(N));
    std::vector<int> is_cross(depth);

    for (int l = 0; l < depth; ++l) {
        is_cross[l] = sat.new_var();
        for (int m = 0; m < M; ++m) {
            sel[l][m] = sat.new_var();
            sat.add_clause({-sel[l][m], pool[m].is_cross ? is_cross[l] : -is_cross[l]});
        }
        sat.encode_exactly_one(sel[l]);
        for (int w = 0; w < N; ++w) { dir[l][w] = sat.new_var(); act[l][w] = sat.new_var(); }
        for (int m = 0; m < M; ++m) {
            int sv = sel[l][m];
            for (int w = 0; w < N; ++w) {
                int p = pool[m].perm[w];
                if (p == w) sat.add_clause({-sv, -act[l][w]});
                else if (w < p) {
                    sat.add_clause({-sv, -act[l][w], act[l][p]});
                    sat.add_clause({-sv, act[l][w], -act[l][p]});
                    sat.add_clause({-sv, dir[l][w], dir[l][p]});
                    sat.add_clause({-sv, -dir[l][w], -dir[l][p]});
                }
            }
        }
    }
    sat.encode_at_most_k(is_cross, max_cross);

    auto apply_pre = [&](uint64_t x) -> uint64_t {
        uint64_t y = x;
        for (const auto &ly : pre_layers)
            for (auto [lo, hi] : ly)
                if (((y >> lo) & 1ULL) > ((y >> hi) & 1ULL)) y ^= (1ULL << lo) | (1ULL << hi);
        return y;
    };

    std::vector<std::vector<std::pair<int, std::vector<int>>>> wire_partners(N);
    for (int w = 0; w < N; ++w) {
        std::vector<std::vector<int>> by_p(N);
        for (int m = 0; m < M; ++m) by_p[pool[m].perm[w]].push_back(m);
        for (int p = 0; p < N; ++p)
            if (!by_p[p].empty()) wire_partners[w].push_back({p, std::move(by_p[p])});
    }

    auto add_example = [&](uint64_t x_orig) {
        uint64_t x = apply_pre(x_orig);
        std::vector<FLit> cur(N);
        for (int w = 0; w < N; ++w) cur[w] = ((x >> w) & 1ULL) ? FLit::True() : FLit::False();
        for (int l = 0; l < depth; ++l) {
            std::vector<FLit> pv(N);
            for (int w = 0; w < N; ++w) {
                pv[w] = FLit::Lit(sat.new_var());
                for (const auto &[p, ms] : wire_partners[w])
                    for (int m : ms) sat.encode_imp_eq(FLit::Lit(sel[l][m]), pv[w], cur[p]);
            }
            std::vector<FLit> nxt(N);
            for (int w = 0; w < N; ++w) {
                FLit a = cur[w], b = pv[w];
                FLit lo = sat.mk_and(a, b);
                FLit hi = sat.mk_or(a, b);
                FLit nv = FLit::Lit(sat.new_var());
                FLit av = FLit::Lit(act[l][w]);
                FLit dv = FLit::Lit(dir[l][w]);
                sat.add_fclause({av, nv.neg(), a});
                sat.add_fclause({av, nv, a.neg()});
                sat.add_fclause({av.neg(), dv, nv.neg(), lo});
                sat.add_fclause({av.neg(), dv, nv, lo.neg()});
                sat.add_fclause({av.neg(), dv.neg(), nv.neg(), hi});
                sat.add_fclause({av.neg(), dv.neg(), nv, hi.neg()});
                nxt[w] = nv;
            }
            cur.swap(nxt);
        }
        task.encode_postcond(N, sat, x_orig, cur);
    };

    std::vector<uint64_t> seeds;
    uint64_t rng = 0xfeedface98765432ULL;
    for (int s = 0; s < 40; ++s) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        uint64_t x = rng & 0xFFFFFFFFULL;
        if (x != 0 && x != 0xFFFFFFFFULL) seeds.push_back(x);
    }
    for (int b = 0; b < 8; ++b) seeds.push_back(0xFULL << (b * 4));
    for (int h = 0; h < 4; ++h) seeds.push_back(0xFFULL << (h * 8));
    seeds.push_back(0x0000FFFFULL); seeds.push_back(0xFFFF0000ULL);
    std::sort(seeds.begin(), seeds.end());
    seeds.erase(std::unique(seeds.begin(), seeds.end()), seeds.end());
    for (uint64_t x : seeds) add_example(x);

    int iters = 0, total_ex = (int)seeds.size();
    while (true) {
        int64_t elapsed_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count();
        if (elapsed_ms >= timeout_sec * 1000LL) {
            fprintf(stderr, "[avx512_2x16_pool %s D=%zu C<=%d] TIMEOUT (%.2fs, %d iters, %d ex)\n",
                    task.label().c_str(), depth + pre_layers.size(), max_cross, elapsed_ms / 1000.0, iters, total_ex);
            return false;
        }
        sat.set_timeout_ms(std::max<int64_t>(50, timeout_sec * 1000LL - elapsed_ms));
        int res = sat.solve();
        ++iters;
        double sec = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - t0).count() / 1000.0;
        if (res == 20) {
            fprintf(stderr, "[avx512_2x16_pool %s D=%zu C<=%d] POOL-UNSAT in %.2fs (%d iters, %d ex)\n",
                    task.label().c_str(), depth + pre_layers.size(), max_cross, sec, iters, total_ex);
            return false;
        }
        if (res != 10) return false;

        std::vector<std::vector<std::pair<int, int>>> full_layers = pre_layers;
        std::vector<std::string> full_kinds = pre_kinds;
        std::vector<std::pair<int, int>> flat;
        for (const auto &ly : pre_layers) for (auto ce : ly) flat.push_back(ce);
        for (int l = 0; l < depth; ++l) {
            int chosen = 0;
            for (int m = 0; m < M; ++m) if (sat.val(sel[l][m])) { chosen = m; break; }
            std::vector<std::pair<int, int>> ly;
            for (int w = 0; w < N; ++w) {
                int p = pool[chosen].perm[w];
                if (w < p && sat.val(act[l][w])) {
                    if (sat.val(dir[l][w])) { ly.push_back({p, w}); flat.push_back({p, w}); }
                    else { ly.push_back({w, p}); flat.push_back({w, p}); }
                }
            }
            full_layers.push_back(ly);
            full_kinds.push_back(pool[chosen].kind);
        }

        auto cex = verify_ces_fast(N, task, flat, 0, 16);
        if (cex.empty()) {
            uint64_t dummy = 0;
            assert(verify_ces_tseitin(N, task, flat, 0, dummy));
            int n_x = 0, n_c = 0, n_i = 0, n_v = 0;
            for (const auto &k : full_kinds) {
                if (k == "vpermt2d") ++n_x;
                else if (k == "vpermd_both") ++n_c;
                else if (k == "vpshufd_both") ++n_i;
                else if (k == "vert_minmax") ++n_v;
            }
            fprintf(stderr,
                    "[avx512_2x16_pool %s D=%zu] VERIFIED 2^32 UNSAT! vpermt2d=%d vpermd_both=%d vpshufd=%d vert=%d CEs=%zu (%.2fs, %d iters)\n",
                    task.label().c_str(), full_layers.size(), n_x, n_c, n_i, n_v, flat.size(), sec, iters);
            if (!out_path.empty()) {
                std::ofstream f(out_path);
                f << "{\n";
                f << "  \"model\": \"avx512-2x16-vpermt2d\",\n";
                f << "  \"isa\": \"AVX-512\",\n";
                f << "  \"lanes\": 16,\n";
                f << "  \"regs\": 2,\n";
                f << "  \"n\": 32,\n";
                f << "  \"task\": \"" << task.label() << "\",\n";
                f << "  \"depth\": " << full_layers.size() << ",\n";
                f << "  \"vpermt2d_rounds\": " << n_x << ",\n";
                f << "  \"vpermd_both_rounds\": " << n_c << ",\n";
                f << "  \"vpshufd_rounds\": " << n_i << ",\n";
                f << "  \"vert_zero_shfl_rounds\": " << n_v << ",\n";
                f << "  \"blends\": 0,\n";
                f << "  \"ces\": " << flat.size() << ",\n";
                f << "  \"verified\": \"cadical_tseitin_unsat_2_32\",\n";
                f << "  \"layers\": [\n";
                for (size_t l = 0; l < full_layers.size(); ++l) {
                    f << "    {\"layer\": " << l << ", \"kind\": \"" << full_kinds[l] << "\", \"ces\": [";
                    for (size_t idx = 0; idx < full_layers[l].size(); ++idx) {
                        f << "[" << full_layers[l][idx].first << "," << full_layers[l][idx].second << "]"
                          << (idx + 1 < full_layers[l].size() ? "," : "");
                    }
                    f << "]}" << (l + 1 < full_layers.size() ? "," : "") << "\n";
                }
                f << "  ]\n}\n";
            }
            return true;
        }
        for (uint64_t x : cex) add_example(x);
        total_ex += (int)cex.size();
    }
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr,
            "Usage:\n"
            "  crossbar_synth avx512_1reg <task> <depth> <max_cross> <timeout_s> [out.json]\n"
            "  crossbar_synth avx512_2reg <task> <depth> <max_vpermt2d> <timeout_s> [out.json]\n"
            "  crossbar_synth neon_2x4 <task> <steps> <max_perms> <timeout_s> [out.json]\n"
            "  crossbar_synth neon_4x4 <task> <rounds> <max_perms> <timeout_s> [out.json]\n"
            "  crossbar_synth stream_simd <lanes> <sorted_pref> <task> <depth> <max_shfl> <max_cross> <zero_blend_vert:0|1> <timeout_s> [out.json]\n"
            "  crossbar_synth halfce <n> <task> <max_ces> <max_ops> <timeout_s> [out.json]\n"
            "  crossbar_synth halfce_layered <n> <task> <depth> <max_ops> <timeout_s> [out.json]\n"
            "  crossbar_synth monotone_med <n> <gates> <timeout_s> [out.json]\n");
        return 1;
    }
    std::string mode = argv[1];
    bool ok = false;
    if (mode == "avx512_1reg") {
        Task task = Task::parse(argv[2]);
        int d = std::stoi(argv[3]), mc = std::stoi(argv[4]), to = std::stoi(argv[5]);
        std::string out = (argc > 6) ? argv[6] : "";
        ok = run_avx512_1reg(task, d, mc, to, out);
    } else if (mode == "avx512_1reg_sched") {
        Task task = Task::parse(argv[2]);
        std::string sched = argv[3];
        bool ps4 = std::stoi(argv[4]) != 0;
        int to = std::stoi(argv[5]);
        std::string out = (argc > 6) ? argv[6] : "";
        ok = run_avx512_1reg_sched(task, sched, ps4, to, out);
    } else if (mode == "avx512_2reg_sched") {
        Task task = Task::parse(argv[2]);
        std::string sched = argv[3];
        int pm = std::stoi(argv[4]);
        int to = std::stoi(argv[5]);
        std::string out = (argc > 6) ? argv[6] : "";
        ok = run_avx512_2reg_sched(task, sched, pm, to, out);
    } else if (mode == "avx512_1reg_pool") {
        Task task = Task::parse(argv[2]);
        int d = std::stoi(argv[3]), mc = std::stoi(argv[4]);
        bool ps4 = std::stoi(argv[5]) != 0;
        int to = std::stoi(argv[6]);
        std::string out = (argc > 7) ? argv[7] : "";
        ok = run_avx512_1reg_pool(task, d, mc, ps4, to, out);
    } else if (mode == "avx512_2reg_pool") {
        Task task = Task::parse(argv[2]);
        int d = std::stoi(argv[3]), mc = std::stoi(argv[4]), pm = std::stoi(argv[5]), to = std::stoi(argv[6]);
        std::string out = (argc > 7) ? argv[7] : "";
        ok = run_avx512_2reg_pool(task, d, mc, pm, to, out);
    } else if (mode == "avx512_2reg") {
        Task task = Task::parse(argv[2]);
        int d = std::stoi(argv[3]), mx = std::stoi(argv[4]), to = std::stoi(argv[5]);
        std::string out = (argc > 6) ? argv[6] : "";
        ok = run_avx512_2reg_crossbar(task, d, mx, to, out);
    } else if (mode == "neon_2x4") {
        Task task = Task::parse(argv[2]);
        int s = std::stoi(argv[3]), mp = std::stoi(argv[4]), to = std::stoi(argv[5]);
        std::string out = (argc > 6) ? argv[6] : "";
        ok = run_neon_2x4(task, s, mp, to, out);
    } else if (mode == "neon_4x4") {
        Task task = Task::parse(argv[2]);
        int r = std::stoi(argv[3]), mp = std::stoi(argv[4]), to = std::stoi(argv[5]);
        std::string out = (argc > 6) ? argv[6] : "";
        ok = run_neon_4x4(task, r, mp, to, out);
    } else if (mode == "stream_simd") {
        int l = std::stoi(argv[2]), sp = std::stoi(argv[3]);
        Task task = Task::parse(argv[4]);
        int d = std::stoi(argv[5]), ms = std::stoi(argv[6]), mc = std::stoi(argv[7]);
        bool zb = std::stoi(argv[8]) != 0;
        int to = std::stoi(argv[9]);
        std::string out = (argc > 10) ? argv[10] : "";
        ok = run_stream_sorted_avx2(l, sp, task, d, ms, mc, zb, to, out);
    } else if (mode == "halfce") {
        int n = std::stoi(argv[2]);
        Task task = Task::parse(argv[3]);
        int mc = std::stoi(argv[4]), mo = std::stoi(argv[5]), to = std::stoi(argv[6]);
        std::string out = (argc > 7) ? argv[7] : "";
        ok = run_halfce_synth(n, task, mc, mo, to, out);
    } else if (mode == "halfce_layered") {
        int n = std::stoi(argv[2]);
        Task task = Task::parse(argv[3]);
        int d = std::stoi(argv[4]), mo = std::stoi(argv[5]), to = std::stoi(argv[6]);
        std::string out = (argc > 7) ? argv[7] : "";
        ok = run_halfce_layered(n, task, d, mo, to, out);
    } else if (mode == "monotone_med") {
        int n = std::stoi(argv[2]), g = std::stoi(argv[3]), to = std::stoi(argv[4]);
        std::string out = (argc > 5) ? argv[5] : "";
        ok = run_monotone_median_dag(n, g, to, out);
    } else {
        fprintf(stderr, "Unknown mode: %s\n", mode.c_str());
        return 1;
    }
    return ok ? 0 : 2;
}
