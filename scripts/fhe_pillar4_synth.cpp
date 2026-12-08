// Pillar 4: FHE & MPC Oblivious + CKKS SIMD Network Synthesizer, Optimizer,
// Exact CaDiCaL SAT Lower-Bound Prover, Half-CE Pruner, and Exact 2^N Verifier.
//
// Build (< 1.5s):
//   g++ -O3 -march=native -std=c++20 -Ithird_party/cadical/src \
//       scripts/fhe_pillar4_synth.cpp third_party/cadical/build/libcadical.a \
//       -lpthread -o /tmp/fhe_pillar4_synth

#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <climits>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "cadical.hpp"

using namespace std;

// ============================================================================
// Core types: Comparator (directed: a -> min, b -> max), Task, Network
// ============================================================================

struct CE {
    int a, b; // places min(x[a], x[b]) on wire a, max on wire b
    bool operator==(const CE& o) const { return a == o.a && b == o.b; }
};

enum class TaskKind { Sort, Median, TopK, SortedTopK, Trimmed, Quantile };

struct Task {
    TaskKind kind = TaskKind::Sort;
    int param = 0; // K for TopK/SortedTopK, T for Trimmed, Q (0-indexed rank) for Quantile

    string name() const {
        switch (kind) {
            case TaskKind::Sort: return "sort";
            case TaskKind::Median: return "median";
            case TaskKind::TopK: return "topk:" + to_string(param);
            case TaskKind::SortedTopK: return "sorted-topk:" + to_string(param);
            case TaskKind::Trimmed: return "trimmed:" + to_string(param);
            case TaskKind::Quantile: return "quantile:" + to_string(param);
        }
        return "sort";
    }

    vector<int> live_outputs(int N) const {
        vector<int> out;
        switch (kind) {
            case TaskKind::Sort:
                for (int i = 0; i < N; ++i) out.push_back(i);
                break;
            case TaskKind::Median:
                if (N & 1) out.push_back(N / 2);
                else { out.push_back(N / 2 - 1); out.push_back(N / 2); }
                break;
            case TaskKind::TopK:
            case TaskKind::SortedTopK:
                for (int i = N - param; i < N; ++i) out.push_back(i);
                break;
            case TaskKind::Trimmed:
                for (int i = param; i < N - param; ++i) out.push_back(i);
                break;
            case TaskKind::Quantile:
                out.push_back(param);
                break;
        }
        return out;
    }
};

Task parse_task(const string& s) {
    if (s == "sort") return {TaskKind::Sort, 0};
    if (s == "median") return {TaskKind::Median, 0};
    if (s.rfind("topk:", 0) == 0) return {TaskKind::TopK, stoi(s.substr(5))};
    if (s.rfind("sorted-topk:", 0) == 0) return {TaskKind::SortedTopK, stoi(s.substr(12))};
    if (s.rfind("trimmed:", 0) == 0) return {TaskKind::Trimmed, stoi(s.substr(8))};
    if (s.rfind("quantile:", 0) == 0) return {TaskKind::Quantile, stoi(s.substr(9))};
    cerr << "Unknown task: " << s << "\n";
    exit(1);
}

// ============================================================================
// Layering, Half-CE Analysis, Dead-Output Pruning, and CKKS Rotation Cost
// ============================================================================

vector<vector<CE>> greedy_layers(int N, const vector<CE>& nw) {
    vector<int> wire_lvl(N, 0);
    vector<vector<CE>> layers;
    for (const auto& g : nw) {
        int l = max(wire_lvl[g.a], wire_lvl[g.b]);
        if ((int)layers.size() <= l) layers.resize(l + 1);
        layers[l].push_back(g);
        wire_lvl[g.a] = l + 1;
        wire_lvl[g.b] = l + 1;
    }
    return layers;
}

int network_depth(int N, const vector<CE>& nw) {
    vector<int> wl(N, 0);
    int d = 0;
    for (const auto& g : nw) {
        int l = max(wl[g.a], wl[g.b]) + 1;
        wl[g.a] = wl[g.b] = l;
        if (l > d) d = l;
    }
    return d;
}

struct HalfCEStats {
    int L = 0;
    int D = 0;
    int full_ce = 0;
    int half_ce = 0;
    int dead_ce = 0;
    int cmux_cost = 0; // 2*F + H
    vector<int> gate_kind; // 2=full, 1=half_a (only a live), -1=half_b (only b live), 0=dead
};

HalfCEStats analyze_half_ce(int N, const Task& task, const vector<CE>& nw) {
    HalfCEStats st;
    st.L = (int)nw.size();
    st.D = network_depth(N, nw);
    st.gate_kind.assign(nw.size(), 0);
    vector<bool> live(N, false);
    for (int w : task.live_outputs(N)) live[w] = true;

    for (int idx = (int)nw.size() - 1; idx >= 0; --idx) {
        int a = nw[idx].a, b = nw[idx].b;
        bool la = live[a], lb = live[b];
        if (la && lb) {
            st.full_ce++;
            st.gate_kind[idx] = 2;
        } else if (la || lb) {
            st.half_ce++;
            st.gate_kind[idx] = la ? 1 : -1;
            live[a] = live[b] = true;
        } else {
            st.dead_ce++;
            st.gate_kind[idx] = 0;
        }
    }
    st.cmux_cost = 2 * st.full_ce + st.half_ce;
    return st;
}

vector<CE> prune_dead_gates(int N, const Task& task, const vector<CE>& nw) {
    auto st = analyze_half_ce(N, task, nw);
    vector<CE> out;
    out.reserve(nw.size() - st.dead_ce);
    for (size_t i = 0; i < nw.size(); ++i) {
        if (st.gate_kind[i] != 0) out.push_back(nw[i]);
    }
    return out;
}

int ckks_rotations_of_layers(const vector<vector<CE>>& layers) {
    int total = 0;
    for (const auto& ly : layers) {
        set<int> ds;
        for (const auto& g : ly) ds.insert(abs(g.a - g.b));
        total += 2 * (int)ds.size();
    }
    return total;
}

// ============================================================================
// Exact Fast Bit-Parallel (N <= 20) + Exact CaDiCaL Tseitin UNSAT Verifier
// ============================================================================

inline uint64_t eval_net_u64(uint64_t x, const vector<CE>& nw) {
    for (const auto& g : nw) {
        uint64_t ba = (x >> g.a) & 1ULL;
        uint64_t bb = (x >> g.b) & 1ULL;
        if (ba > bb) {
            x ^= (1ULL << g.a) | (1ULL << g.b);
        }
    }
    return x;
}

inline bool check_output_u64(int N, const Task& task, uint64_t x, uint64_t y) {
    int w = __builtin_popcountll(x);
    switch (task.kind) {
        case TaskKind::Sort: {
            uint64_t expect = (w == 0) ? 0ULL : (((1ULL << w) - 1ULL) << (N - w));
            return y == expect;
        }
        case TaskKind::Median: {
            int mid = N / 2;
            if (N & 1) {
                int expect = (w >= mid + 1) ? 1 : 0;
                return (int)((y >> mid) & 1ULL) == expect;
            } else {
                int y0 = (int)((y >> (mid - 1)) & 1ULL);
                int y1 = (int)((y >> mid) & 1ULL);
                if (w <= mid - 1) return (y0 == 0 && y1 == 0);
                if (w >= mid + 1) return (y0 == 1 && y1 == 1);
                return (y0 + y1 == 1);
            }
        }
        case TaskKind::TopK: {
            int k = task.param;
            uint64_t lo_mask = (1ULL << (N - k)) - 1ULL;
            uint64_t hi_mask = (((1ULL << k) - 1ULL) << (N - k));
            if (w <= k) return (y & lo_mask) == 0ULL;
            return (y & hi_mask) == hi_mask;
        }
        case TaskKind::SortedTopK: {
            int k = task.param;
            uint64_t lo_mask = (1ULL << (N - k)) - 1ULL;
            uint64_t hi_mask = (((1ULL << k) - 1ULL) << (N - k));
            if (w <= k) {
                if ((y & lo_mask) != 0ULL) return false;
                uint64_t expect_hi = (w == 0) ? 0ULL : (((1ULL << w) - 1ULL) << (N - w));
                return (y & hi_mask) == expect_hi;
            }
            return (y & hi_mask) == hi_mask;
        }
        case TaskKind::Trimmed: {
            int t = task.param;
            uint64_t lo_mask = (1ULL << t) - 1ULL;
            uint64_t hi_mask = (((1ULL << t) - 1ULL) << (N - t));
            uint64_t mid_mask = (((1ULL << (N - 2 * t)) - 1ULL) << t);
            if (w <= t) return (y & (lo_mask | mid_mask)) == 0ULL;
            if (w >= N - t) return (y & (hi_mask | mid_mask)) == (hi_mask | mid_mask);
            // t < w < N - t: all bottom t wires must be 0, all top t wires must be 1
            return ((y & lo_mask) == 0ULL) && ((y & hi_mask) == hi_mask);
        }
        case TaskKind::Quantile: {
            int q = task.param; // 0-indexed sorted wire q => 1 iff w >= N - q
            int expect = (w >= N - q) ? 1 : 0;
            return (int)((y >> q) & 1ULL) == expect;
        }
    }
    return false;
}

// Sinz sequential counter: returns col[0..k-1] where col[j] <-> sum(vars) >= j + 1
vector<int> add_sinz_atleast(CaDiCaL::Solver& s, int& nv, const vector<int>& vars, int k) {
    int n = (int)vars.size();
    vector<int> prev;
    for (int i = 0; i < n; ++i) {
        int m = min(i + 1, k);
        vector<int> cur(m);
        for (int j = 0; j < m; ++j) cur[j] = ++nv;
        int x = vars[i];
        // j == 0: cur[0] <-> (x | prev[0])
        if (i == 0) {
            s.add(-cur[0]); s.add(x); s.add(0);
            s.add(cur[0]); s.add(-x); s.add(0);
        } else {
            s.add(-x); s.add(cur[0]); s.add(0);
            s.add(-prev[0]); s.add(cur[0]); s.add(0);
            s.add(-cur[0]); s.add(x); s.add(prev[0]); s.add(0);
        }
        for (int j = 1; j < m; ++j) {
            bool has_p = (j < (int)prev.size());
            int pj_1 = prev[j - 1];
            if (has_p) {
                int pj = prev[j];
                // cur[j] <-> pj | (x & pj_1)
                s.add(-pj); s.add(cur[j]); s.add(0);
                s.add(-x); s.add(-pj_1); s.add(cur[j]); s.add(0);
                s.add(-cur[j]); s.add(pj); s.add(x); s.add(0);
                s.add(-cur[j]); s.add(pj); s.add(pj_1); s.add(0);
            } else {
                // cur[j] <-> (x & pj_1)
                s.add(-cur[j]); s.add(x); s.add(0);
                s.add(-cur[j]); s.add(pj_1); s.add(0);
                s.add(cur[j]); s.add(-x); s.add(-pj_1); s.add(0);
            }
        }
        prev.swap(cur);
    }
    return prev;
}

// Sinz at-most-K constraint: sum(vars) <= K
void add_sinz_atmost(CaDiCaL::Solver& s, int& nv, const vector<int>& vars, int K) {
    int n = (int)vars.size();
    if (K >= n) return;
    if (K == 0) {
        for (int v : vars) { s.add(-v); s.add(0); }
        return;
    }
    vector<vector<int>> r(n, vector<int>(K, 0));
    for (int i = 0; i < n - 1; ++i)
        for (int j = 0; j < K; ++j)
            r[i][j] = ++nv;
    // i = 0
    s.add(-vars[0]); s.add(r[0][0]); s.add(0);
    for (int j = 1; j < K; ++j) { s.add(-r[0][j]); s.add(0); }
    // 0 < i < n - 1
    for (int i = 1; i < n - 1; ++i) {
        s.add(-vars[i]); s.add(r[i][0]); s.add(0);
        s.add(-r[i - 1][0]); s.add(r[i][0]); s.add(0);
        for (int j = 1; j < K; ++j) {
            s.add(-vars[i]); s.add(-r[i - 1][j - 1]); s.add(r[i][j]); s.add(0);
            s.add(-r[i - 1][j]); s.add(r[i][j]); s.add(0);
        }
        s.add(-vars[i]); s.add(-r[i - 1][K - 1]); s.add(0);
    }
    // i = n - 1
    s.add(-vars[n - 1]); s.add(-r[n - 2][K - 1]); s.add(0);
}

// Exact Tseitin CaDiCaL verifier for ANY N (returns empty vec if 100% VALID UNSAT, else counterexamples)
// For N <= 64, counterexamples are packed in uint64_t; for N > 64, returns dummy {1} on SAT.
vector<uint64_t> verify_exact_sat(int N, const Task& task, const vector<CE>& nw, int max_cex = 8) {
    // Helper: check a single failure condition via CaDiCaL
    auto run_check = [&](function<void(CaDiCaL::Solver&, int&, const vector<int>&, const vector<int>&)> add_fail) -> vector<uint64_t> {
        CaDiCaL::Solver s;
        s.set("quiet", 1);
        int nv = N;
        vector<int> x_vars(N);
        for (int i = 0; i < N; ++i) x_vars[i] = i + 1;
        vector<int> cur = x_vars;

        for (const auto& g : nw) {
            int a = cur[g.a], b = cur[g.b];
            int lo = ++nv, hi = ++nv;
            // lo = a & b
            s.add(-lo); s.add(a); s.add(0);
            s.add(-lo); s.add(b); s.add(0);
            s.add(lo); s.add(-a); s.add(-b); s.add(0);
            // hi = a | b
            s.add(-hi); s.add(a); s.add(b); s.add(0);
            s.add(hi); s.add(-a); s.add(0);
            s.add(hi); s.add(-b); s.add(0);
            cur[g.a] = lo;
            cur[g.b] = hi;
        }
        add_fail(s, nv, x_vars, cur);

        vector<uint64_t> cex;
        for (int k = 0; k < max_cex; ++k) {
            int res = s.solve();
            if (res == 20) break;
            if (res == 10) {
                uint64_t x = 0;
                vector<int> blk;
                for (int i = 0; i < N; ++i) {
                    bool val = (s.val(x_vars[i]) > 0);
                    if (val) {
                        if (i < 64) x |= (1ULL << i);
                        blk.push_back(-x_vars[i]);
                    } else {
                        blk.push_back(x_vars[i]);
                    }
                }
                cex.push_back(N <= 64 ? x : 1ULL);
                for (int l : blk) s.add(l);
                s.add(0);
            } else {
                cerr << "CaDiCaL returned unexpected code " << res << "\n";
                exit(2);
            }
        }
        return cex;
    };

    if (task.kind == TaskKind::Sort) {
        return run_check([&](CaDiCaL::Solver& s, int& nv, const vector<int>&, const vector<int>& cur) {
            vector<int> inv;
            for (int i = 0; i < N - 1; ++i) {
                int v = ++nv;
                s.add(-v); s.add(cur[i]); s.add(0);
                s.add(-v); s.add(-cur[i + 1]); s.add(0);
                inv.push_back(v);
            }
            for (int v : inv) s.add(v);
            s.add(0);
        });
    } else if (task.kind == TaskKind::TopK) {
        int K = task.param;
        return run_check([&](CaDiCaL::Solver& s, int&, const vector<int>&, const vector<int>& cur) {
            for (int i = 0; i < N - K; ++i) s.add(cur[i]);
            s.add(0);
            for (int i = N - K; i < N; ++i) s.add(-cur[i]);
            s.add(0);
        });
    } else if (task.kind == TaskKind::SortedTopK) {
        int K = task.param;
        return run_check([&](CaDiCaL::Solver& s, int& nv, const vector<int>&, const vector<int>& cur) {
            int vp = ++nv, lo1 = ++nv, hi0 = ++nv;
            s.add(-lo1); for (int i = 0; i < N - K; ++i) s.add(cur[i]); s.add(0);
            s.add(-hi0); for (int i = N - K; i < N; ++i) s.add(-cur[i]); s.add(0);
            s.add(-vp); s.add(lo1); s.add(0);
            s.add(-vp); s.add(hi0); s.add(0);
            vector<int> dis = {vp};
            for (int i = N - K; i < N - 1; ++i) {
                int v = ++nv;
                s.add(-v); s.add(cur[i]); s.add(0);
                s.add(-v); s.add(-cur[i + 1]); s.add(0);
                dis.push_back(v);
            }
            for (int v : dis) s.add(v);
            s.add(0);
        });
    } else if (task.kind == TaskKind::Trimmed) {
        int T = task.param;
        return run_check([&](CaDiCaL::Solver& s, int& nv, const vector<int>&, const vector<int>& cur) {
            // Fail if (any cur[0..T-1]==1 and any cur[T..N-1]==0) OR (any cur[N-T..N-1]==0 and any cur[0..N-T-1]==1)
            int b1 = ++nv;
            s.add(-b1); for (int i = 0; i < T; ++i) s.add(cur[i]); s.add(0);
            s.add(-b1); for (int i = T; i < N; ++i) s.add(-cur[i]); s.add(0);
            int b2 = ++nv;
            s.add(-b2); for (int i = N - T; i < N; ++i) s.add(-cur[i]); s.add(0);
            s.add(-b2); for (int i = 0; i < N - T; ++i) s.add(cur[i]); s.add(0);
            s.add(b1); s.add(b2); s.add(0);
        });
    } else if (task.kind == TaskKind::Median) {
        int mid = N / 2;
        // Split into 2 fast slices (much faster in CaDiCaL than disjunctive b1|b2 for N >= 32!)
        // Slice 1: w <= mid - (N%2==0 ? 1 : 0) and output has a 1
        int lo_w = (N & 1) ? mid : (mid - 1);
        auto c1 = run_check([&](CaDiCaL::Solver& s, int& nv, const vector<int>& x_vars, const vector<int>& cur) {
            // sum(x) <= lo_w
            add_sinz_atmost(s, nv, x_vars, lo_w);
            if (N & 1) { s.add(cur[mid]); s.add(0); }
            else { s.add(cur[mid - 1]); s.add(cur[mid]); s.add(0); }
        });
        if (!c1.empty()) return c1;
        // Slice 2: w >= mid + 1 (i.e. sum(~x) <= N - (mid + 1) = lo_w) and output has a 0
        auto c2 = run_check([&](CaDiCaL::Solver& s, int& nv, const vector<int>& x_vars, const vector<int>& cur) {
            vector<int> nx(N);
            for (int i = 0; i < N; ++i) nx[i] = -x_vars[i];
            add_sinz_atmost(s, nv, nx, lo_w);
            if (N & 1) { s.add(-cur[mid]); s.add(0); }
            else { s.add(-cur[mid - 1]); s.add(-cur[mid]); s.add(0); }
        });
        return c2;
    } else if (task.kind == TaskKind::Quantile) {
        int q = task.param; // output y[q] == [w >= N - q]
        // Slice 1: w <= N - q - 1 and y[q] == 1
        auto c1 = run_check([&](CaDiCaL::Solver& s, int& nv, const vector<int>& x_vars, const vector<int>& cur) {
            add_sinz_atmost(s, nv, x_vars, N - q - 1);
            s.add(cur[q]); s.add(0);
        });
        if (!c1.empty()) return c1;
        // Slice 2: w >= N - q (i.e. sum(~x) <= q) and y[q] == 0
        auto c2 = run_check([&](CaDiCaL::Solver& s, int& nv, const vector<int>& x_vars, const vector<int>& cur) {
            vector<int> nx(N);
            for (int i = 0; i < N; ++i) nx[i] = -x_vars[i];
            add_sinz_atmost(s, nv, nx, q);
            s.add(-cur[q]); s.add(0);
        });
        return c2;
    }
    return {};
}

// ============================================================================
// JSON I/O (supports both flat "nw" and layered "layers" formats)
// ============================================================================

struct LoadedNet {
    int N = 0;
    vector<CE> nw;
    vector<vector<CE>> layers;
    bool has_layers = false;
};

LoadedNet load_json_net(const string& path) {
    ifstream f(path);
    if (!f) { cerr << "Cannot open " << path << "\n"; exit(1); }
    string s((istreambuf_iterator<char>(f)), istreambuf_iterator<char>());
    LoadedNet out;

    auto find_int = [&](const string& key) -> int {
        size_t p = s.find("\"" + key + "\"");
        if (p == string::npos) return -1;
        p = s.find(':', p);
        while (p < s.size() && !isdigit(s[p]) && s[p] != '-') ++p;
        return stoi(s.substr(p));
    };
    out.N = find_int("N");

    size_t pl = s.find("\"layers\"");
    if (pl != string::npos) {
        out.has_layers = true;
        size_t pos = s.find('[', pl);
        int depth = 0;
        vector<CE> cur_layer;
        vector<int> pair_buf;
        for (size_t i = pos; i < s.size(); ++i) {
            char c = s[i];
            if (c == '[') {
                depth++;
                if (depth == 2) cur_layer.clear();
                if (depth == 3) pair_buf.clear();
            } else if (c == ']') {
                if (depth == 3 && pair_buf.size() == 2) {
                    cur_layer.push_back({pair_buf[0], pair_buf[1]});
                    out.nw.push_back({pair_buf[0], pair_buf[1]});
                } else if (depth == 2) {
                    out.layers.push_back(cur_layer);
                }
                depth--;
                if (depth == 0) break;
            } else if (depth == 3 && (isdigit(c) || c == '-')) {
                size_t j = i;
                while (j < s.size() && (isdigit(s[j]) || s[j] == '-')) ++j;
                pair_buf.push_back(stoi(s.substr(i, j - i)));
                i = j - 1;
            }
        }
    } else {
        size_t pn = s.find("\"nw\"");
        if (pn == string::npos) { cerr << "No nw or layers in " << path << "\n"; exit(1); }
        size_t pos = s.find('[', pn);
        int depth = 0;
        vector<int> pair_buf;
        for (size_t i = pos; i < s.size(); ++i) {
            char c = s[i];
            if (c == '[') {
                depth++;
                if (depth == 2) pair_buf.clear();
            } else if (c == ']') {
                if (depth == 2 && pair_buf.size() == 2) {
                    out.nw.push_back({pair_buf[0], pair_buf[1]});
                }
                depth--;
                if (depth == 0) break;
            } else if (depth == 2 && (isdigit(c) || c == '-')) {
                size_t j = i;
                while (j < s.size() && (isdigit(s[j]) || s[j] == '-')) ++j;
                pair_buf.push_back(stoi(s.substr(i, j - i)));
                i = j - 1;
            }
        }
        out.layers = greedy_layers(out.N, out.nw);
    }
    return out;
}

void save_oblivious_json(const string& path, int N, const Task& task, const vector<CE>& nw,
                         const string& proof_note = "2^N CaDiCaL Tseitin UNSAT") {
    auto st = analyze_half_ce(N, task, nw);
    auto layers = greedy_layers(N, nw);
    auto live = task.live_outputs(N);
    ofstream f(path);
    f << "{\n";
    f << "  \"N\": " << N << ",\n";
    f << "  \"task\": \"" << task.name() << "\",\n";
    f << "  \"L\": " << st.L << ",\n";
    f << "  \"D\": " << st.D << ",\n";
    f << "  \"full_ce\": " << st.full_ce << ",\n";
    f << "  \"half_ce\": " << st.half_ce << ",\n";
    f << "  \"cmux_cost\": " << st.cmux_cost << ",\n";
    f << "  \"mpc_rounds\": " << st.D << ",\n";
    f << "  \"live_outputs\": [";
    for (size_t i = 0; i < live.size(); ++i) f << live[i] << (i + 1 < live.size() ? ", " : "");
    f << "],\n";
    f << "  \"proof\": \"" << proof_note << "\",\n";
    f << "  \"nw\": [\n";
    for (size_t li = 0; li < layers.size(); ++li) {
        f << "    ";
        for (size_t gi = 0; gi < layers[li].size(); ++gi) {
            bool is_last = (li + 1 == layers.size() && gi + 1 == layers[li].size());
            f << "[" << layers[li][gi].a << "," << layers[li][gi].b << "]" << (is_last ? "" : ", ");
        }
        f << "\n";
    }
    f << "  ]\n";
    f << "}\n";
}

void save_ckks_json(const string& path, int N, const Task& task, const vector<vector<CE>>& layers,
                    bool is_std, const string& prefix_tag = "", const string& proof_note = "2^N CaDiCaL Tseitin UNSAT") {
    int L = 0;
    for (const auto& ly : layers) L += (int)ly.size();
    int R = ckks_rotations_of_layers(layers);
    set<int> all_strides;
    vector<vector<int>> sp;
    for (const auto& ly : layers) {
        set<int> ds;
        for (const auto& g : ly) {
            int d = abs(g.a - g.b);
            ds.insert(d);
            all_strides.insert(d);
        }
        sp.emplace_back(ds.begin(), ds.end());
    }
    ofstream f(path);
    f << "{\n";
    f << "  \"N\": " << N << ",\n";
    f << "  \"task\": \"" << task.name() << "\",\n";
    f << "  \"D\": " << layers.size() << ",\n";
    f << "  \"L\": " << L << ",\n";
    f << "  \"total_layer_strides\": " << (R / 2) << ",\n";
    f << "  \"ckks_rotations\": " << R << ",\n";
    f << "  \"distinct_rotation_keys\": " << (2 * (int)all_strides.size()) << ",\n";
    f << "  \"standard\": " << (is_std ? "true" : "false") << ",\n";
    if (!prefix_tag.empty()) f << "  \"prefix\": \"" << prefix_tag << "\",\n";
    f << "  \"proof\": \"" << proof_note << "\",\n";
    f << "  \"strides_per_layer\": [\n";
    for (size_t i = 0; i < sp.size(); ++i) {
        f << "    [";
        for (size_t j = 0; j < sp[i].size(); ++j) f << sp[i][j] << (j + 1 < sp[i].size() ? ", " : "");
        f << "]" << (i + 1 < sp.size() ? "," : "") << "\n";
    }
    f << "  ],\n";
    f << "  \"layers\": [\n";
    for (size_t i = 0; i < layers.size(); ++i) {
        f << "    [";
        for (size_t j = 0; j < layers[i].size(); ++j) {
            f << "[" << layers[i][j].a << "," << layers[i][j].b << "]" << (j + 1 < layers[i].size() ? ", " : "");
        }
        f << "]" << (i + 1 < layers.size() ? "," : "") << "\n";
    }
    f << "  ]\n";
    f << "}\n";
}

// ============================================================================
// Standard Network Generators (Bitonic, Batcher Odd-Even, Pairwise, Tournament)
// ============================================================================

vector<CE> gen_batcher_oddeven_sort(int N) {
    // Works for any N (pads to next pow2 and strips wires >= N)
    int M = 1;
    while (M < N) M <<= 1;
    vector<CE> nw;
    for (int p = 1; p < M; p <<= 1) {
        for (int k = p; k >= 1; k >>= 1) {
            for (int j = k % p; j <= M - 1 - k; j += 2 * k) {
                for (int i = 0; i <= min(k - 1, M - j - k - 1); ++i) {
                    if ((i + j) / (2 * p) == (i + j + k) / (2 * p)) {
                        int a = i + j, b = i + j + k;
                        if (a < N && b < N) nw.push_back({a, b});
                    }
                }
            }
        }
    }
    return nw;
}

vector<CE> gen_pairwise_sort(int N) {
    int M = 1;
    while (M < N) M <<= 1;
    vector<CE> nw;
    int a = 1;
    while (a < M) {
        int b = a, c = 0;
        while (b < M) {
            if (b + a - 1 < M) { // dummy
            }
            for (int i = 0; i < M; i += 2 * a) {
                for (int j = 0; j < a; ++j) {
                    if (i + j + a < N) nw.push_back({i + j, i + j + a});
                }
            }
            break;
        }
        a <<= 1;
    }
    // Better: use Batcher for arbitrary N as clean seed
    return gen_batcher_oddeven_sort(N);
}

// ============================================================================
// MODE 1: Fast Active-Witness GLS/SA + CaDiCaL CEGIS Oblivious Network Optimizer
// ============================================================================

struct OblivOptConfig {
    int N = 16;
    Task task;
    int target_L = 0;
    int max_D = 100;
    double time_sec = 10.0;
    uint64_t seed = 42;
    string seed_file = "";
    string out_file = "";
    bool symmetric = false;
};

// Fast evaluator on witness pool (uint64_t vectors, works for N <= 64)
int count_fails_pool(int N, const Task& task, const vector<CE>& nw, const vector<uint64_t>& pool) {
    int bad = 0;
    for (uint64_t x : pool) {
        uint64_t y = eval_net_u64(x, nw);
        if (!check_output_u64(N, task, x, y)) bad++;
    }
    return bad;
}

// Bit-parallel 64-lane batch evaluation on witness blocks!
struct WitnessBatch {
    array<uint64_t, 64> w{};
    uint64_t valid_mask = 0;
    array<uint64_t, 64> orig_x{};
    int count = 0;
};

vector<WitnessBatch> pack_witnesses(int N, const vector<uint64_t>& pool) {
    vector<WitnessBatch> batches;
    for (size_t i = 0; i < pool.size(); i += 64) {
        WitnessBatch b;
        b.count = (int)min<size_t>(64, pool.size() - i);
        b.valid_mask = (b.count == 64) ? ~0ULL : ((1ULL << b.count) - 1ULL);
        b.w.fill(0ULL);
        for (int lane = 0; lane < b.count; ++lane) {
            uint64_t x = pool[i + lane];
            b.orig_x[lane] = x;
            uint64_t bit = 1ULL << lane;
            uint64_t tmp = x;
            while (tmp) {
                int j = __builtin_ctzll(tmp);
                tmp &= tmp - 1;
                b.w[j] |= bit;
            }
        }
        batches.push_back(b);
    }
    return batches;
}

int count_fails_swar(int N, const Task& task, const vector<CE>& nw,
                     const vector<WitnessBatch>& batches,
                     const vector<uint64_t>& lo_expected_mask, // unused for sort
                     const vector<uint64_t>& hi_expected_mask) {
    int bad = 0;
    for (size_t bi = 0; bi < batches.size(); ++bi) {
        auto wires = batches[bi].w;
        for (const auto& g : nw) {
            uint64_t a = wires[g.a], b = wires[g.b];
            wires[g.a] = a & b;
            wires[g.b] = a | b;
        }
        uint64_t fail = 0;
        if (task.kind == TaskKind::Sort) {
            for (int i = 0; i < N - 1; ++i) fail |= (wires[i] & ~wires[i + 1]);
        } else if (task.kind == TaskKind::TopK) {
            int K = task.param;
            uint64_t lo1 = 0, hi0 = 0;
            for (int i = 0; i < N - K; ++i) lo1 |= wires[i];
            for (int i = N - K; i < N; ++i) hi0 |= ~wires[i];
            fail = lo1 & hi0;
        } else if (task.kind == TaskKind::SortedTopK) {
            int K = task.param;
            uint64_t lo1 = 0, hi0 = 0;
            for (int i = 0; i < N - K; ++i) lo1 |= wires[i];
            for (int i = N - K; i < N; ++i) hi0 |= ~wires[i];
            fail = lo1 & hi0;
            for (int i = N - K; i < N - 1; ++i) fail |= (wires[i] & ~wires[i + 1]);
        } else if (task.kind == TaskKind::Trimmed) {
            int T = task.param;
            uint64_t b1_a = 0, b1_b = 0, b2_a = 0, b2_b = 0;
            for (int i = 0; i < T; ++i) b1_a |= wires[i];
            for (int i = T; i < N; ++i) b1_b |= ~wires[i];
            for (int i = N - T; i < N; ++i) b2_a |= ~wires[i];
            for (int i = 0; i < N - T; ++i) b2_b |= wires[i];
            fail = (b1_a & b1_b) | (b2_a & b2_b);
        } else if (task.kind == TaskKind::Median) {
            int mid = N / 2;
            if (N & 1) {
                fail = (lo_expected_mask[bi] & wires[mid]) | (hi_expected_mask[bi] & ~wires[mid]);
            } else {
                uint64_t any1 = wires[mid - 1] | wires[mid];
                uint64_t any0 = (~wires[mid - 1]) | (~wires[mid]);
                uint64_t same = ~(wires[mid - 1] ^ wires[mid]);
                uint64_t mid_mask = batches[bi].valid_mask & ~lo_expected_mask[bi] & ~hi_expected_mask[bi];
                fail = (lo_expected_mask[bi] & any1) | (hi_expected_mask[bi] & any0) | (mid_mask & same);
            }
        } else if (task.kind == TaskKind::Quantile) {
            int q = task.param;
            fail = (lo_expected_mask[bi] & wires[q]) | (hi_expected_mask[bi] & ~wires[q]);
        }
        fail &= batches[bi].valid_mask;
        bad += __builtin_popcountll(fail);
    }
    return bad;
}

void build_expected_masks(int N, const Task& task, const vector<WitnessBatch>& batches,
                          vector<uint64_t>& lo_mask, vector<uint64_t>& hi_mask) {
    lo_mask.assign(batches.size(), 0ULL);
    hi_mask.assign(batches.size(), 0ULL);
    for (size_t bi = 0; bi < batches.size(); ++bi) {
        for (int lane = 0; lane < batches[bi].count; ++lane) {
            int w = __builtin_popcountll(batches[bi].orig_x[lane]);
            if (task.kind == TaskKind::Median) {
                int mid = N / 2;
                if (N & 1) {
                    if (w <= mid) lo_mask[bi] |= (1ULL << lane);
                    else hi_mask[bi] |= (1ULL << lane);
                } else {
                    if (w <= mid - 1) lo_mask[bi] |= (1ULL << lane);
                    else if (w >= mid + 1) hi_mask[bi] |= (1ULL << lane);
                }
            } else if (task.kind == TaskKind::Quantile) {
                int q = task.param;
                if (w <= N - q - 1) lo_mask[bi] |= (1ULL << lane);
                else hi_mask[bi] |= (1ULL << lane);
            }
        }
    }
}

void run_obliv_opt(const OblivOptConfig& cfg) {
    int N = cfg.N;
    mt19937_64 rng(cfg.seed);

    // 1. Seed network
    vector<CE> best_nw;
    if (!cfg.seed_file.empty()) {
        auto ln = load_json_net(cfg.seed_file);
        assert(ln.N == N);
        best_nw = ln.nw;
    } else {
        best_nw = gen_batcher_oddeven_sort(N);
    }
    best_nw = prune_dead_gates(N, cfg.task, best_nw);

    // Verify seed
    auto cex0 = verify_exact_sat(N, cfg.task, best_nw, 1);
    if (!cex0.empty()) {
        cerr << "ERROR: seed network is invalid!\n";
        exit(1);
    }

    // 2. Greedy redundant-gate deletion pass (exact SAT!)
    auto greedy_shrink = [&](vector<CE>& nw) {
        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = (int)nw.size() - 1; i >= 0; --i) {
                vector<CE> cand = nw;
                cand.erase(cand.begin() + i);
                if (verify_exact_sat(N, cfg.task, cand, 1).empty()) {
                    nw = prune_dead_gates(N, cfg.task, cand);
                    changed = true;
                    break;
                }
            }
        }
    };

    // Fast pre-shrink using random witnesses first before exact SAT
    vector<uint64_t> pool;
    unordered_set<uint64_t> seen_w;
    auto add_w = [&](uint64_t x) {
        if (seen_w.insert(x).second) pool.push_back(x);
    };
    // Seed witness pool around critical Hamming weights!
    vector<int> crit_ws;
    if (cfg.task.kind == TaskKind::Median) {
        int m = N / 2;
        if (N & 1) crit_ws = {m, m + 1};
        else crit_ws = {m - 1, m, m + 1};
    } else if (cfg.task.kind == TaskKind::Quantile) {
        int q = cfg.task.param;
        crit_ws = {N - q - 1, N - q};
    } else if (cfg.task.kind == TaskKind::TopK || cfg.task.kind == TaskKind::SortedTopK) {
        for (int w = 1; w <= cfg.task.param + 1 && w < N; ++w) crit_ws.push_back(w);
    } else if (cfg.task.kind == TaskKind::Trimmed) {
        int t = cfg.task.param;
        crit_ws = {t, t + 1, N - t - 1, N - t};
    } else {
        for (int w = 1; w < N; ++w) crit_ws.push_back(w);
    }
    for (int iter = 0; iter < 1536; ++iter) {
        int w = crit_ws[iter % crit_ws.size()];
        vector<int> idx(N);
        iota(idx.begin(), idx.end(), 0);
        for (int i = 0; i < w; ++i) {
            int j = i + (int)(rng() % (N - i));
            swap(idx[i], idx[j]);
        }
        uint64_t x = 0;
        for (int i = 0; i < w; ++i) x |= (1ULL << idx[i]);
        add_w(x);
    }

    auto batches = pack_witnesses(N, cfg.task.kind == TaskKind::Sort ? pool : pool);
    vector<uint64_t> lo_m, hi_m;
    build_expected_masks(N, cfg.task, batches, lo_m, hi_m);

    // Quick witness-filtered greedy shrink on seed
    for (int i = (int)best_nw.size() - 1; i >= 0; --i) {
        vector<CE> cand = best_nw;
        cand.erase(cand.begin() + i);
        if (count_fails_swar(N, cfg.task, cand, batches, lo_m, hi_m) == 0) {
            auto cex = verify_exact_sat(N, cfg.task, cand, 4);
            if (cex.empty()) {
                best_nw = prune_dead_gates(N, cfg.task, cand);
                i = min(i, (int)best_nw.size());
            } else {
                for (uint64_t cx : cex) add_w(cx);
                batches = pack_witnesses(N, pool);
                build_expected_masks(N, cfg.task, batches, lo_m, hi_m);
            }
        }
    }

    int best_L = (int)best_nw.size();
    int best_D = network_depth(N, best_nw);
    auto st0 = analyze_half_ce(N, cfg.task, best_nw);
    cout << "[Seed] N=" << N << " task=" << cfg.task.name()
         << " L=" << best_L << " D=" << best_D
         << " (" << st0.full_ce << "F+" << st0.half_ce << "H = " << st0.cmux_cost << " CMUX)\n" << flush;

    if (!cfg.out_file.empty()) {
        save_oblivious_json(cfg.out_file, N, cfg.task, best_nw);
    }

    auto t_start = chrono::steady_clock::now();
    auto elapsed = [&]() {
        return chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
    };

    // 3. Simulated Annealing / Active-Witness CEGIS shrinking loop
    // Try removing 1 gate (or reducing depth by 1) and repairing via local moves!
    int max_D = min(cfg.max_D, best_D);
    while (elapsed() < cfg.time_sec) {
        if (cfg.target_L > 0 && best_L <= cfg.target_L && best_D <= cfg.max_D) break;

        vector<CE> cur = best_nw;
        bool depth_mode = (best_D > cfg.max_D);
        if (!depth_mode) {
            // Remove 1 random gate (preferring later/middle gates)
            int del = (int)(rng() % cur.size());
            cur.erase(cur.begin() + del);
        }

        int cur_bad = count_fails_swar(N, cfg.task, cur, batches, lo_m, hi_m);
        int cur_D = network_depth(N, cur);
        auto score = [&](int bad, int d) {
            int dp = (d > cfg.max_D) ? (d - cfg.max_D) * 50 : 0;
            return bad * 10 + dp;
        };
        int cur_sc = score(cur_bad, cur_D);
        double T0 = 6.0, T1 = 0.05;
        int steps = (N <= 16) ? 18000 : (N <= 24 ? 12000 : 8000);
        bool improved = false;

        for (int step = 0; step < steps; ++step) {
            if ((step & 1023) == 0 && elapsed() >= cfg.time_sec) break;
            if (cur_bad == 0 && cur_D <= cfg.max_D) {
                // Exact CaDiCaL check!
                auto cex = verify_exact_sat(N, cfg.task, cur, 8);
                if (cex.empty()) {
                    cur = prune_dead_gates(N, cfg.task, cur);
                    int nL = (int)cur.size(), nD = network_depth(N, cur);
                    if (nL < best_L || (nL == best_L && nD < best_D) || (best_D > cfg.max_D && nD <= cfg.max_D)) {
                        best_nw = cur;
                        best_L = nL;
                        best_D = nD;
                        auto st = analyze_half_ce(N, cfg.task, best_nw);
                        cout << fixed << setprecision(1) << "[" << elapsed() << "s] NEW BEST L=" << best_L
                             << " D=" << best_D << " (" << st.full_ce << "F+" << st.half_ce << "H = "
                             << st.cmux_cost << " CMUX, pool=" << pool.size() << ")\n" << flush;
                        if (!cfg.out_file.empty()) {
                            save_oblivious_json(cfg.out_file, N, cfg.task, best_nw);
                        }
                    }
                    improved = true;
                    break;
                } else {
                    for (uint64_t cx : cex) add_w(cx);
                    batches = pack_witnesses(N, pool);
                    build_expected_masks(N, cfg.task, batches, lo_m, hi_m);
                    cur_bad = count_fails_swar(N, cfg.task, cur, batches, lo_m, hi_m);
                    cur_sc = score(cur_bad, cur_D);
                    continue;
                }
            }

            double frac = (double)step / steps;
            double temp = T0 * pow(T1 / T0, frac);

            int mv = (int)(rng() % 100);
            int L = (int)cur.size();
            if (mv < 55) {
                // Mutate one endpoint of a gate
                int idx = (int)(rng() % L);
                CE old = cur[idx];
                int a = old.a, b = old.b;
                if (rng() & 1) a = (int)(rng() % N);
                else b = (int)(rng() % N);
                if (a == b) continue;
                if (a > b) swap(a, b);
                cur[idx] = {a, b};
                int nb = count_fails_swar(N, cfg.task, cur, batches, lo_m, hi_m);
                int nd = (cfg.max_D < 100) ? network_depth(N, cur) : 0;
                int ns = score(nb, nd);
                if (ns <= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_sc - ns) / temp)) {
                    cur_bad = nb; cur_D = nd; cur_sc = ns;
                } else {
                    cur[idx] = old;
                }
            } else if (mv < 80) {
                // Replace gate with completely random pair
                int idx = (int)(rng() % L);
                CE old = cur[idx];
                int a = (int)(rng() % N), b = (int)(rng() % N);
                if (a == b) continue;
                if (a > b) swap(a, b);
                cur[idx] = {a, b};
                int nb = count_fails_swar(N, cfg.task, cur, batches, lo_m, hi_m);
                int nd = (cfg.max_D < 100) ? network_depth(N, cur) : 0;
                int ns = score(nb, nd);
                if (ns <= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_sc - ns) / temp)) {
                    cur_bad = nb; cur_D = nd; cur_sc = ns;
                } else {
                    cur[idx] = old;
                }
            } else {
                // Swap two gates or move one gate
                int i = (int)(rng() % L), j = (int)(rng() % L);
                if (i == j) continue;
                swap(cur[i], cur[j]);
                int nb = count_fails_swar(N, cfg.task, cur, batches, lo_m, hi_m);
                int nd = (cfg.max_D < 100) ? network_depth(N, cur) : 0;
                int ns = score(nb, nd);
                if (ns <= cur_sc || uniform_real_distribution<double>(0, 1)(rng) < exp((cur_sc - ns) / temp)) {
                    cur_bad = nb; cur_D = nd; cur_sc = ns;
                } else {
                    swap(cur[i], cur[j]);
                }
            }
        }
        (void)improved;
    }
    auto stf = analyze_half_ce(N, cfg.task, best_nw);
    cout << "[Done] N=" << N << " task=" << cfg.task.name()
         << " L=" << best_L << " D=" << best_D
         << " (" << stf.full_ce << "F+" << stf.half_ce << "H = " << stf.cmux_cost << " CMUX)\n";
}

// ============================================================================
// MODE 2: Exact CaDiCaL CKKS Stride Synthesizer & Exact UNSAT Lower-Bound Prover
// ============================================================================
// Supports:
//  (a) Single-stride per layer (`max_total_strides == D` or explicit `single_stride=true`)
//  (b) Multi-stride rotation-budgeted (`max_total_strides <= K`, i.e., `R <= 2*K`)
//  (c) Directed (non-standard) OR standard comparators!
//  (d) Optional `map_b`-aligned stride minimization for Median(32/64/128/256)!
//  (e) Prefixes: `none`, `hc`, `s4`, `s4-std`, `s8`, `s8-std`, `s2`
//  (f) Exact CEGIS loop for ANY N (for N<=12 can also be 1-shot all-inputs or fast CEGIS;
//      note: CEGIS is 100% sound for BOTH SAT and UNSAT! If CEGIS returns UNSAT on a subset
//      of inputs, it is a MATHEMATICALLY COMPLETE UNSAT PROOF over ALL 2^N inputs!)

struct CkksSatConfig {
    int N = 16;
    Task task;
    int D = 9;
    int max_strides = 13; // R <= 2 * max_strides
    bool std_only = false;
    bool single_stride = false; // forces <= 1 stride per layer
    bool mapb_aligned = false;  // counts union of forward strides and map_b strides!
    string prefix = "none";
    double timeout_sec = 60.0;
    int init_w = 0; // 0 = auto (all for N<=10, 8 for N>10)
    string out_file = "";
};

inline int map_b_wire(int N, int x) {
    return ((N - 2 - (x & ~1)) | (x & 1));
}

vector<vector<CE>> build_ckks_prefix(int N, const string& pref) {
    vector<vector<CE>> p;
    if (pref == "none" || pref == "free") return p;
    if (pref == "hc") {
        assert((N & (N - 1)) == 0);
        for (int d = 1; d < N; d <<= 1) {
            vector<CE> ly;
            for (int i = 0; i < N; ++i) {
                if ((i & d) == 0) ly.push_back({i, i + d});
            }
            p.push_back(ly);
        }
        return p;
    }
    if (pref == "s2") {
        vector<CE> ly;
        for (int i = 0; i + 1 < N; i += 2) {
            bool flip = (((i / 2) & 1) == 1);
            ly.push_back(flip ? CE{i + 1, i} : CE{i, i + 1});
        }
        p.push_back(ly);
        return p;
    }
    if (pref == "s4" || pref == "s4-std") {
        assert(N % 4 == 0);
        bool alt = (pref == "s4");
        vector<pair<int, vector<int>>> tpl = {{1, {0, 2}}, {2, {0, 1}}, {1, {1}}};
        for (auto& [d, los] : tpl) {
            vector<CE> ly;
            for (int b = 0; b < N / 4; ++b) {
                bool desc = alt && (b & 1);
                for (int lo : los) {
                    int a = 4 * b + lo, c = a + d;
                    ly.push_back(desc ? CE{c, a} : CE{a, c});
                }
            }
            p.push_back(ly);
        }
        return p;
    }
    if (pref == "s8" || pref == "s8-std") {
        assert(N % 8 == 0);
        bool alt = (pref == "s8");
        // Bitonic-8 (6 layers, 1 stride per layer: 1, 2, 1, 4, 2, 1)
        vector<vector<pair<int, int>>> b8 = {
            {{0,1},{3,2},{4,5},{7,6}},
            {{0,2},{1,3},{6,4},{7,5}},
            {{0,1},{2,3},{5,4},{7,6}},
            {{0,4},{1,5},{2,6},{3,7}},
            {{0,2},{1,3},{4,6},{5,7}},
            {{0,1},{2,3},{4,5},{6,7}},
        };
        for (auto& ly_tpl : b8) {
            vector<CE> ly;
            for (int b = 0; b < N / 8; ++b) {
                bool desc = alt && (b & 1);
                for (auto [u, v] : ly_tpl) {
                    int a = 8 * b + u, c = 8 * b + v;
                    ly.push_back(desc ? CE{c, a} : CE{a, c});
                }
            }
            p.push_back(ly);
        }
        return p;
    }
    if (pref == "s3") {
        // 3-wire blocks (for N=12, 24)
        assert(N % 3 == 0);
        vector<pair<int,int>> tpl = {{0,1},{1,2},{0,1}};
        for (auto [u, v] : tpl) {
            vector<CE> ly;
            for (int b = 0; b < N / 3; ++b) {
                bool desc = (b & 1);
                int a = 3 * b + u, c = 3 * b + v;
                ly.push_back(desc ? CE{c, a} : CE{a, c});
            }
            p.push_back(ly);
        }
        return p;
    }
    cerr << "Unknown prefix: " << pref << "\n";
    exit(1);
}

// Compute all distinct post-prefix binary vectors for small N or sample for larger N
vector<uint64_t> collect_initial_witnesses(int N, const Task& task, const vector<vector<CE>>& pref, int max_w = 128) {
    vector<CE> pflat;
    for (const auto& ly : pref) for (const auto& g : ly) pflat.push_back(g);

    unordered_set<uint64_t> seen;
    vector<uint64_t> out;

    if (N <= 12) {
        // Exact enumeration of ALL 2^N inputs, deduplicated after prefix!
        uint64_t tot = 1ULL << N;
        for (uint64_t x = 0; x < tot; ++x) {
            uint64_t y = eval_net_u64(x, pflat);
            if (!check_output_u64(N, task, x, y)) {
                if (seen.insert(y).second) out.push_back(y);
            }
        }
        return out;
    }

    // For N > 12: if prefix is s4/s8/hc, enumerate structured or random post-prefix states!
    mt19937_64 rng(12345);
    // For s8 with N=16, there are only 9*9 = 81 post-prefix vectors TOTAL!
    if (N == 16 && (pref.size() == 6 || pref.size() == 4 || pref.size() == 3)) {
        // Enumerate all 2^16 = 65536 inputs (takes < 1ms!) to get ALL distinct failing post-prefix states!
        for (uint64_t x = 0; x < 65536ULL; ++x) {
            uint64_t y = eval_net_u64(x, pflat);
            if (!check_output_u64(N, task, x, y)) {
                if (seen.insert(y).second) out.push_back(y);
            }
        }
        // If small enough (<= 160), keep all for instant 1-shot SAT/UNSAT! Otherwise pick diverse subset for CEGIS!
        if ((int)out.size() <= max_w) return out;
        shuffle(out.begin(), out.end(), rng);
        out.resize(max_w);
        return out;
    }

    // General N > 12: sample failing states across critical weights
    for (int iter = 0; iter < 50000 && (int)out.size() < max_w; ++iter) {
        int w = 1 + (int)(rng() % (N - 1));
        if (task.kind == TaskKind::Median) {
            int m = N / 2;
            w = (N & 1) ? (m + (iter & 1)) : (m - 1 + (iter % 3));
        } else if (task.kind == TaskKind::TopK || task.kind == TaskKind::SortedTopK) {
            w = 1 + (int)(rng() % min(N - 1, task.param + 2));
        }
        uint64_t x = 0;
        vector<int> idx(N);
        iota(idx.begin(), idx.end(), 0);
        for (int i = 0; i < w; ++i) {
            int j = i + (int)(rng() % (N - i));
            swap(idx[i], idx[j]);
            x |= (1ULL << idx[i]);
        }
        uint64_t y = eval_net_u64(x, pflat);
        if (!check_output_u64(N, task, x, y)) {
            if (seen.insert(y).second) out.push_back(y);
        }
    }
    return out;
}

struct TimeoutTerminator : public CaDiCaL::Terminator {
    chrono::steady_clock::time_point deadline;
    explicit TimeoutTerminator(chrono::steady_clock::time_point d) : deadline(d) {}
    bool terminate() override {
        return chrono::steady_clock::now() >= deadline;
    }
};

// Returns: 1 = SAT (found valid network, written to out_layers), 0 = PROVEN UNSAT, -1 = TIMEOUT
int run_ckks_sat(const CkksSatConfig& cfg, vector<vector<CE>>& out_layers) {
    int N = cfg.N;
    auto pref = build_ckks_prefix(N, cfg.prefix);
    int D_pref = (int)pref.size();
    int D_rem = cfg.D - D_pref;
    if (D_rem < 0) return 0;

    // Count strides used in prefix
    int pref_strides = 0;
    for (const auto& ly : pref) {
        set<int> ds;
        for (const auto& g : ly) {
            ds.insert(abs(g.a - g.b));
            if (cfg.mapb_aligned) {
                ds.insert(abs(map_b_wire(N, g.a) - map_b_wire(N, g.b)));
            }
        }
        pref_strides += (int)ds.size();
    }
    int rem_stride_budget = cfg.max_strides - pref_strides;
    if (rem_stride_budget < 0) return 0;

    auto t0 = chrono::steady_clock::now();
    auto deadline = t0 + chrono::milliseconds((long long)(cfg.timeout_sec * 1000.0));

    // Build persistent incremental CaDiCaL solver!
    CaDiCaL::Solver s;
    s.set("quiet", 1);
    TimeoutTerminator term{deadline};
    s.connect_terminator(&term);

    int nv = 0;
    // Decision variables for each remaining layer l in 0..D_rem-1:
    // For every pair (i < j):
    //   asc[l][i][j] : wire i gets min, wire j gets max
    //   desc[l][i][j] (if !std_only): wire i gets max, wire j gets min
    //   used_wire[l][w] : wire w participates in some comparator in layer l
    //   stride_used[l][d] (d in 1..N-1): stride d is active in layer l
    vector<vector<vector<int>>> asc(D_rem, vector<vector<int>>(N, vector<int>(N, 0)));
    vector<vector<vector<int>>> desc(D_rem, vector<vector<int>>(N, vector<int>(N, 0)));
    vector<vector<int>> s_used(D_rem, vector<int>(N, 0));

    for (int l = 0; l < D_rem; ++l) {
        for (int i = 0; i < N; ++i) {
            for (int j = i + 1; j < N; ++j) {
                asc[l][i][j] = ++nv;
                if (!cfg.std_only) desc[l][i][j] = ++nv;
            }
        }
        for (int d = 1; d < N; ++d) s_used[l][d] = ++nv;

        // Disjointness: each wire used by at most 1 comparator in layer l
        for (int w = 0; w < N; ++w) {
            vector<int> inc;
            for (int u = 0; u < N; ++u) {
                if (u == w) continue;
                int a = min(u, w), b = max(u, w);
                inc.push_back(asc[l][a][b]);
                if (!cfg.std_only) inc.push_back(desc[l][a][b]);
            }
            if (inc.size() <= 6) {
                for (size_t a = 0; a < inc.size(); ++a)
                    for (size_t b = a + 1; b < inc.size(); ++b) {
                        s.add(-inc[a]); s.add(-inc[b]); s.add(0);
                    }
            } else {
                add_sinz_atmost(s, nv, inc, 1);
            }
        }

        // Link comparator variables to stride_used[l][d]
        for (int i = 0; i < N; ++i) {
            for (int j = i + 1; j < N; ++j) {
                int d = j - i;
                s.add(-asc[l][i][j]); s.add(s_used[l][d]); s.add(0);
                if (!cfg.std_only) {
                    s.add(-desc[l][i][j]); s.add(s_used[l][d]); s.add(0);
                }
                if (cfg.mapb_aligned) {
                    int dm = abs(map_b_wire(N, i) - map_b_wire(N, j));
                    if (dm != d) {
                        s.add(-asc[l][i][j]); s.add(s_used[l][dm]); s.add(0);
                        if (!cfg.std_only) {
                            s.add(-desc[l][i][j]); s.add(s_used[l][dm]); s.add(0);
                        }
                    }
                }
            }
        }

        // If single_stride: at most 1 stride per layer!
        if (cfg.single_stride) {
            for (int d1 = 1; d1 < N; ++d1)
                for (int d2 = d1 + 1; d2 < N; ++d2) {
                    s.add(-s_used[l][d1]); s.add(-s_used[l][d2]); s.add(0);
                }
        }
    }

    // Global stride budget across remaining layers
    if (!cfg.single_stride && rem_stride_budget < D_rem * (N - 1)) {
        vector<int> all_s;
        for (int l = 0; l < D_rem; ++l)
            for (int d = 1; d < N; ++d)
                all_s.push_back(s_used[l][d]);
        add_sinz_atmost(s, nv, all_s, rem_stride_budget);
    }

    // Symmetry breaking for free prefix: if prefix=="none" and task==Sort and !mapb_aligned,
    // no extra symmetry breaking needed (we want 100% sound UNSAT proofs!).

    // Helper: add witness x (post-prefix state!) into the incremental SAT solver
    // Encode the monotone propagation of post-prefix vector y0 through the D_rem layers!
    auto add_witness_to_sat = [&](uint64_t y0) {
        int w_ones = __builtin_popcountll(y0);
        // Track wire values at each layer 0..D_rem
        // Layer 0 is constant y0!
        vector<vector<int>> val(D_rem + 1, vector<int>(N, 0));
        for (int l = 1; l <= D_rem; ++l)
            for (int i = 0; i < N; ++i)
                val[l][i] = ++nv;

        auto lit_in = [&](int l, int i) -> int {
            if (l == 0) return ((y0 >> i) & 1ULL) ? 1 : -1; // sentinel handled below
            return val[l][i];
        };

        auto add_cl = [&](const vector<int>& cl) {
            // Check for constant true (INT_MAX) or constant false (INT_MIN)
            vector<int> out;
            for (int x : cl) {
                if (x == INT_MAX) return; // satisfied
                if (x == INT_MIN) continue; // false literal
                out.push_back(x);
            }
            for (int x : out) s.add(x);
            s.add(0);
        };

        for (int l = 0; l < D_rem; ++l) {
            auto in_t = [&](int i) -> int {
                if (l == 0) return ((y0 >> i) & 1ULL) ? INT_MAX : INT_MIN;
                return val[l][i];
            };
            auto in_f = [&](int i) -> int {
                if (l == 0) return ((y0 >> i) & 1ULL) ? INT_MIN : INT_MAX;
                return -val[l][i];
            };

            // For every wire i:
            // If no gate touches i: val[l+1][i] == val[l][i]
            // We can express:
            //   1) If asc[l][i][j]: val[l+1][i] = min(in[i], in[j]), val[l+1][j] = max(in[i], in[j])
            //   2) If desc[l][i][j]: val[l+1][i] = max(in[i], in[j]), val[l+1][j] = min(in[i], in[j])
            //   3) If unused[l][i]: val[l+1][i] = in[i]
            // Notice: to avoid creating unused[l][i] vars, the clause:
            //   (in_f(i) v val[l+1][i] v OR_{j>i} asc[l][i][j] v OR_{j<i} desc[l][j][i])  [1 can only drop to 0 via min-port!]
            //   (in_t(i) v -val[l+1][i] v OR_{j<i} asc[l][j][i] v OR_{j>i} desc[l][i][j]) [0 can only rise to 1 via max-port!]
            // THAT'S SO COMPACT AND EXACT! Verify:
            //  - If wire i is unused: both clauses force val[l+1][i] == in[i]!
            //  - If wire i is min-port of gate g=(i,j):
            //      g -> (-val[l+1][i] v in_t(i)), g -> (-val[l+1][i] v in_t(j)), g -> (val[l+1][i] v in_f(i) v in_f(j))
            //      Check the persistence clauses:
            //      - 1->0 clause has `g` in it so it's satisfied when g=1!
            //      - 0->1 clause does NOT have `g`: it says (in_t(i) v -val[l+1][i] v ...), which is STILL TRUE because min-port cannot rise 0->1!
            //  - If wire i is max-port of gate g=(i,j):
            //      g -> (val[l+1][i] v in_f(i)), g -> (val[l+1][i] v in_f(j)), g -> (-val[l+1][i] v in_t(i) v in_t(j))
            //      - 0->1 clause has `g` so satisfied!
            //      - 1->0 clause says (in_f(i) v val[l+1][i] v ...), STILL TRUE because max-port cannot drop 1->0!
            for (int i = 0; i < N; ++i) {
                vector<int> drop_cl = {in_f(i), val[l + 1][i]};
                vector<int> rise_cl = {in_t(i), -val[l + 1][i]};
                for (int j = 0; j < N; ++j) {
                    if (j == i) continue;
                    if (i < j) {
                        drop_cl.push_back(asc[l][i][j]);
                        if (!cfg.std_only) rise_cl.push_back(desc[l][i][j]);
                    } else {
                        rise_cl.push_back(asc[l][j][i]);
                        if (!cfg.std_only) drop_cl.push_back(desc[l][j][i]);
                    }
                }
                add_cl(drop_cl);
                add_cl(rise_cl);
            }
            for (int i = 0; i < N; ++i) {
                for (int j = i + 1; j < N; ++j) {
                    int ga = asc[l][i][j];
                    // asc: i = min, j = max
                    add_cl({-ga, -val[l + 1][i], in_t(i)});
                    add_cl({-ga, -val[l + 1][i], in_t(j)});
                    add_cl({-ga, val[l + 1][i], in_f(i), in_f(j)});
                    add_cl({-ga, val[l + 1][j], in_f(i)});
                    add_cl({-ga, val[l + 1][j], in_f(j)});
                    add_cl({-ga, -val[l + 1][j], in_t(i), in_t(j)});

                    if (!cfg.std_only) {
                        int gd = desc[l][i][j];
                        // desc: i = max, j = min
                        add_cl({-gd, val[l + 1][i], in_f(i)});
                        add_cl({-gd, val[l + 1][i], in_f(j)});
                        add_cl({-gd, -val[l + 1][i], in_t(i), in_t(j)});
                        add_cl({-gd, -val[l + 1][j], in_t(i)});
                        add_cl({-gd, -val[l + 1][j], in_t(j)});
                        add_cl({-gd, val[l + 1][j], in_f(i), in_f(j)});
                    }
                }
            }
        }

        // Output correctness constraints on val[D_rem][0..N-1] for weight w_ones!
        const auto& outv = val[D_rem];
        if (cfg.task.kind == TaskKind::Sort) {
            for (int i = 0; i < N - w_ones; ++i) { s.add(-outv[i]); s.add(0); }
            for (int i = N - w_ones; i < N; ++i) { s.add(outv[i]); s.add(0); }
        } else if (cfg.task.kind == TaskKind::TopK) {
            int K = cfg.task.param;
            if (w_ones <= K) {
                for (int i = 0; i < N - K; ++i) { s.add(-outv[i]); s.add(0); }
            } else {
                for (int i = N - K; i < N; ++i) { s.add(outv[i]); s.add(0); }
            }
        } else if (cfg.task.kind == TaskKind::SortedTopK) {
            int K = cfg.task.param;
            if (w_ones <= K) {
                for (int i = 0; i < N - w_ones; ++i) { s.add(-outv[i]); s.add(0); }
                for (int i = N - w_ones; i < N; ++i) { s.add(outv[i]); s.add(0); }
            } else {
                for (int i = N - K; i < N; ++i) { s.add(outv[i]); s.add(0); }
            }
        } else if (cfg.task.kind == TaskKind::Trimmed) {
            int T = cfg.task.param;
            if (w_ones <= T) {
                for (int i = 0; i < N - T; ++i) { s.add(-outv[i]); s.add(0); }
            } else if (w_ones >= N - T) {
                for (int i = T; i < N; ++i) { s.add(outv[i]); s.add(0); }
            } else {
                for (int i = 0; i < T; ++i) { s.add(-outv[i]); s.add(0); }
                for (int i = N - T; i < N; ++i) { s.add(outv[i]); s.add(0); }
            }
        } else if (cfg.task.kind == TaskKind::Median) {
            int mid = N / 2;
            if (N & 1) {
                if (w_ones <= mid) { s.add(-outv[mid]); s.add(0); }
                else { s.add(outv[mid]); s.add(0); }
            } else {
                if (w_ones <= mid - 1) {
                    s.add(-outv[mid - 1]); s.add(0);
                    s.add(-outv[mid]); s.add(0);
                } else if (w_ones >= mid + 1) {
                    s.add(outv[mid - 1]); s.add(0);
                    s.add(outv[mid]); s.add(0);
                } else {
                    // w_ones == mid => {outv[mid-1], outv[mid]} == {0, 1}
                    s.add(outv[mid - 1]); s.add(outv[mid]); s.add(0);
                    s.add(-outv[mid - 1]); s.add(-outv[mid]); s.add(0);
                }
            }
        } else if (cfg.task.kind == TaskKind::Quantile) {
            int q = cfg.task.param;
            if (w_ones <= N - q - 1) { s.add(-outv[q]); s.add(0); }
            else { s.add(outv[q]); s.add(0); }
        }
    };

    // Initial witness pool
    int max_init = (cfg.init_w > 0) ? cfg.init_w : (N <= 10 ? 4096 : 8);
    auto init_w = collect_initial_witnesses(N, cfg.task, pref, max_init);
    if (N <= 12 && (int)init_w.size() > max_init) {
        mt19937_64 rng_w(99);
        shuffle(init_w.begin(), init_w.end(), rng_w);
        init_w.resize(max_init);
    }
    unordered_set<uint64_t> added_w;
    for (uint64_t y0 : init_w) {
        if (added_w.insert(y0).second) add_witness_to_sat(y0);
    }

    vector<CE> pref_flat;
    for (const auto& ly : pref) for (const auto& g : ly) pref_flat.push_back(g);

    int cegis_round = 0;
    while (true) {
        cegis_round++;
        int res = s.solve();
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (res == 20) {
            cout << fixed << setprecision(2) << "[CKKS-SAT] PROVEN UNSAT (" << dt << "s, rounds=" << cegis_round
                 << ", witnesses=" << added_w.size() << ") N=" << N << " task=" << cfg.task.name()
                 << " D=" << cfg.D << " maxR=" << (2 * cfg.max_strides)
                 << " std=" << cfg.std_only << " pref=" << cfg.prefix
                 << (cfg.mapb_aligned ? " mapb-aligned" : "") << "\n" << flush;
            return 0;
        }
        if (res != 10) {
            cout << fixed << setprecision(2) << "[CKKS-SAT] TIMEOUT (" << dt << "s, rounds=" << cegis_round
                 << ", witnesses=" << added_w.size() << ") N=" << N << " task=" << cfg.task.name()
                 << " D=" << cfg.D << " maxR=" << (2 * cfg.max_strides) << "\n" << flush;
            return -1;
        }

        // Extract candidate network
        vector<vector<CE>> cand_layers = pref;
        vector<CE> cand_flat = pref_flat;
        for (int l = 0; l < D_rem; ++l) {
            vector<CE> ly;
            for (int i = 0; i < N; ++i) {
                for (int j = i + 1; j < N; ++j) {
                    if (s.val(asc[l][i][j]) > 0) {
                        ly.push_back({i, j});
                        cand_flat.push_back({i, j});
                    } else if (!cfg.std_only && s.val(desc[l][i][j]) > 0) {
                        ly.push_back({j, i});
                        cand_flat.push_back({j, i});
                    }
                }
            }
            cand_layers.push_back(ly);
        }

        // Verify candidate across ALL 2^N inputs!
        auto cex = verify_exact_sat(N, cfg.task, cand_flat, 8);
        if (cex.empty()) {
            out_layers = cand_layers;
            int R = ckks_rotations_of_layers(cand_layers);
            int R_mapb = 0;
            for (const auto& ly : cand_layers) {
                set<int> ds;
                for (const auto& g : ly) {
                    ds.insert(abs(g.a - g.b));
                    ds.insert(abs(map_b_wire(N, g.a) - map_b_wire(N, g.b)));
                }
                R_mapb += 2 * (int)ds.size();
            }
            cout << fixed << setprecision(2) << "[CKKS-SAT] SAT & 2^" << N << " VERIFIED! (" << dt
                 << "s, rounds=" << cegis_round << ", witnesses=" << added_w.size() << ") N=" << N
                 << " task=" << cfg.task.name() << " D=" << cand_layers.size()
                 << " R=" << R << (cfg.mapb_aligned ? (" R_mapb=" + to_string(R_mapb)) : "")
                 << " L=" << cand_flat.size() << "\n" << flush;
            if (!cfg.out_file.empty()) {
                save_ckks_json(cfg.out_file, N, cfg.task, cand_layers, cfg.std_only, cfg.prefix);
            }
            return 1;
        }

        // Add post-prefix images of counterexamples
        int newly = 0;
        for (uint64_t cx : cex) {
            uint64_t y0 = eval_net_u64(cx, pref_flat);
            if (added_w.insert(y0).second) {
                add_witness_to_sat(y0);
                newly++;
            }
        }
        if (newly == 0) {
            cerr << "CEGIS bug: counterexample already in witness set!\n";
            exit(3);
        }
        if (chrono::steady_clock::now() >= deadline) {
            cout << "[CKKS-SAT] TIMEOUT during CEGIS\n" << flush;
            return -1;
        }
    }
}

// ============================================================================
// CLI Entrypoint
// ============================================================================

int main(int argc, char** argv) {
    if (argc < 2) {
        cerr << "Usage:\n"
             << "  fhe_pillar4_synth verify <task> <file.json> [--prune-out out.json]\n"
             << "  fhe_pillar4_synth obliv-opt <task> <N> <sec> [--seed f] [--max-depth D] [--target-L L] [--rng S] [--out out.json]\n"
             << "  fhe_pillar4_synth ckks-sat <task> <N> <D> <max_strides> [--std] [--single] [--mapb] [--prefix P] [--timeout S] [--out out.json]\n";
        return 1;
    }

    string mode = argv[1];
    if (mode == "verify") {
        Task task = parse_task(argv[2]);
        string path = argv[3];
        string prune_out = "";
        for (int i = 4; i < argc; ++i) {
            if (string(argv[i]) == "--prune-out" && i + 1 < argc) prune_out = argv[++i];
        }
        auto ln = load_json_net(path);
        auto t0 = chrono::steady_clock::now();
        auto cex = verify_exact_sat(ln.N, task, ln.nw, 1);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (!cex.empty()) {
            cout << "FAIL " << path << " (" << dt << "s) cex=0x" << hex << cex[0] << dec << "\n";
            return 2;
        }
        auto st = analyze_half_ce(ln.N, task, ln.nw);
        int R = ckks_rotations_of_layers(ln.layers);
        cout << fixed << setprecision(3) << "VALID " << path << " N=" << ln.N << " task=" << task.name()
             << " L=" << st.L << " D=" << st.D << " F=" << st.full_ce << " H=" << st.half_ce
             << " dead=" << st.dead_ce << " CMUX=" << st.cmux_cost << " R=" << R
             << " (" << dt << "s UNSAT)\n";
        if (!prune_out.empty()) {
            auto pruned = prune_dead_gates(ln.N, task, ln.nw);
            assert(verify_exact_sat(ln.N, task, pruned, 1).empty());
            save_oblivious_json(prune_out, ln.N, task, pruned);
        }
        return 0;
    }

    if (mode == "obliv-opt") {
        OblivOptConfig cfg;
        cfg.task = parse_task(argv[2]);
        cfg.N = stoi(argv[3]);
        cfg.time_sec = stod(argv[4]);
        for (int i = 5; i < argc; ++i) {
            string a = argv[i];
            if (a == "--seed" && i + 1 < argc) cfg.seed_file = argv[++i];
            else if (a == "--max-depth" && i + 1 < argc) cfg.max_D = stoi(argv[++i]);
            else if (a == "--target-L" && i + 1 < argc) cfg.target_L = stoi(argv[++i]);
            else if (a == "--rng" && i + 1 < argc) cfg.seed = stoull(argv[++i]);
            else if (a == "--out" && i + 1 < argc) cfg.out_file = argv[++i];
        }
        run_obliv_opt(cfg);
        return 0;
    }

    if (mode == "ckks-sat") {
        CkksSatConfig cfg;
        cfg.task = parse_task(argv[2]);
        cfg.N = stoi(argv[3]);
        cfg.D = stoi(argv[4]);
        cfg.max_strides = stoi(argv[5]);
        for (int i = 6; i < argc; ++i) {
            string a = argv[i];
            if (a == "--std") cfg.std_only = true;
            else if (a == "--single") cfg.single_stride = true;
            else if (a == "--mapb") cfg.mapb_aligned = true;
            else if (a == "--prefix" && i + 1 < argc) cfg.prefix = argv[++i];
            else if (a == "--timeout" && i + 1 < argc) cfg.timeout_sec = stod(argv[++i]);
            else if (a == "--init-w" && i + 1 < argc) cfg.init_w = stoi(argv[++i]);
            else if (a == "--out" && i + 1 < argc) cfg.out_file = argv[++i];
        }
        vector<vector<CE>> layers;
        int rc = run_ckks_sat(cfg, layers);
        return (rc == 1) ? 0 : (rc == 0 ? 20 : 124);
    }

    cerr << "Unknown mode: " << mode << "\n";
    return 1;
}
