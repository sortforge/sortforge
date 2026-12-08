// Window-Forge: Precondition-Aware 1D / 2D / 3D & Joint Multi-Pixel Sliding-Window
// Median Network Synthesizer, Exact CaDiCaL Lower-Bound Prover, Half-CE Pruner,
// Active-Witness AVX2 GLS/SA Optimizer, and Exact Exhaustive / CaDiCaL UNSAT Verifier.
//
// Build:
//   g++ -O3 -march=native -std=c++20 -Ithird_party/cadical/src \
//       scripts/window_synth.cpp third_party/cadical/build/libcadical.a -lpthread -o /tmp/window_synth

#include <immintrin.h>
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
// Core types & PRNG
// ============================================================================
struct CE {
    int i, j; // standard form: i < j
    bool operator==(const CE& o) const { return i == o.i && j == o.j; }
    bool operator<(const CE& o) const { return i != o.i ? i < o.i : j < o.j; }
};

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed = 0x9e3779b97f4a7c15ULL) : s(seed | 1ULL) {}
    inline uint64_t next() {
        s += 0x9e3779b97f4a7c15ULL;
        uint64_t z = s;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    inline int randint(int bound) {
        return (int)(((__uint128_t)next() * (__uint128_t)bound) >> 64);
    }
    inline double uniform() {
        return (next() >> 11) * (1.0 / 9007199254740992.0);
    }
};

// Arbitrary-width binary state (up to 128 wires)
struct State {
    uint64_t lo = 0, hi = 0;
    inline bool get(int w) const {
        return w < 64 ? ((lo >> w) & 1ULL) != 0 : ((hi >> (w - 64)) & 1ULL) != 0;
    }
    inline void set(int w) {
        if (w < 64) lo |= (1ULL << w);
        else hi |= (1ULL << (w - 64));
    }
    inline int popcount() const {
        return __builtin_popcountll(lo) + __builtin_popcountll(hi);
    }
    bool operator==(const State& o) const { return lo == o.lo && hi == o.hi; }
    bool operator<(const State& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }
};

struct StateHash {
    size_t operator()(const State& s) const {
        uint64_t x = s.lo ^ (s.hi * 0x9e3779b97f4a7c15ULL);
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        return (size_t)(x ^ (x >> 27));
    }
};

// ============================================================================
// Window Task Definition
// ============================================================================
struct OutputSpec {
    vector<int> window; // odd-sized subset of wires for Median, or empty if SortedAll
    int rank;           // 0-indexed rank (for odd |window|=2m+1, median has rank m, i.e., 1 iff popcount >= m+1)
    string label;
};

struct WindowTask {
    string name;
    string family; // "2d", "joint2d", "3d", "joint3d", "1d", "1d_sort"
    int n = 0;
    vector<vector<int>> runs;     // sorted ascending wire runs
    vector<OutputSpec> outputs;   // median outputs (empty if sort_all)
    bool sort_all = false;        // true for 1D sorted-window update (W-1 sorted + 1 new -> W sorted)
    __uint128_t total_states = 1;

    static WindowTask make(const string& name) {
        WindowTask t;
        t.name = name;
        if (name == "2D_3x3" || name == "2D_5x5" || name == "2D_7x7" || name == "2D_9x9") {
            int k = name[3] - '0';
            t.family = "2d";
            t.n = k * k;
            t.total_states = 1;
            for (int c = 0; c < k; c++) {
                vector<int> run;
                for (int r = 0; r < k; r++) run.push_back(c * k + r);
                t.runs.push_back(run);
                t.total_states *= (k + 1);
            }
            vector<int> all(t.n);
            iota(all.begin(), all.end(), 0);
            t.outputs.push_back({all, t.n / 2, "med"});
        } else if (name.rfind("Joint", 0) == 0 && name.find("3x3x3") == string::npos) {
            // Joint2_3x3, Joint4_3x3, Joint2_5x5, Joint2_7x7
            size_t u = name.find('_');
            int P = stoi(name.substr(5, u - 5));
            int k = name[u + 1] - '0';
            int cols = k + P - 1;
            t.family = "joint2d";
            t.n = cols * k;
            t.total_states = 1;
            for (int c = 0; c < cols; c++) {
                vector<int> run;
                for (int r = 0; r < k; r++) run.push_back(c * k + r);
                t.runs.push_back(run);
                t.total_states *= (k + 1);
            }
            for (int p = 0; p < P; p++) {
                vector<int> win;
                for (int c = p; c < p + k; c++)
                    for (int r = 0; r < k; r++) win.push_back(c * k + r);
                t.outputs.push_back({win, (k * k) / 2, "med" + to_string(p)});
            }
        } else if (name == "3D_3x3x3") {
            t.family = "3d";
            t.n = 27;
            t.total_states = 1;
            for (int p = 0; p < 9; p++) {
                t.runs.push_back({3 * p, 3 * p + 1, 3 * p + 2});
                t.total_states *= 4;
            }
            vector<int> all(27);
            iota(all.begin(), all.end(), 0);
            t.outputs.push_back({all, 13, "med"});
        } else if (name == "Joint2_3x3x3") {
            // 4x3 grid of z-pillars of height 3 = 12 pillars = 36 wires
            // Voxel 0: pillars 0..8 (wires 0..26), Voxel 1: pillars 3..11 (wires 9..35)
            t.family = "joint3d";
            t.n = 36;
            t.total_states = 1;
            for (int p = 0; p < 12; p++) {
                t.runs.push_back({3 * p, 3 * p + 1, 3 * p + 2});
                t.total_states *= 4;
            }
            vector<int> w0(27), w1(27);
            iota(w0.begin(), w0.end(), 0);
            iota(w1.begin(), w1.end(), 9);
            t.outputs.push_back({w0, 13, "med0"});
            t.outputs.push_back({w1, 13, "med1"});
        } else if (name.rfind("1D_W", 0) == 0) {
            // Formats: 1D_W5, 1D_W7, ..., 1D_W5_sort, 1D_W5_2new
            size_t u2 = name.find('_', 3);
            int W = stoi(name.substr(4, u2 == string::npos ? string::npos : u2 - 4));
            string suf = (u2 == string::npos) ? "" : name.substr(u2 + 1);
            t.n = W;
            if (suf == "sort") {
                t.family = "1d_sort";
                t.sort_all = true;
                vector<int> run(W - 1);
                iota(run.begin(), run.end(), 0);
                t.runs.push_back(run);
                t.runs.push_back({W - 1});
                t.total_states = (__uint128_t)W * 2;
            } else if (suf == "2new") {
                t.family = "1d";
                vector<int> run(W - 2);
                iota(run.begin(), run.end(), 0);
                t.runs.push_back(run);
                t.runs.push_back({W - 2});
                t.runs.push_back({W - 1});
                t.total_states = (__uint128_t)(W - 1) * 4;
                vector<int> all(W);
                iota(all.begin(), all.end(), 0);
                t.outputs.push_back({all, W / 2, "med"});
            } else {
                // Default 1D_W{W}: W-1 sorted + 1 new -> median
                t.family = "1d";
                vector<int> run(W - 1);
                iota(run.begin(), run.end(), 0);
                t.runs.push_back(run);
                t.runs.push_back({W - 1});
                t.total_states = (__uint128_t)W * 2;
                vector<int> all(W);
                iota(all.begin(), all.end(), 0);
                t.outputs.push_back({all, W / 2, "med"});
            }
        } else if (name.rfind("1D_Joint2_W", 0) == 0) {
            // W-1 sorted shared core (0..W-2) + 2 boundary elements (W-1, W)
            // Output 0 = med(core U {W-1}), Output 1 = med(core U {W})
            int W = stoi(name.substr(11));
            t.family = "1d";
            t.n = W + 1;
            vector<int> run(W - 1);
            iota(run.begin(), run.end(), 0);
            t.runs.push_back(run);
            t.runs.push_back({W - 1});
            t.runs.push_back({W});
            t.total_states = (__uint128_t)W * 4;
            vector<int> w0(W), w1(W);
            for (int i = 0; i < W - 1; i++) { w0[i] = i; w1[i] = i; }
            w0[W - 1] = W - 1;
            w1[W - 1] = W;
            t.outputs.push_back({w0, W / 2, "med0"});
            t.outputs.push_back({w1, W / 2, "med1"});
        } else if (name.rfind("MergeMed_", 0) == 0) {
            // MergeMed_A_B: sorted run of A + sorted run of B -> median (rank (A+B)/2)
            size_t u = name.find('_', 9);
            int A = stoi(name.substr(9, u - 9));
            int B = stoi(name.substr(u + 1));
            t.family = "merge_med";
            t.n = A + B;
            vector<int> rA(A), rB(B);
            iota(rA.begin(), rA.end(), 0);
            iota(rB.begin(), rB.end(), A);
            t.runs = {rA, rB};
            t.total_states = (__uint128_t)(A + 1) * (B + 1);
            vector<int> all(t.n);
            iota(all.begin(), all.end(), 0);
            t.outputs.push_back({all, t.n / 2, "med"});
        } else if (name.rfind("Core_", 0) == 0) {
            // Core_MxK_MidR: M sorted columns of height K -> sorted middle R order statistics
            // ranks: lo = (M*K - R)/2 .. lo + R - 1
            size_t x = name.find('x', 5);
            size_t u = name.find("_Mid", x);
            int M = stoi(name.substr(5, x - 5));
            int K = stoi(name.substr(x + 1, u - x - 1));
            int R = stoi(name.substr(u + 4));
            t.family = "joint_core";
            t.n = M * K;
            t.total_states = 1;
            for (int c = 0; c < M; c++) {
                vector<int> run;
                for (int r = 0; r < K; r++) run.push_back(c * K + r);
                t.runs.push_back(run);
                t.total_states *= (K + 1);
            }
            vector<int> all(t.n);
            iota(all.begin(), all.end(), 0);
            int lo = (t.n - R) / 2;
            for (int r = 0; r < R; r++) {
                t.outputs.push_back({all, lo + r, "r" + to_string(lo + r)});
            }
        } else if (name == "Branch_10_3x3") {
            // 10 sorted core wires + 3 sorted z-pillars of height 3 -> median of 19 (rank 9)
            t.family = "joint_branch";
            t.n = 19;
            vector<int> rC(10);
            iota(rC.begin(), rC.end(), 0);
            t.runs = {rC, {10, 11, 12}, {13, 14, 15}, {16, 17, 18}};
            t.total_states = (__uint128_t)11 * 4 * 4 * 4;
            vector<int> all(19);
            iota(all.begin(), all.end(), 0);
            t.outputs.push_back({all, 9, "med"});
        } else if (name == "MergeSort_5_5") {
            t.family = "merge_sort";
            t.n = 10;
            t.sort_all = true;
            t.runs = {{0,1,2,3,4}, {5,6,7,8,9}};
            t.total_states = 36;
        } else if (name == "MergeSort_7_7") {
            t.family = "merge_sort";
            t.n = 14;
            t.sort_all = true;
            t.runs = {{0,1,2,3,4,5,6}, {7,8,9,10,11,12,13}};
            t.total_states = 64;
        } else if (name == "MergeSort_3_3_3") {
            t.family = "merge_sort";
            t.n = 9;
            t.sort_all = true;
            t.runs = {{0,1,2}, {3,4,5}, {6,7,8}};
            t.total_states = 64;
        } else if (name == "Merge3_10_5_10") {
            // Antipodally symmetric: [0..9] (10), [10..14] (5), [15..24] (10) -> med on 12!
            t.family = "merge_multi";
            t.n = 25;
            vector<int> r0(10), r1(5), r2(10);
            iota(r0.begin(), r0.end(), 0);
            iota(r1.begin(), r1.end(), 10);
            iota(r2.begin(), r2.end(), 15);
            t.runs = {r0, r1, r2};
            t.total_states = 11ULL * 6ULL * 11ULL;
            vector<int> all(25); iota(all.begin(), all.end(), 0);
            t.outputs.push_back({all, 12, "med"});
        } else if (name == "Merge3_9_9_9") {
            // Antipodally symmetric: 3 sorted 9-runs -> med on 13!
            t.family = "merge_multi";
            t.n = 27;
            vector<int> r0(9), r1(9), r2(9);
            iota(r0.begin(), r0.end(), 0);
            iota(r1.begin(), r1.end(), 9);
            iota(r2.begin(), r2.end(), 18);
            t.runs = {r0, r1, r2};
            t.total_states = 1000;
            vector<int> all(27); iota(all.begin(), all.end(), 0);
            t.outputs.push_back({all, 13, "med"});
        } else if (name == "Merge4_14_14_14_7") {
            // 3 sorted 14-runs + 1 sorted 7-run -> med on 24!
            t.family = "merge_multi";
            t.n = 49;
            vector<int> r0(14), r1(14), r2(14), r3(7);
            iota(r0.begin(), r0.end(), 0);
            iota(r1.begin(), r1.end(), 14);
            iota(r2.begin(), r2.end(), 28);
            iota(r3.begin(), r3.end(), 42);
            t.runs = {r0, r1, r2, r3};
            t.total_states = 15ULL * 15ULL * 15ULL * 8ULL;
            vector<int> all(49); iota(all.begin(), all.end(), 0);
            t.outputs.push_back({all, 24, "med"});
        } else if (name.rfind("K_Joint2_", 0) == 0) {
            int S = stoi(name.substr(9));
            t.family = "joint_kernel";
            t.n = 3 * S + 1;
            vector<int> rC(S + 1), rA(S), rB(S);
            iota(rC.begin(), rC.end(), 0);
            iota(rA.begin(), rA.end(), S + 1);
            iota(rB.begin(), rB.end(), 2 * S + 1);
            t.runs = {rC, rA, rB};
            t.total_states = (__uint128_t)(S + 2) * (S + 1) * (S + 1);
            vector<int> w0, w1;
            w0.insert(w0.end(), rC.begin(), rC.end());
            w0.insert(w0.end(), rA.begin(), rA.end());
            w1.insert(w1.end(), rC.begin(), rC.end());
            w1.insert(w1.end(), rB.begin(), rB.end());
            t.outputs.push_back({w0, S, "med0"});
            t.outputs.push_back({w1, S, "med1"});
        } else {
            fprintf(stderr, "Unknown task: %s\n", name.c_str());
            exit(1);
        }
        return t;
    }

    int expected_out_bit(const State& s, int out_idx) const {
        const auto& os = outputs[out_idx];
        int ones = 0;
        for (int w : os.window) ones += s.get(w) ? 1 : 0;
        int sz = (int)os.window.size();
        // rank 0 = smallest, rank m = median of 2m+1 => bit is 1 iff ones >= sz - rank
        return ones >= (sz - os.rank) ? 1 : 0;
    }

    // Enumerate ALL precondition states (when total_states <= limit)
    vector<State> enum_all_states(size_t limit = 3000000) const {
        assert(total_states <= limit);
        vector<State> res;
        res.reserve((size_t)total_states);
        function<void(size_t, State)> dfs = [&](size_t r_idx, State cur) {
            if (r_idx == runs.size()) {
                res.push_back(cur);
                return;
            }
            const auto& run = runs[r_idx];
            int len = (int)run.size();
            dfs(r_idx + 1, cur);
            for (int ones = 1; ones <= len; ones++) {
                cur.set(run[len - ones]);
                dfs(r_idx + 1, cur);
            }
        };
        dfs(0, State{});
        return res;
    }

    // Enumerate CRITICAL precondition states (at least one output window has weight m or m+1)
    vector<State> enum_critical_states(size_t limit = 3000000) const {
        if (sort_all) return enum_all_states(limit);
        auto all = enum_all_states(limit);
        vector<State> crit;
        for (const auto& s : all) {
            bool is_c = false;
            for (const auto& os : outputs) {
                int ones = 0;
                for (int w : os.window) ones += s.get(w) ? 1 : 0;
                int thresh = (int)os.window.size() - os.rank; // m+1
                if (ones == thresh || ones == thresh - 1) {
                    is_c = true;
                    break;
                }
            }
            if (is_c) crit.push_back(s);
        }
        return crit;
    }

    // Sample random critical precondition state (works for any N, e.g. 2D_9x9!)
    State sample_critical(Rng& rng) const {
        for (int tries = 0; tries < 200; tries++) {
            // Pick a random output window and bias column weights toward threshold
            int oi = rng.randint((int)outputs.size());
            const auto& os = outputs[oi];
            int thresh = (int)os.window.size() - os.rank;
            int target = thresh - (rng.randint(2)); // m or m+1
            // Random walk on run weights
            vector<int> rw(runs.size());
            int cur_sum = 0;
            // Which runs belong to window oi?
            vector<uint8_t> in_win(runs.size(), 0);
            vector<uint8_t> w_in(n, 0);
            for (int w : os.window) w_in[w] = 1;
            vector<int> win_runs;
            for (size_t r = 0; r < runs.size(); r++) {
                rw[r] = rng.randint((int)runs[r].size() + 1);
                if (w_in[runs[r][0]]) {
                    in_win[r] = 1;
                    win_runs.push_back((int)r);
                    cur_sum += rw[r];
                }
            }
            int guard = 0;
            while (cur_sum != target && guard++ < 500) {
                int r = win_runs[rng.randint((int)win_runs.size())];
                int len = (int)runs[r].size();
                if (cur_sum < target && rw[r] < len) { rw[r]++; cur_sum++; }
                else if (cur_sum > target && rw[r] > 0) { rw[r]--; cur_sum--; }
            }
            if (cur_sum == target) {
                State s{};
                for (size_t r = 0; r < runs.size(); r++) {
                    int len = (int)runs[r].size();
                    for (int k = 0; k < rw[r]; k++) s.set(runs[r][len - 1 - k]);
                }
                return s;
            }
        }
        State s{};
        for (const auto& run : runs) {
            int ones = rng.randint((int)run.size() + 1);
            for (int k = 0; k < ones; k++) s.set(run[run.size() - 1 - k]);
        }
        return s;
    }

    bool same_run(int a, int b) const {
        for (const auto& r : runs) {
            bool ha = false, hb = false;
            for (int w : r) {
                if (w == a) ha = true;
                if (w == b) hb = true;
            }
            if (ha && hb) return true;
        }
        return false;
    }
};

// ============================================================================
// Network analysis, Half-CE pruning, Depth, and JSON I/O
// ============================================================================
struct PruneStats {
    vector<CE> pruned;
    vector<uint8_t> kind; // 1=min-only, 2=max-only, 3=full
    int L = 0;
    int D = 0;
    int F = 0;
    int H = 0;
    int H_min = 0;
    int H_max = 0;
    int ops = 0; // 2*F + H
};

static int compute_depth(int n, const vector<CE>& nw) {
    vector<int> wl(n, 0);
    int d = 0;
    for (auto c : nw) {
        int ly = max(wl[c.i], wl[c.j]) + 1;
        wl[c.i] = wl[c.j] = ly;
        d = max(d, ly);
    }
    return d;
}

static vector<vector<CE>> split_layers(int n, const vector<CE>& nw) {
    vector<int> wl(n, 0);
    vector<vector<CE>> layers;
    for (auto c : nw) {
        int ly = max(wl[c.i], wl[c.j]);
        if ((int)layers.size() <= ly) layers.resize(ly + 1);
        layers[ly].push_back(c);
        wl[c.i] = wl[c.j] = ly + 1;
    }
    for (auto& ly : layers) sort(ly.begin(), ly.end());
    return layers;
}

static PruneStats analyze_and_prune(int n, const vector<CE>& nw, const vector<int>& out_wires, bool sort_all = false) {
    vector<uint8_t> live(n, sort_all ? 1 : 0);
    if (!sort_all) {
        for (int w : out_wires) live[w] = 1;
    }
    vector<uint8_t> kinds(nw.size(), 0);
    for (int idx = (int)nw.size() - 1; idx >= 0; idx--) {
        int a = nw[idx].i, b = nw[idx].j;
        uint8_t la = live[a], lb = live[b];
        if (!la && !lb) {
            kinds[idx] = 0;
        } else {
            kinds[idx] = (la ? 1 : 0) | (lb ? 2 : 0);
            live[a] = 1;
            live[b] = 1;
        }
    }
    PruneStats st;
    for (size_t idx = 0; idx < nw.size(); idx++) {
        if (kinds[idx] != 0) {
            st.pruned.push_back(nw[idx]);
            st.kind.push_back(kinds[idx]);
            if (kinds[idx] == 3) st.F++;
            else {
                st.H++;
                if (kinds[idx] == 1) st.H_min++;
                else st.H_max++;
            }
        }
    }
    st.L = (int)st.pruned.size();
    st.D = compute_depth(n, st.pruned);
    st.ops = 2 * st.F + st.H;
    return st;
}

// Reorder pruned CEs into topological layers (preserves exact semantics & Half-CE kinds!)
static void save_window_json(
    const string& path,
    const WindowTask& task,
    const vector<CE>& nw_in,
    const vector<int>& out_wires,
    const string& proof_method,
    const string& notes = ""
) {
    auto st = analyze_and_prune(task.n, nw_in, out_wires, task.sort_all);
    // Split into layers while tracking each gate's kind via re-analysis on layered order
    auto layers = split_layers(task.n, st.pruned);
    vector<CE> flat;
    for (const auto& ly : layers) for (auto c : ly) flat.push_back(c);
    auto st2 = analyze_and_prune(task.n, flat, out_wires, task.sort_all);

    auto u128_str = [](__uint128_t v) {
        if (v == 0) return string("0");
        string s;
        while (v > 0) { s.push_back('0' + (int)(v % 10)); v /= 10; }
        reverse(s.begin(), s.end());
        return s;
    };

    ofstream out(path);
    if (!out) { fprintf(stderr, "Failed to write %s\n", path.c_str()); exit(1); }
    out << "{\n";
    out << "  \"task\": \"" << task.name << "\",\n";
    out << "  \"family\": \"" << task.family << "\",\n";
    out << "  \"N\": " << task.n << ",\n";
    out << "  \"L\": " << st2.L << ",\n";
    out << "  \"D\": " << st2.D << ",\n";
    out << "  \"full_ces\": " << st2.F << ",\n";
    out << "  \"half_ces\": " << st2.H << ",\n";
    out << "  \"half_min\": " << st2.H_min << ",\n";
    out << "  \"half_max\": " << st2.H_max << ",\n";
    out << "  \"ops_2F_plus_H\": " << st2.ops << ",\n";
    out << "  \"verified_states\": " << u128_str(task.total_states) << ",\n";
    out << "  \"proof_method\": \"" << proof_method << "\",\n";
    if (!notes.empty()) out << "  \"notes\": \"" << notes << "\",\n";
    out << "  \"output_wires\": [";
    for (size_t i = 0; i < out_wires.size(); i++) {
        if (i) out << ", ";
        out << out_wires[i];
    }
    out << "],\n";
    // Runs precondition
    out << "  \"sorted_runs\": [";
    for (size_t r = 0; r < task.runs.size(); r++) {
        if (r) out << ", ";
        out << "[";
        for (size_t k = 0; k < task.runs[r].size(); k++) {
            if (k) out << ",";
            out << task.runs[r][k];
        }
        out << "]";
    }
    out << "],\n";
    // Flat nw (compatible with sortforge network.rs)
    out << "  \"nw\": [\n";
    auto layers2 = split_layers(task.n, st2.pruned);
    for (size_t li = 0; li < layers2.size(); li++) {
        out << "    ";
        for (size_t gi = 0; gi < layers2[li].size(); gi++) {
            if (gi) out << ", ";
            out << "[" << layers2[li][gi].i << "," << layers2[li][gi].j << "]";
        }
        out << (li + 1 < layers2.size() ? ",\n" : "\n");
    }
    out << "  ],\n";
    // Pruned op kinds matching flat nw order ("F"=full, "min"=min-only, "max"=max-only)
    out << "  \"op_kinds\": [";
    for (size_t i = 0; i < st2.kind.size(); i++) {
        if (i) out << ",";
        out << (st2.kind[i] == 3 ? "\"F\"" : (st2.kind[i] == 1 ? "\"min\"" : "\"max\""));
    }
    out << "]\n";
    out << "}\n";
    out.close();
}

// ============================================================================
// Fast 256-way AVX2 Bit-Parallel Evaluator (supports arbitrary N <= 128!)
// ============================================================================
struct alignas(32) Vec256 {
    __m256i v;
    Vec256() : v(_mm256_setzero_si256()) {}
    Vec256(__m256i x) : v(x) {}
    operator __m256i() const { return v; }
};

struct PackedBatch256 {
    int n = 0;
    int num_states = 0;
    int num_blocks = 0; // ceil(num_states / 256)
    int num_outputs = 0;
    bool sort_all = false;
    // Layout: block b, wire w -> wires[b * n + w]
    vector<Vec256> wires;
    // Expected outputs: block b, out p -> exp_out[b * num_outputs + p]
    vector<Vec256> exp_out;
    // Valid lane mask for each block (for tail block)
    vector<Vec256> valid_mask;
    vector<State> raw_states;
};

static PackedBatch256 pack_states_avx2(const WindowTask& task, const vector<State>& states) {
    PackedBatch256 pb;
    pb.n = task.n;
    pb.num_states = (int)states.size();
    pb.num_blocks = (pb.num_states + 255) / 256;
    pb.num_outputs = task.sort_all ? task.n : (int)task.outputs.size();
    pb.sort_all = task.sort_all;
    pb.raw_states = states;
    pb.wires.assign((size_t)pb.num_blocks * pb.n, _mm256_setzero_si256());
    pb.exp_out.assign((size_t)pb.num_blocks * pb.num_outputs, _mm256_setzero_si256());
    pb.valid_mask.assign(pb.num_blocks, _mm256_setzero_si256());

    for (int b = 0; b < pb.num_blocks; b++) {
        alignas(32) uint64_t vm[4] = {0, 0, 0, 0};
        alignas(32) uint64_t wbuf[128][4];
        alignas(32) uint64_t ebuf[128][4];
        memset(wbuf, 0, sizeof(wbuf));
        memset(ebuf, 0, sizeof(ebuf));
        int base = b * 256;
        int cnt = min(256, pb.num_states - base);
        for (int k = 0; k < cnt; k++) {
            int lane = k >> 6;
            uint64_t bit = 1ULL << (k & 63);
            vm[lane] |= bit;
            const State& s = states[base + k];
            for (int w = 0; w < pb.n; w++) {
                if (s.get(w)) wbuf[w][lane] |= bit;
            }
            if (task.sort_all) {
                int ones = s.popcount();
                int zeros = pb.n - ones;
                for (int w = zeros; w < pb.n; w++) ebuf[w][lane] |= bit;
            } else {
                for (int p = 0; p < pb.num_outputs; p++) {
                    if (task.expected_out_bit(s, p)) ebuf[p][lane] |= bit;
                }
            }
        }
        pb.valid_mask[b] = _mm256_load_si256((const __m256i*)vm);
        for (int w = 0; w < pb.n; w++)
            pb.wires[(size_t)b * pb.n + w] = _mm256_load_si256((const __m256i*)wbuf[w]);
        for (int p = 0; p < pb.num_outputs; p++)
            pb.exp_out[(size_t)b * pb.num_outputs + p] = _mm256_load_si256((const __m256i*)ebuf[p]);
    }
    return pb;
}

static inline int popcnt256(__m256i v) {
    alignas(32) uint64_t a[4];
    _mm256_store_si256((__m256i*)a, v);
    return __builtin_popcountll(a[0]) + __builtin_popcountll(a[1]) +
           __builtin_popcountll(a[2]) + __builtin_popcountll(a[3]);
}

// Evaluate network on PackedBatch256, returning total error count across all outputs.
// If out_wires is empty (not fixed), picks best distinct output wires automatically (only for single-output fast path).
static int eval_batch_avx2(
    const PackedBatch256& pb,
    const vector<CE>& nw,
    const vector<int>& out_wires,
    vector<State>* out_cex = nullptr,
    int max_cex = 0
) {
    int total_err = 0;
    alignas(32) __m256i w[128];
    const int n = pb.n;
    const int nce = (int)nw.size();
    const CE* ce_ptr = nw.data();

    for (int b = 0; b < pb.num_blocks; b++) {
        const Vec256* src = &pb.wires[(size_t)b * n];
        memcpy(w, src, sizeof(Vec256) * n);
        for (int c = 0; c < nce; c++) {
            int i = ce_ptr[c].i, j = ce_ptr[c].j;
            __m256i a = w[i], bv = w[j];
            w[i] = _mm256_and_si256(a, bv);
            w[j] = _mm256_or_si256(a, bv);
        }
        __m256i vm = pb.valid_mask[b];
        __m256i any_bad = _mm256_setzero_si256();
        if (pb.sort_all) {
            for (int p = 0; p < n; p++) {
                __m256i diff = _mm256_and_si256(_mm256_xor_si256(w[p], pb.exp_out[(size_t)b * n + p]), vm);
                total_err += popcnt256(diff);
                any_bad = _mm256_or_si256(any_bad, diff);
            }
        } else {
            for (int p = 0; p < pb.num_outputs; p++) {
                __m256i diff = _mm256_and_si256(_mm256_xor_si256(w[out_wires[p]], pb.exp_out[(size_t)b * pb.num_outputs + p]), vm);
                total_err += popcnt256(diff);
                any_bad = _mm256_or_si256(any_bad, diff);
            }
        }
        if (out_cex && (int)out_cex->size() < max_cex && !_mm256_testz_si256(any_bad, any_bad)) {
            alignas(32) uint64_t bm[4];
            _mm256_store_si256((__m256i*)bm, any_bad);
            for (int lane = 0; lane < 4 && (int)out_cex->size() < max_cex; lane++) {
                uint64_t m = bm[lane];
                while (m && (int)out_cex->size() < max_cex) {
                    int bit = __builtin_ctzll(m);
                    m &= m - 1;
                    int idx = b * 256 + lane * 64 + bit;
                    if (idx < pb.num_states) out_cex->push_back(pb.raw_states[idx]);
                }
            }
        }
    }
    return total_err;
}

// Independently verify pruned Half-CE execution (only writes live outputs of each CE!)
static bool verify_pruned_half_ce_exhaustive(
    const WindowTask& task,
    const vector<CE>& nw,
    const vector<int>& out_wires,
    const PackedBatch256& pb
) {
    auto st = analyze_and_prune(task.n, nw, out_wires, task.sort_all);
    alignas(32) __m256i w[128];
    const int n = pb.n;
    for (int b = 0; b < pb.num_blocks; b++) {
        memcpy(w, &pb.wires[(size_t)b * n], sizeof(Vec256) * n);
        for (size_t c = 0; c < st.pruned.size(); c++) {
            int i = st.pruned[c].i, j = st.pruned[c].j;
            __m256i a = w[i], bv = w[j];
            if (st.kind[c] & 1) w[i] = _mm256_and_si256(a, bv);
            if (st.kind[c] & 2) w[j] = _mm256_or_si256(a, bv);
        }
        __m256i vm = pb.valid_mask[b];
        if (pb.sort_all) {
            for (int p = 0; p < n; p++) {
                __m256i diff = _mm256_and_si256(_mm256_xor_si256(w[p], pb.exp_out[(size_t)b * n + p]), vm);
                if (!_mm256_testz_si256(diff, diff)) return false;
            }
        } else {
            for (int p = 0; p < pb.num_outputs; p++) {
                __m256i diff = _mm256_and_si256(_mm256_xor_si256(w[out_wires[p]], pb.exp_out[(size_t)b * pb.num_outputs + p]), vm);
                if (!_mm256_testz_si256(diff, diff)) return false;
            }
        }
    }
    return true;
}

// ============================================================================
// Exact CaDiCaL Tseitin UNSAT Verifier & CEGAR Oracle (ALL precondition states!)
// ============================================================================
struct SatHelper {
    CaDiCaL::Solver solver;
    int nvars = 0;

    int new_var() { return ++nvars; }
    void cl(int a) { solver.add(a); solver.add(0); }
    void cl(int a, int b) { solver.add(a); solver.add(b); solver.add(0); }
    void cl(int a, int b, int c) { solver.add(a); solver.add(b); solver.add(c); solver.add(0); }
    void cl(int a, int b, int c, int d) { solver.add(a); solver.add(b); solver.add(c); solver.add(d); solver.add(0); }
    void cl(const vector<int>& ls) { for (int l : ls) solver.add(l); solver.add(0); }

    void encode_exactly_one(const vector<int>& vars) {
        cl(vars);
        int m = (int)vars.size();
        if (m <= 8) {
            for (int i = 0; i < m; i++)
                for (int j = i + 1; j < m; j++)
                    cl(-vars[i], -vars[j]);
        } else {
            int sp = new_var();
            cl(-vars[0], sp);
            for (int i = 1; i < m - 1; i++) {
                int sc = new_var();
                cl(-vars[i], sc);
                cl(-sp, sc);
                cl(-vars[i], -sp);
                sp = sc;
            }
            cl(-vars[m - 1], -sp);
        }
    }

    // Sinz sequential counter: returns col[0..k-1] where col[j] <-> sum(vars) >= j + 1 (exact bidirectional!)
    // wait: for upper bound sum <= k, one-sided implication is enough; for both <= and >=, bidirectional!
    vector<int> build_sinz_upper(const vector<int>& vars, int k_max) {
        int m = (int)vars.size();
        if (m == 0 || k_max <= 0) return {};
        int k = min(k_max, m);
        vector<int> prev(k);
        for (int j = 0; j < k; j++) prev[j] = new_var();
        cl(-vars[0], prev[0]);
        for (int j = 1; j < k; j++) cl(-prev[j]);
        for (int i = 1; i < m; i++) {
            vector<int> cur(k);
            for (int j = 0; j < k; j++) cur[j] = new_var();
            cl(-vars[i], cur[0]);
            cl(-prev[0], cur[0]);
            for (int j = 1; j < k; j++) {
                cl(-vars[i], -prev[j - 1], cur[j]);
                cl(-prev[j], cur[j]);
            }
            prev.swap(cur);
        }
        return prev;
    }

    // Enforce sum(vars) <= bound (uses upper-bound Sinz counter)
    void enforce_at_most(const vector<int>& vars, int bound) {
        if (bound >= (int)vars.size()) return;
        if (bound < 0) { cl(vector<int>{}); return; }
        auto col = build_sinz_upper(vars, bound + 1);
        cl(-col[bound]);
    }

    // Fast Column-Unary DP cardinality bound over sorted runs inside a window (<= bound)!
    void enforce_runs_at_most(
        const vector<vector<int>>& win_runs,
        const vector<int>& in_v,
        int bound,
        bool count_zeros
    ) {
        int total_len = 0;
        for (const auto& r : win_runs) total_len += (int)r.size();
        if (bound >= total_len) return;
        if (bound < 0) { cl(vector<int>{}); return; }
        int cap = bound + 1;
        int m = (int)win_runs.size();
        vector<int> suf(m, 0);
        for (int r = m - 2; r >= 0; r--) suf[r] = suf[r + 1] + (int)win_runs[r + 1].size();

        auto run_ge = [&](int r, int c) -> int {
            int k = (int)win_runs[r].size();
            return count_zeros ? -in_v[win_runs[r][c - 1]] : in_v[win_runs[r][k - c]];
        };

        vector<int> prev(cap + 1, 0);
        int pref_max = 0;
        for (int r = 0; r < m; r++) {
            int k = (int)win_runs[r].size();
            int new_pref = min(cap, pref_max + k);
            int s_lo = max(1, cap - suf[r]);
            if (r == 0) {
                for (int c = 1; c <= min(k, cap); c++) prev[c] = run_ge(0, c);
                pref_max = new_pref;
                continue;
            }
            vector<int> cur(cap + 1, 0);
            for (int s = s_lo; s <= new_pref; s++) cur[s] = new_var();
            for (int s = s_lo; s <= min(pref_max, new_pref); s++)
                if (prev[s]) cl(-prev[s], cur[s]);
            for (int c = s_lo; c <= min(k, new_pref); c++)
                cl(-run_ge(r, c), cur[c]);
            for (int s1 = 1; s1 <= pref_max; s1++) {
                if (!prev[s1]) continue;
                for (int c = 1; c <= k; c++) {
                    int s = min(cap, s1 + c);
                    if (s >= s_lo && cur[s]) cl(-prev[s1], -run_ge(r, c), cur[s]);
                    if (s1 + c >= cap) break;
                }
            }
            prev.swap(cur);
            pref_max = new_pref;
        }
        assert(prev[cap] != 0);
        cl(-prev[cap]);
    }
};

// Returns true if 100% VERIFIED UNSAT over ALL precondition states; false with counterexample in cex.
static bool verify_cadical_exact(
    const WindowTask& task,
    const vector<CE>& nw,
    const vector<int>& out_wires,
    State* cex = nullptr
) {
    auto encode_base = [&](SatHelper& sh, int single_oi) -> pair<vector<int>, vector<int>> {
        vector<int> in_v(task.n);
        for (int w = 0; w < task.n; w++) in_v[w] = sh.new_var();
        for (const auto& run : task.runs) {
            for (size_t k = 0; k + 1 < run.size(); k++) {
                sh.cl(-in_v[run[k]], in_v[run[k + 1]]);
            }
        }
        vector<int> target_ow = (single_oi >= 0) ? vector<int>{out_wires[single_oi]} : out_wires;
        auto st = analyze_and_prune(task.n, nw, target_ow, task.sort_all);
        vector<int> cur = in_v;
        for (size_t idx = 0; idx < st.pruned.size(); idx++) {
            auto c = st.pruned[idx];
            uint8_t k = st.kind[idx];
            int a = cur[c.i], b = cur[c.j];
            if (k & 1) {
                int lo = sh.new_var();
                sh.cl(-lo, a); sh.cl(-lo, b); sh.cl(-a, -b, lo);
                cur[c.i] = lo;
            }
            if (k & 2) {
                int hi = sh.new_var();
                sh.cl(-a, hi); sh.cl(-b, hi); sh.cl(-hi, a, b);
                cur[c.j] = hi;
            }
        }
        return {in_v, cur};
    };

    if (task.sort_all) {
        SatHelper sh;
        auto [in_v, cur] = encode_base(sh, -1);
        vector<int> bad;
        for (int k = 0; k + 1 < task.n; k++) {
            int bv = sh.new_var();
            sh.cl(-bv, cur[k]);
            sh.cl(-bv, -cur[k + 1]);
            bad.push_back(bv);
        }
        sh.cl(bad);
        int res = sh.solver.solve();
        if (res == 20) return true;
        if (res == 10 && cex) {
            *cex = State{};
            for (int w = 0; w < task.n; w++) if (sh.solver.val(in_v[w]) > 0) cex->set(w);
        }
        return false;
    }

    for (size_t oi = 0; oi < task.outputs.size(); oi++) {
        const auto& os = task.outputs[oi];
        int sz = (int)os.window.size();
        int thresh = sz - os.rank; // m+1
        vector<uint8_t> in_win(task.n, 0);
        for (int w : os.window) in_win[w] = 1;
        vector<vector<int>> win_runs;
        for (const auto& run : task.runs) {
            vector<int> sub;
            for (int w : run) if (in_win[w]) sub.push_back(w);
            if (!sub.empty()) win_runs.push_back(std::move(sub));
        }

        // Slice 1: sum <= thresh - 1 AND out == 1 -> UNSAT
        {
            SatHelper sh;
            auto [in_v, cur] = encode_base(sh, (int)oi);
            sh.enforce_runs_at_most(win_runs, in_v, thresh - 1, false);
            sh.cl(cur[out_wires[oi]]);
            int res = sh.solver.solve();
            if (res != 20) {
                if (res == 10 && cex) {
                    *cex = State{};
                    for (int w = 0; w < task.n; w++) if (sh.solver.val(in_v[w]) > 0) cex->set(w);
                }
                return false;
            }
        }
        // Slice 2: sum >= thresh (zeros <= sz - thresh) AND out == 0 -> UNSAT
        {
            SatHelper sh;
            auto [in_v, cur] = encode_base(sh, (int)oi);
            sh.enforce_runs_at_most(win_runs, in_v, sz - thresh, true);
            sh.cl(-cur[out_wires[oi]]);
            int res = sh.solver.solve();
            if (res != 20) {
                if (res == 10 && cex) {
                    *cex = State{};
                    for (int w = 0; w < task.n; w++) if (sh.solver.val(in_v[w]) > 0) cex->set(w);
                }
                return false;
            }
        }
    }
    return true;
}

// ============================================================================
// Exact CaDiCaL CEGIS Synthesizer (Depth D, Optional L_max, Optional Ops_max!)
// ============================================================================
struct SatSynthResult {
    bool found = false;
    bool proven_unsat = false;
    vector<CE> nw;
    vector<int> out_wires;
    double elapsed_sec = 0.0;
};

struct TimeoutTerminator : public CaDiCaL::Terminator {
    chrono::steady_clock::time_point deadline;
    bool terminate() override { return chrono::steady_clock::now() >= deadline; }
};

// Layered SAT synthesis with exact (D, optional max_ce, optional max_ops_2F_H).
// Uses constant-folding literals (0=False, INT_MAX=True, +v/-v).
static SatSynthResult sat_synth_layered(
    const WindowTask& task,
    int D,
    int max_ce,      // <=0 means unconstrained
    int max_ops,     // <=0 means unconstrained (exact 2F+H Half-CE bound!)
    int timeout_sec,
    const vector<State>& verify_states,
    bool fix_single_wire = false
) {
    auto t0 = chrono::steady_clock::now();
    SatSynthResult result;
    const int n = task.n;
    const int nout = task.sort_all ? 0 : (int)task.outputs.size();

    SatHelper sh;
    TimeoutTerminator term;
    term.deadline = t0 + chrono::seconds(timeout_sec);
    sh.solver.connect_terminator(&term);

    // Pairs (i < j)
    vector<CE> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    const int P = (int)pairs.size();
    vector<vector<pair<int, int>>> inc(n);
    for (int pi = 0; pi < P; pi++) {
        inc[pairs[pi].i].push_back({pi, 0});
        inc[pairs[pi].j].push_back({pi, 1});
    }

    // Gate vars g[l][pi] (0 = statically false) and idle[l][w]
    vector<vector<int>> g(D, vector<int>(P, 0));
    vector<vector<int>> idle(D, vector<int>(n, 0));
    vector<int> all_g;
    for (int l = 0; l < D; l++) {
        for (int pi = 0; pi < P; pi++) {
            if (l == 0 && task.same_run(pairs[pi].i, pairs[pi].j)) continue;
            int v = sh.new_var();
            g[l][pi] = v;
            all_g.push_back(v);
        }
        for (int w = 0; w < n; w++) {
            int iv = sh.new_var();
            idle[l][w] = iv;
            vector<int> e1;
            e1.push_back(iv);
            for (auto [pi, role] : inc[w])
                if (g[l][pi]) e1.push_back(g[l][pi]);
            sh.encode_exactly_one(e1);
        }
    }

    // Existential output wire selection (standard form i < j + arbitrary output wires is 100% lossless!)
    vector<vector<int>> out_sel(nout, vector<int>(n, 0));
    if (!task.sort_all) {
        if (fix_single_wire && nout == 1) {
            // Optional pinned mode
            out_sel[0][n / 2] = sh.new_var();
            sh.cl(out_sel[0][n / 2]);
        } else {
            for (int p = 0; p < nout; p++) {
                vector<int> vs;
                for (int w = 0; w < n; w++) {
                    out_sel[p][w] = sh.new_var();
                    vs.push_back(out_sel[p][w]);
                }
                sh.encode_exactly_one(vs);
            }
            // Distinct output wires across outputs
            for (int w = 0; w < n; w++) {
                for (int p = 0; p < nout; p++)
                    for (int q = p + 1; q < nout; q++)
                        sh.cl(-out_sel[p][w], -out_sel[q][w]);
            }
        }
    }

    // Optional max_ce bound
    if (max_ce > 0) {
        sh.enforce_at_most(all_g, max_ce);
    }

    // Optional EXACT Half-CE op count (2F + H) bound!
    if (max_ops > 0) {
        // live[l][w]: wire w is live entering layer l (0..D)
        vector<vector<int>> live(D + 1, vector<int>(n, 0));
        for (int l = 0; l <= D; l++)
            for (int w = 0; w < n; w++)
                live[l][w] = sh.new_var();

        // Layer D liveness: live[D][w] iff w is selected as an output wire (or all live for sort_all)
        for (int w = 0; w < n; w++) {
            if (task.sort_all) {
                sh.cl(live[D][w]);
            } else {
                // out_sel[p][w] -> live[D][w]
                vector<int> cl_rev = {-live[D][w]};
                for (int p = 0; p < nout; p++) {
                    if (out_sel[p][w]) {
                        sh.cl(-out_sel[p][w], live[D][w]);
                        cl_rev.push_back(out_sel[p][w]);
                    }
                }
                sh.cl(cl_rev);
            }
        }

        // Backward liveness propagation & exact active_op[l][w] = (!idle[l][w] && live[l+1][w])
        vector<int> all_ops;
        for (int l = 0; l < D; l++) {
            for (int w = 0; w < n; w++) {
                // If idle[l][w], live[l+1][w] -> live[l][w]
                sh.cl(-idle[l][w], -live[l + 1][w], live[l][w]);
                // active_op[l][w] >= (!idle[l][w] && live[l+1][w])
                int op = sh.new_var();
                sh.cl(idle[l][w], -live[l + 1][w], op);
                all_ops.push_back(op);
            }
            for (int pi = 0; pi < P; pi++) {
                int gv = g[l][pi];
                if (!gv) continue;
                int a = pairs[pi].i, b = pairs[pi].j;
                // If g[l][pi] and (live[l+1][a] or live[l+1][b]), then live[l][a] and live[l][b]!
                sh.cl(-gv, -live[l + 1][a], live[l][a]);
                sh.cl(-gv, -live[l + 1][a], live[l][b]);
                sh.cl(-gv, -live[l + 1][b], live[l][a]);
                sh.cl(-gv, -live[l + 1][b], live[l][b]);
            }
        }
        sh.enforce_at_most(all_ops, max_ops);
    }

    // Constant-folding clause helper: FLit: 0=False, INT_MAX=True, else lit
    const int F_FALSE = 0;
    const int F_TRUE = numeric_limits<int>::max();
    auto fneg = [&](int x) { return x == F_FALSE ? F_TRUE : (x == F_TRUE ? F_FALSE : -x); };
    auto add_fcl = [&](initializer_list<int> ls) {
        for (int l : ls) if (l == F_TRUE) return;
        for (int l : ls) if (l != F_FALSE) sh.solver.add(l);
        sh.solver.add(0);
    };
    auto imp_and = [&](int a, int b, int c, int d) {
        add_fcl({fneg(a), fneg(b), c});
        add_fcl({fneg(a), fneg(b), d});
        add_fcl({fneg(a), b, fneg(c), fneg(d)});
    };
    auto imp_or = [&](int a, int b, int c, int d) {
        add_fcl({fneg(a), b, fneg(c)});
        add_fcl({fneg(a), b, fneg(d)});
        add_fcl({fneg(a), fneg(b), c, d});
    };

    auto add_example = [&](const State& s) {
        vector<int> cur(n);
        for (int w = 0; w < n; w++) cur[w] = s.get(w) ? F_TRUE : F_FALSE;
        for (int l = 0; l < D; l++) {
            vector<int> nxt(n);
            for (int w = 0; w < n; w++) nxt[w] = sh.new_var();
            for (int w = 0; w < n; w++) {
                int iv = idle[l][w];
                add_fcl({-iv, -nxt[w], cur[w]});
                add_fcl({-iv, nxt[w], fneg(cur[w])});
                for (auto [pi, role] : inc[w]) {
                    int gv = g[l][pi];
                    if (!gv) continue;
                    int a = pairs[pi].i, b = pairs[pi].j;
                    if (role == 0) imp_and(gv, nxt[w], cur[a], cur[b]);
                    else imp_or(gv, nxt[w], cur[a], cur[b]);
                }
            }
            cur.swap(nxt);
        }
        if (task.sort_all) {
            int zeros = n - s.popcount();
            for (int w = 0; w < n; w++) {
                sh.cl(w < zeros ? -cur[w] : cur[w]);
            }
        } else {
            for (int p = 0; p < nout; p++) {
                int want = task.expected_out_bit(s, p);
                for (int w = 0; w < n; w++) {
                    if (out_sel[p][w]) {
                        sh.cl(-out_sel[p][w], want ? cur[w] : -cur[w]);
                    }
                }
            }
        }
    };

    // Pack verification states
    auto pb = pack_states_avx2(task, verify_states);

    // Seed CEGIS with up to 32 spread examples
    int step = max(1, (int)verify_states.size() / 32);
    for (int i = 0; i < (int)verify_states.size(); i += step) add_example(verify_states[i]);

    while (true) {
        int res = sh.solver.solve();
        result.elapsed_sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (res == 20) {
            result.proven_unsat = true;
            return result;
        }
        if (res != 10) {
            return result; // timeout
        }
        vector<CE> cand;
        for (int l = 0; l < D; l++)
            for (int pi = 0; pi < P; pi++)
                if (g[l][pi] && sh.solver.val(g[l][pi]) > 0)
                    cand.push_back(pairs[pi]);
        vector<int> ow;
        if (!task.sort_all) {
            ow.assign(nout, 0);
            for (int p = 0; p < nout; p++)
                for (int w = 0; w < n; w++)
                    if (out_sel[p][w] && sh.solver.val(out_sel[p][w]) > 0)
                        ow[p] = w;
        }
        vector<State> cex;
        int err = eval_batch_avx2(pb, cand, ow, &cex, 8);
        if (err == 0) {
            result.found = true;
            result.nw = cand;
            result.out_wires = ow;
            return result;
        }
        for (const auto& s : cex) add_example(s);
    }
}

// ============================================================================
// Sequential Size-Optimal SAT Prover (Exact Minimum L, ANY Depth!)
// Includes 100%-lossless disjoint-commutation symmetry breaking!
// ============================================================================
static SatSynthResult sat_synth_sequential(
    const WindowTask& task,
    int L,
    int max_ops, // <=0 unconstrained
    int timeout_sec,
    const vector<State>& verify_states
) {
    auto t0 = chrono::steady_clock::now();
    SatSynthResult result;
    const int n = task.n;
    const int nout = task.sort_all ? 0 : (int)task.outputs.size();

    SatHelper sh;
    TimeoutTerminator term;
    term.deadline = t0 + chrono::seconds(timeout_sec);
    sh.solver.connect_terminator(&term);

    vector<CE> pairs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            pairs.push_back({i, j});
    const int P = (int)pairs.size();
    vector<vector<pair<int, int>>> inc(n);
    for (int pi = 0; pi < P; pi++) {
        inc[pairs[pi].i].push_back({pi, 0});
        inc[pairs[pi].j].push_back({pi, 1});
    }

    // One gate per step t in 0..L-1
    vector<vector<int>> g(L, vector<int>(P, 0));
    vector<vector<int>> touch(L, vector<int>(n, 0));
    for (int t = 0; t < L; t++) {
        vector<int> step_g;
        for (int pi = 0; pi < P; pi++) {
            if (t == 0 && task.same_run(pairs[pi].i, pairs[pi].j)) continue;
            // 100%-lossless symmetry breaking for 2D_3x3:
            // All 3 columns are interchangeable -> WLOG step 0 connects Col 0 (0..2) and Col 1 (3..5).
            // Also antipodal inversion (r -> 2-r) preserves median -> WLOG r0 + r1 <= 2 (6 canonical pairs instead of 27!).
            if (t == 0 && task.name == "2D_3x3") {
                int a = pairs[pi].i, b = pairs[pi].j;
                int c0 = a / 3, r0 = a % 3, c1 = b / 3, r1 = b % 3;
                if (!(c0 == 0 && c1 == 1 && (r0 + r1 <= 2) && (r0 + r1 < 2 || r0 <= r1))) continue;
            }
            int v = sh.new_var();
            g[t][pi] = v;
            step_g.push_back(v);
        }
        sh.encode_exactly_one(step_g);
        for (int w = 0; w < n; w++) {
            int tv = sh.new_var();
            touch[t][w] = tv;
            vector<int> cl_neg = {-tv};
            for (auto [pi, _] : inc[w]) {
                if (g[t][pi]) {
                    sh.cl(-g[t][pi], tv);
                    cl_neg.push_back(g[t][pi]);
                }
            }
            sh.cl(cl_neg);
        }
    }

    // 100%-lossless symmetry breaking:
    // 1) Never apply the exact same CE twice in a row (redundant)
    // 2) If step t and step t+1 are wire-disjoint, force pi(t) < pi(t+1)!
    for (int t = 0; t + 1 < L; t++) {
        for (int p1 = 0; p1 < P; p1++) {
            if (!g[t][p1]) continue;
            for (int p2 = 0; p2 <= p1; p2++) {
                if (!g[t + 1][p2]) continue;
                bool same = (p1 == p2);
                bool disj = (pairs[p1].i != pairs[p2].i && pairs[p1].i != pairs[p2].j &&
                             pairs[p1].j != pairs[p2].i && pairs[p1].j != pairs[p2].j);
                if (same || disj) sh.cl(-g[t][p1], -g[t + 1][p2]);
            }
        }
    }

    vector<vector<int>> out_sel(nout, vector<int>(n, 0));
    if (!task.sort_all) {
        for (int p = 0; p < nout; p++) {
            vector<int> vs;
            for (int w = 0; w < n; w++) { out_sel[p][w] = sh.new_var(); vs.push_back(out_sel[p][w]); }
            sh.encode_exactly_one(vs);
        }
        for (int w = 0; w < n; w++)
            for (int p = 0; p < nout; p++)
                for (int q = p + 1; q < nout; q++)
                    sh.cl(-out_sel[p][w], -out_sel[q][w]);
    }

    if (max_ops > 0) {
        vector<vector<int>> live(L + 1, vector<int>(n, 0));
        for (int t = 0; t <= L; t++)
            for (int w = 0; w < n; w++)
                live[t][w] = sh.new_var();
        for (int w = 0; w < n; w++) {
            if (task.sort_all) sh.cl(live[L][w]);
            else {
                vector<int> cl_rev = {-live[L][w]};
                for (int p = 0; p < nout; p++) {
                    sh.cl(-out_sel[p][w], live[L][w]);
                    cl_rev.push_back(out_sel[p][w]);
                }
                sh.cl(cl_rev);
            }
        }
        vector<int> all_ops;
        for (int t = 0; t < L; t++) {
            for (int w = 0; w < n; w++) {
                sh.cl(touch[t][w], -live[t + 1][w], live[t][w]);
                int op = sh.new_var();
                sh.cl(-touch[t][w], -live[t + 1][w], op);
                all_ops.push_back(op);
            }
            for (int pi = 0; pi < P; pi++) {
                int gv = g[t][pi];
                if (!gv) continue;
                int a = pairs[pi].i, b = pairs[pi].j;
                sh.cl(-gv, -live[t + 1][a], live[t][a]);
                sh.cl(-gv, -live[t + 1][a], live[t][b]);
                sh.cl(-gv, -live[t + 1][b], live[t][a]);
                sh.cl(-gv, -live[t + 1][b], live[t][b]);
            }
        }
        sh.enforce_at_most(all_ops, max_ops);
    }

    const int F_FALSE = 0;
    const int F_TRUE = numeric_limits<int>::max();
    auto fneg = [&](int x) { return x == F_FALSE ? F_TRUE : (x == F_TRUE ? F_FALSE : -x); };
    auto add_fcl = [&](initializer_list<int> ls) {
        for (int l : ls) if (l == F_TRUE) return;
        for (int l : ls) if (l != F_FALSE) sh.solver.add(l);
        sh.solver.add(0);
    };
    auto imp_and = [&](int a, int b, int c, int d) {
        add_fcl({fneg(a), fneg(b), c});
        add_fcl({fneg(a), fneg(b), d});
        add_fcl({fneg(a), b, fneg(c), fneg(d)});
    };
    auto imp_or = [&](int a, int b, int c, int d) {
        add_fcl({fneg(a), b, fneg(c)});
        add_fcl({fneg(a), b, fneg(d)});
        add_fcl({fneg(a), fneg(b), c, d});
    };

    auto add_example = [&](const State& s) {
        vector<int> cur(n);
        for (int w = 0; w < n; w++) cur[w] = s.get(w) ? F_TRUE : F_FALSE;
        for (int t = 0; t < L; t++) {
            vector<int> nxt(n);
            for (int w = 0; w < n; w++) nxt[w] = sh.new_var();
            for (int w = 0; w < n; w++) {
                // !touch[t][w] -> nxt[w] == cur[w]
                add_fcl({touch[t][w], -nxt[w], cur[w]});
                add_fcl({touch[t][w], nxt[w], fneg(cur[w])});
                for (auto [pi, role] : inc[w]) {
                    int gv = g[t][pi];
                    if (!gv) continue;
                    int a = pairs[pi].i, b = pairs[pi].j;
                    if (role == 0) imp_and(gv, nxt[w], cur[a], cur[b]);
                    else imp_or(gv, nxt[w], cur[a], cur[b]);
                }
            }
            cur.swap(nxt);
        }
        if (task.sort_all) {
            int zeros = n - s.popcount();
            for (int w = 0; w < n; w++) sh.cl(w < zeros ? -cur[w] : cur[w]);
        } else {
            for (int p = 0; p < nout; p++) {
                int want = task.expected_out_bit(s, p);
                for (int w = 0; w < n; w++) sh.cl(-out_sel[p][w], want ? cur[w] : -cur[w]);
            }
        }
    };

    auto pb = pack_states_avx2(task, verify_states);
    int step = max(1, (int)verify_states.size() / 32);
    for (int i = 0; i < (int)verify_states.size(); i += step) add_example(verify_states[i]);

    while (true) {
        int res = sh.solver.solve();
        result.elapsed_sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (res == 20) { result.proven_unsat = true; return result; }
        if (res != 10) return result;
        vector<CE> cand;
        for (int t = 0; t < L; t++)
            for (int pi = 0; pi < P; pi++)
                if (g[t][pi] && sh.solver.val(g[t][pi]) > 0)
                    cand.push_back(pairs[pi]);
        vector<int> ow;
        if (!task.sort_all) {
            ow.assign(nout, 0);
            for (int p = 0; p < nout; p++)
                for (int w = 0; w < n; w++)
                    if (sh.solver.val(out_sel[p][w]) > 0) ow[p] = w;
        }
        vector<State> cex;
        int err = eval_batch_avx2(pb, cand, ow, &cex, 8);
        if (err == 0) {
            result.found = true;
            result.nw = cand;
            result.out_wires = ow;
            return result;
        }
        for (const auto& s : cex) add_example(s);
    }
}

// ============================================================================
// Constructive Seeders (Batcher odd-even merge sort on subsets + diagonal pruning)
// ============================================================================
static void batcher_oem_merge(const vector<int>& ws, int lo, int n, int r, vector<CE>& out) {
    int step = r * 2;
    if (step < n) {
        batcher_oem_merge(ws, lo, n, step, out);
        batcher_oem_merge(ws, lo + r, n, step, out);
        for (int i = lo + r; i + r < lo + n; i += step)
            out.push_back({min(ws[i], ws[i + r]), max(ws[i], ws[i + r])});
    } else if (lo + r < (int)ws.size()) {
        out.push_back({min(ws[lo], ws[lo + r]), max(ws[lo], ws[lo + r])});
    }
}

// Optimal small sorting networks on arbitrary wire indices (keeps wires sorted in order of ws[])
// Note: requires directed swap if ws isn't sorted, so we always sort ws ascending first!
static void sort_wires_ascending(vector<int> ws, vector<CE>& out) {
    sort(ws.begin(), ws.end());
    int m = (int)ws.size();
    if (m <= 1) return;
    // Optimal known sorters for m <= 9, else Bose-Nelson / insertion-odd-even
    static const vector<vector<pair<int, int>>> OPT = {
        {}, {},
        {{0,1}},
        {{0,2},{0,1},{1,2}},
        {{0,2},{1,3},{0,1},{2,3},{1,2}},
        {{0,3},{1,4},{0,2},{1,3},{0,1},{2,4},{1,2},{3,4},{2,3}},
        {{0,5},{1,3},{2,4},{1,2},{3,4},{0,3},{2,5},{0,1},{2,3},{4,5},{1,2},{3,4}},
        {{0,6},{2,3},{4,5},{0,2},{1,4},{3,6},{0,1},{2,5},{3,4},{1,2},{4,6},{2,3},{4,5},{1,2},{3,4},{5,6}},
        {{0,2},{1,3},{4,6},{5,7},{0,4},{1,5},{2,6},{3,7},{0,1},{2,3},{4,5},{6,7},{2,4},{3,5},{1,4},{3,6},{1,2},{3,4},{5,6}},
        {{0,3},{1,7},{2,5},{4,8},{0,7},{2,4},{3,8},{5,6},{0,2},{1,3},{4,5},{7,8},{1,4},{3,6},{5,7},{0,1},{2,4},{3,5},{6,8},{2,3},{4,5},{6,7},{1,2},{3,4},{5,6}}
    };
    if (m < (int)OPT.size()) {
        for (auto [a, b] : OPT[m]) out.push_back({ws[a], ws[b]});
        return;
    }
    // General Bose-Nelson merge sort on sorted wire indices
    function<void(int, int)> bnm = [&](int l, int r) {
        if (r - l <= 1) return;
        if (r - l < (int)OPT.size()) {
            for (auto [a, b] : OPT[r - l]) out.push_back({ws[l + a], ws[l + b]});
            return;
        }
        int mid = (l + r) / 2;
        bnm(l, mid);
        bnm(mid, r);
        // Merge [l..mid) and [mid..r) via pairwise odd-even
        function<void(vector<int>, vector<int>)> merge = [&](vector<int> A, vector<int> B) {
            if (A.empty() || B.empty()) return;
            if (A.size() == 1 && B.size() == 1) {
                out.push_back({min(A[0], B[0]), max(A[0], B[0])});
                return;
            }
            vector<int> Ae, Ao, Be, Bo;
            for (size_t i = 0; i < A.size(); i++) (i % 2 == 0 ? Ae : Ao).push_back(A[i]);
            for (size_t i = 0; i < B.size(); i++) (i % 2 == 0 ? Be : Bo).push_back(B[i]);
            merge(Ae, Be);
            merge(Ao, Bo);
            vector<int> C;
            C.insert(C.end(), A.begin(), A.end());
            C.insert(C.end(), B.begin(), B.end());
            for (size_t i = 1; i + 1 < C.size(); i += 2)
                out.push_back({min(C[i], C[i + 1]), max(C[i], C[i + 1])});
        };
        vector<int> A(ws.begin() + l, ws.begin() + mid);
        vector<int> B(ws.begin() + mid, ws.begin() + r);
        merge(A, B);
    };
    bnm(0, m);
}

// Convert any directed comparator network (lo -> min, hi -> max) to 100%-equivalent
// standard form (i < j) with exact same L, D, and 2F+H Half-CE op count!
static pair<vector<CE>, vector<int>> to_standard_form(
    int n,
    const vector<pair<int, int>>& dir_nw,
    vector<int> out_wires
) {
    // Track permutation perm[logical_wire] = physical_wire
    vector<int> perm(n);
    iota(perm.begin(), perm.end(), 0);
    vector<CE> std_nw;
    std_nw.reserve(dir_nw.size());
    for (auto [la, lb] : dir_nw) {
        int pa = perm[la], pb = perm[lb];
        if (pa < pb) {
            std_nw.push_back({pa, pb});
        } else {
            std_nw.push_back({pb, pa});
            // min went to pb, max went to pa -> logical la is now at pb, logical lb is now at pa!
            perm[la] = pb;
            perm[lb] = pa;
        }
    }
    for (int& w : out_wires) w = perm[w];
    return {std_nw, out_wires};
}

// Directed odd-even merge of two ascending-sorted runs A and B into concatenated run A||B
static vector<int> dir_oem_merge(const vector<int>& A, const vector<int>& B, vector<pair<int, int>>& out) {
    if (A.empty()) return B;
    if (B.empty()) return A;
    // Pad to equal/convenient? Standard Batcher odd-even merge works for ANY sizes |A|, |B|!
    // Wait: let's verify standard Batcher odd-even merge for arbitrary |A|, |B|:
    // Split into even/odd indices: Ae, Ao, Be, Bo -> recursively merge (Ae, Be) into E and (Ao, Bo) into O,
    // then interleave C = [E[0], O[0], E[1], O[1], ...] and compare (C[1],C[2]), (C[3],C[4]), ...!
    // Let's check boundary when |A| or |B| is odd!
    // In 0-1 principle: if A has a zeros and B has b zeros:
    //   Ae has ceil(a/2) zeros, Ao has floor(a/2) zeros
    //   Be has ceil(b/2) zeros, Bo has floor(b/2) zeros
    //   Total zeros in E = ceil(a/2)+ceil(b/2), total zeros in O = floor(a/2)+floor(b/2)
    //   Difference (zeros(E) - zeros(O)) is ALWAYS in {0, 1, 2}!
    //   When interleaved [E0, O0, E1, O1, ...]:
    //     diff=0: zeros are E0,O0,...,E_{k-1},O_{k-1} -> already sorted!
    //     diff=1: one extra zero at E_k -> already sorted!
    //     diff=2: extra zeros at E_k, E_{k+1}, with O_k=1 between E_k and E_{k+1} -> pair (O_k, E_{k+1}) fixes it!
    //   Note: if |E| > |O| + 1 (possible when BOTH |A| and |B| are odd, so |E| = |O| + 2!),
    //   the tail of interleaved array has [..., E_{m-2}, O_{m-2}, E_{m-1}, E_m]!
    //   Wait: check if diff=2 when |E|=|O|+2: O_k could be the last O, and E_{k+1} is right after O_k -> STILL fixed by (O_k, E_{k+1})!
    //   And what if zeros(E) = |E| and zeros(O) = |O| (all zeros)? Sorted!
    //   What if E_{m-1} is after O_{m-2}? Indices: 0:E0, 1:O0, 2:E1, 3:O1, ..., 2t-2:E_{t-1}, 2t-1:O_{t-1}, 2t:E_t, 2t+1:E_{t+1}!
    //   Pairs (1,2), (3,4), ..., (2t-1, 2t) compare (O_{i}, E_{i+1}) for ALL i < |O|!!
    //   What about (2t, 2t+1) = (E_t, E_{t+1})? Both are from E, which is ALREADY sorted!!
    //   100% SOUND FOR ALL SIZES |A|, |B| >= 1!!
    if (A.size() == 1 && B.size() == 1) {
        out.push_back({A[0], B[0]});
        return {A[0], B[0]};
    }
    vector<int> Ae, Ao, Be, Bo;
    for (size_t i = 0; i < A.size(); i++) (i % 2 == 0 ? Ae : Ao).push_back(A[i]);
    for (size_t i = 0; i < B.size(); i++) (i % 2 == 0 ? Be : Bo).push_back(B[i]);
    auto E = dir_oem_merge(Ae, Be, out);
    auto O = dir_oem_merge(Ao, Bo, out);
    vector<int> C;
    C.reserve(E.size() + O.size());
    size_t i = 0, j = 0;
    while (i < E.size() && j < O.size()) {
        C.push_back(E[i++]);
        C.push_back(O[j++]);
    }
    while (i < E.size()) C.push_back(E[i++]);
    while (j < O.size()) C.push_back(O[j++]);
    for (size_t k = 1; k + 1 < C.size(); k += 2) {
        // Note: if k >= 2*O.size(), C[k] and C[k+1] are both from E (already sorted), skip!
        if (k < 2 * O.size()) out.push_back({C[k], C[k + 1]});
    }
    return C;
}

// Balanced binary tree merge of multiple sorted runs into one sorted run (directed CEs)
static vector<int> dir_merge_runs(vector<vector<int>> runs, vector<pair<int, int>>& out) {
    while (runs.size() > 1) {
        // Pair smallest runs first (Huffman-like balanced tree!)
        sort(runs.begin(), runs.end(), [](const auto& a, const auto& b) { return a.size() < b.size(); });
        vector<vector<int>> next;
        for (size_t i = 0; i < runs.size(); i += 2) {
            if (i + 1 < runs.size()) next.push_back(dir_oem_merge(runs[i], runs[i + 1], out));
            else next.push_back(runs[i]);
        }
        runs.swap(next);
    }
    return runs.empty() ? vector<int>{} : runs[0];
}

// Construct a 100%-valid diagonal-pruned + sorted-run-merged seed for 2D_kxk or 3D_3x3x3!
static pair<vector<CE>, vector<int>> build_constructive_seed(const WindowTask& task) {
    vector<pair<int, int>> dnw;
    if (task.family == "2d") {
        int k = (int)task.runs.size();
        int m = (k * k) / 2;
        vector<CE> row_nw;
        for (int r = 0; r < k; r++) {
            vector<int> row;
            for (int c = 0; c < k; c++) row.push_back(c * k + r);
            sort_wires_ascending(row, row_nw);
        }
        for (auto c : row_nw) dnw.push_back({c.i, c.j});

        // Each surviving row fragment is ALREADY sorted ascending!
        vector<vector<int>> frag_runs;
        int discarded_low = 0;
        for (int r = 0; r < k; r++) {
            vector<int> frag;
            for (int p = 0; p < k; p++) {
                int lo_bound = (r + 1) * (p + 1) - 1;
                int hi_bound = (k - r) * (k - p) - 1;
                if (lo_bound <= m && hi_bound <= m) frag.push_back(p * k + r);
                else if (hi_bound > m) discarded_low++;
            }
            if (!frag.empty()) frag_runs.push_back(frag);
        }
        auto merged = dir_merge_runs(frag_runs, dnw);
        int out_w = merged[m - discarded_low];
        auto [std_nw, std_ow] = to_standard_form(task.n, dnw, {out_w});
        auto st = analyze_and_prune(task.n, std_nw, std_ow);
        return {st.pruned, std_ow};
    }
    if (task.name == "3D_3x3x3") {
        vector<CE> plane_nw;
        for (int z = 0; z < 3; z++) {
            vector<int> plane;
            for (int p = 0; p < 9; p++) plane.push_back(3 * p + z);
            sort_wires_ascending(plane, plane_nw);
        }
        for (auto c : plane_nw) dnw.push_back({c.i, c.j});
        vector<vector<int>> frags(3);
        for (int p = 5; p <= 8; p++) frags[0].push_back(3 * p + 0);
        for (int p = 2; p <= 6; p++) frags[1].push_back(3 * p + 1);
        for (int p = 0; p <= 3; p++) frags[2].push_back(3 * p + 2);
        auto merged = dir_merge_runs(frags, dnw);
        int out_w = merged[13 - 7];
        auto [std_nw, std_ow] = to_standard_form(task.n, dnw, {out_w});
        auto st = analyze_and_prune(task.n, std_nw, std_ow);
        return {st.pruned, std_ow};
    }
    if (task.family == "joint_core" || task.family == "joint_branch" || task.family == "merge_med" || task.family == "merge_multi") {
        auto merged = dir_merge_runs(task.runs, dnw);
        vector<int> ow;
        for (const auto& os : task.outputs) ow.push_back(merged[os.rank]);
        auto [std_nw, std_ow] = to_standard_form(task.n, dnw, ow);
        auto st = analyze_and_prune(task.n, std_nw, std_ow);
        return {st.pruned, std_ow};
    }
    return {{}, {}};
}

// ============================================================================
// Active-Witness AVX2 SA / GLS + Greedy Pruning + Depth/Ops Optimization Engine
// ============================================================================
struct OptConfig {
    int max_steps = 400000;
    double t_start = 8.0;
    double t_end = 0.05;
    int depth_cap = 0;        // 0 = unconstrained
    int size_cap = 0;         // 0 = current size
    bool optimize_ops = false; // minimize 2F+H after hitting err==0
    uint64_t seed = 42;
};

// Greedy redundancy deletion on full verification set (removes any CE whose removal keeps err==0)
static vector<CE> greedy_prune_ces(
    const WindowTask& task,
    vector<CE> nw,
    const vector<int>& out_wires,
    const PackedBatch256* full_pb,
    bool use_cadical
) {
    // First dead-output prune
    nw = analyze_and_prune(task.n, nw, out_wires, task.sort_all).pruned;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int idx = (int)nw.size() - 1; idx >= 0; idx--) {
            CE saved = nw[idx];
            nw.erase(nw.begin() + idx);
            bool ok = false;
            if (full_pb) {
                ok = (eval_batch_avx2(*full_pb, nw, out_wires) == 0);
            }
            if (ok && use_cadical) {
                ok = verify_cadical_exact(task, nw, out_wires);
            } else if (!full_pb && use_cadical) {
                ok = verify_cadical_exact(task, nw, out_wires);
            }
            if (ok) {
                changed = true;
                nw = analyze_and_prune(task.n, nw, out_wires, task.sort_all).pruned;
                break;
            } else {
                nw.insert(nw.begin() + idx, saved);
            }
        }
    }
    return nw;
}

// Fast SA/GLS repair & shrinker using active witness pool + full/CaDiCaL verification oracle!
struct GlsResult {
    bool valid = false;
    vector<CE> nw;
    vector<int> out_wires;
    PruneStats stats;
};

static GlsResult gls_optimize(
    const WindowTask& task,
    vector<CE> start_nw,
    vector<int> out_wires,
    const PackedBatch256* full_pb, // null if state space > 2.5M (uses CaDiCaL CEGAR!)
    bool use_cadical_oracle,
    int target_L,
    int max_D,
    int max_steps,
    uint64_t seed,
    bool allow_out_wire_moves = false
) {
    Rng rng(seed);
    const int n = task.n;
    const int nout = (int)task.outputs.size();

    // Build initial active witness pool (512 to 2048 critical states)
    vector<State> active_states;
    unordered_set<State, StateHash> seen;
    auto add_witness = [&](const State& s) {
        if (seen.insert(s).second) active_states.push_back(s);
    };
    if (full_pb && full_pb->num_states <= 4096) {
        for (const auto& s : full_pb->raw_states) add_witness(s);
    } else if (full_pb) {
        int want = min(1024, full_pb->num_states);
        int step = max(1, full_pb->num_states / want);
        for (int i = 0; i < full_pb->num_states && (int)active_states.size() < want; i += step)
            add_witness(full_pb->raw_states[i]);
        for (int k = 0; k < 256; k++)
            add_witness(full_pb->raw_states[rng.randint(full_pb->num_states)]);
    } else {
        for (int k = 0; k < 1024; k++) add_witness(task.sample_critical(rng));
    }
    PackedBatch256 active_pb = pack_states_avx2(task, active_states);

    auto rand_ce = [&]() -> CE {
        int a = rng.randint(n);
        int b = rng.randint(n - 1);
        if (b >= a) b++;
        if (a > b) swap(a, b);
        return {a, b};
    };

    // Adjust start_nw to target_L
    vector<CE> nw = start_nw;
    while ((int)nw.size() > target_L) {
        nw.erase(nw.begin() + rng.randint((int)nw.size()));
    }
    while ((int)nw.size() < target_L) {
        nw.insert(nw.begin() + rng.randint((int)nw.size() + 1), rand_ce());
    }

    if (out_wires.empty() && !task.sort_all) {
        for (int p = 0; p < nout; p++) {
            const auto& win = task.outputs[p].window;
            int w = win[win.size() / 2];
            while (find(out_wires.begin(), out_wires.end(), w) != out_wires.end())
                w = (w + 1) % n;
            out_wires.push_back(w);
        }
    }

    auto score_fn = [&](const vector<CE>& cand, const vector<int>& ow, int& err_out, int& d_out) -> double {
        err_out = eval_batch_avx2(active_pb, cand, ow);
        d_out = max_D > 0 ? compute_depth(n, cand) : 0;
        double pen = err_out;
        if (max_D > 0 && d_out > max_D) pen += (d_out - max_D) * 25.0;
        return pen;
    };

    int cur_err = 0, cur_d = 0;
    double cur_sc = score_fn(nw, out_wires, cur_err, cur_d);
    double best_sc = cur_sc;
    vector<CE> best_nw = nw;
    vector<int> best_ow = out_wires;

    double t0 = max(2.0, min(40.0, cur_sc * 0.25 + 2.0));
    double t1 = 0.04;

    for (int step = 0; step < max_steps; step++) {
        // Check if active_err == 0 and depth ok!
        if (cur_err == 0 && (max_D == 0 || cur_d <= max_D)) {
            // Verify against full_pb / CaDiCaL!
            vector<State> cex;
            bool ok = true;
            if (full_pb) {
                int ferr = eval_batch_avx2(*full_pb, nw, out_wires, &cex, 32);
                ok = (ferr == 0);
            }
            if (ok && use_cadical_oracle) {
                State scex{};
                if (!verify_cadical_exact(task, nw, out_wires, &scex)) {
                    ok = false;
                    cex.push_back(scex);
                }
            }
            if (ok) {
                GlsResult gr;
                gr.valid = true;
                gr.nw = nw;
                gr.out_wires = out_wires;
                gr.stats = analyze_and_prune(n, nw, out_wires, task.sort_all);
                return gr;
            }
            // Add counterexamples to active pool and continue!
            for (const auto& s : cex) add_witness(s);
            active_pb = pack_states_avx2(task, active_states);
            cur_sc = score_fn(nw, out_wires, cur_err, cur_d);
            best_sc = cur_sc;
            best_nw = nw;
            best_ow = out_wires;
        }

        double frac = (double)step / (double)max_steps;
        double temp = t0 * pow(t1 / t0, frac);

        int mv = rng.randint(100);
        if (mv < 55) {
            // Mutate one endpoint of a random CE
            int idx = rng.randint(target_L);
            CE old = nw[idx];
            int a = old.i, b = old.j;
            if (rng.randint(2) == 0) {
                a = rng.randint(n - 1);
                if (a >= b) a++;
            } else {
                b = rng.randint(n - 1);
                if (b >= a) b++;
            }
            if (a > b) swap(a, b);
            nw[idx] = {a, b};
            int ne = 0, nd = 0;
            double ns = score_fn(nw, out_wires, ne, nd);
            if (ns <= cur_sc || rng.uniform() < exp((cur_sc - ns) / temp)) {
                cur_sc = ns; cur_err = ne; cur_d = nd;
                if (ns < best_sc) { best_sc = ns; best_nw = nw; best_ow = out_wires; }
            } else {
                nw[idx] = old;
            }
        } else if (mv < 75) {
            // Replace whole CE
            int idx = rng.randint(target_L);
            CE old = nw[idx];
            nw[idx] = rand_ce();
            int ne = 0, nd = 0;
            double ns = score_fn(nw, out_wires, ne, nd);
            if (ns <= cur_sc || rng.uniform() < exp((cur_sc - ns) / temp)) {
                cur_sc = ns; cur_err = ne; cur_d = nd;
                if (ns < best_sc) { best_sc = ns; best_nw = nw; best_ow = out_wires; }
            } else {
                nw[idx] = old;
            }
        } else if (mv < 92 && target_L >= 2) {
            // Move a CE to a new position (or swap two CEs)
            int a = rng.randint(target_L);
            int b = rng.randint(target_L);
            if (a == b) continue;
            if (rng.randint(2) == 0) {
                swap(nw[a], nw[b]);
                int ne = 0, nd = 0;
                double ns = score_fn(nw, out_wires, ne, nd);
                if (ns <= cur_sc || rng.uniform() < exp((cur_sc - ns) / temp)) {
                    cur_sc = ns; cur_err = ne; cur_d = nd;
                    if (ns < best_sc) { best_sc = ns; best_nw = nw; best_ow = out_wires; }
                } else {
                    swap(nw[a], nw[b]);
                }
            } else {
                CE tmp = nw[a];
                nw.erase(nw.begin() + a);
                nw.insert(nw.begin() + b, tmp);
                int ne = 0, nd = 0;
                double ns = score_fn(nw, out_wires, ne, nd);
                if (ns <= cur_sc || rng.uniform() < exp((cur_sc - ns) / temp)) {
                    cur_sc = ns; cur_err = ne; cur_d = nd;
                    if (ns < best_sc) { best_sc = ns; best_nw = nw; best_ow = out_wires; }
                } else {
                    nw.erase(nw.begin() + b);
                    nw.insert(nw.begin() + a, tmp);
                }
            }
        } else if (allow_out_wire_moves && !task.sort_all) {
            // Change an output wire
            int p = rng.randint(nout);
            int old_w = out_wires[p];
            int new_w = rng.randint(n);
            if (find(out_wires.begin(), out_wires.end(), new_w) != out_wires.end()) continue;
            out_wires[p] = new_w;
            int ne = 0, nd = 0;
            double ns = score_fn(nw, out_wires, ne, nd);
            if (ns <= cur_sc || rng.uniform() < exp((cur_sc - ns) / temp)) {
                cur_sc = ns; cur_err = ne; cur_d = nd;
                if (ns < best_sc) { best_sc = ns; best_nw = nw; best_ow = out_wires; }
            } else {
                out_wires[p] = old_w;
            }
        }
    }
    GlsResult gr;
    gr.valid = false;
    gr.nw = best_nw;
    gr.out_wires = best_ow;
    return gr;
}

// Optimize Half-CE ops (2F+H) while maintaining 100% validity and optional (max_L, max_D)!
static pair<vector<CE>, vector<int>> optimize_half_ce_ops(
    const WindowTask& task,
    vector<CE> nw,
    vector<int> out_wires,
    const PackedBatch256* full_pb,
    bool use_cadical,
    int max_L,
    int max_D,
    int steps,
    uint64_t seed
) {
    Rng rng(seed);
    const int n = task.n;
    auto best_st = analyze_and_prune(n, nw, out_wires, task.sort_all);
    vector<CE> best_nw = best_st.pruned;
    vector<int> best_ow = out_wires;

    // Fast filter batch
    vector<State> active;
    if (full_pb && full_pb->num_states <= 2048) active = full_pb->raw_states;
    else if (full_pb) {
        int step = max(1, full_pb->num_states / 512);
        for (int i = 0; i < full_pb->num_states && active.size() < 512; i += step)
            active.push_back(full_pb->raw_states[i]);
    } else {
        for (int i = 0; i < 512; i++) active.push_back(task.sample_critical(rng));
    }
    auto active_pb = pack_states_avx2(task, active);

    vector<CE> cur = best_nw;
    auto cur_st = best_st;

    for (int s = 0; s < steps; s++) {
        vector<CE> cand = cur;
        int mv = rng.randint(100);
        if (mv < 45 && !cand.empty()) {
            // Mutate one endpoint
            int idx = rng.randint((int)cand.size());
            int a = cand[idx].i, b = cand[idx].j;
            if (rng.randint(2) == 0) { a = rng.randint(n - 1); if (a >= b) a++; }
            else { b = rng.randint(n - 1); if (b >= a) b++; }
            if (a > b) swap(a, b);
            cand[idx] = {a, b};
        } else if (mv < 75 && cand.size() >= 2) {
            // Relocate a CE
            int a = rng.randint((int)cand.size()), b = rng.randint((int)cand.size());
            if (a == b) continue;
            CE tmp = cand[a];
            cand.erase(cand.begin() + a);
            cand.insert(cand.begin() + b, tmp);
        } else if (mv < 90 && !cand.empty()) {
            // Delete a CE
            cand.erase(cand.begin() + rng.randint((int)cand.size()));
        } else if ((int)cand.size() < max_L) {
            // Insert a CE (sometimes adding 1 Half-CE replaces 1 Full-CE, or lowers depth!)
            int a = rng.randint(n), b = rng.randint(n - 1);
            if (b >= a) b++;
            if (a > b) swap(a, b);
            cand.insert(cand.begin() + rng.randint((int)cand.size() + 1), {a, b});
        } else continue;

        auto st = analyze_and_prune(n, cand, out_wires, task.sort_all);
        if (st.L > max_L || (max_D > 0 && st.D > max_D)) continue;
        if (st.ops > cur_st.ops || (st.ops == cur_st.ops && st.L > cur_st.L)) continue;
        if (eval_batch_avx2(active_pb, st.pruned, out_wires) != 0) continue;
        bool ok = true;
        if (full_pb) ok = (eval_batch_avx2(*full_pb, st.pruned, out_wires) == 0);
        if (ok && use_cadical) ok = verify_cadical_exact(task, st.pruned, out_wires);
        if (!ok) continue;
        cur = st.pruned;
        cur_st = st;
        if (st.ops < best_st.ops || (st.ops == best_st.ops && (st.L < best_st.L || (st.L == best_st.L && st.D < best_st.D)))) {
            best_st = st;
            best_nw = st.pruned;
        }
    }
    return {best_nw, best_ow};
}

// ============================================================================
// Antipodal-Symmetric GLS + Valid-Manifold Surfer (`sym-forge`)
// ============================================================================
struct SymOp {
    CE a, b; // if a == b -> 1 CE (self-mirror), else 2 CEs (mirror pair)
    int nce() const { return (a == b) ? 1 : 2; }
    static SymOp make(int n, int i, int j) {
        if (i > j) swap(i, j);
        CE c1{i, j};
        CE c2{n - 1 - j, n - 1 - i};
        if (c2 < c1) swap(c1, c2);
        return {c1, c2};
    }
};

static vector<CE> flatten_sym(const vector<SymOp>& ops) {
    vector<CE> nw;
    nw.reserve(ops.size() * 2);
    for (const auto& op : ops) {
        nw.push_back(op.a);
        if (!(op.a == op.b)) nw.push_back(op.b);
    }
    return nw;
}

static int count_sym_ce(const vector<SymOp>& ops) {
    int c = 0;
    for (const auto& op : ops) c += op.nce();
    return c;
}

static int sym_depth(int n, const vector<SymOp>& ops) {
    int wl[128] = {};
    int d = 0;
    for (const auto& op : ops) {
        int ly = max(wl[op.a.i], wl[op.a.j]) + 1;
        wl[op.a.i] = wl[op.a.j] = ly;
        d = max(d, ly);
        if (!(op.a == op.b)) {
            int ly2 = max(wl[op.b.i], wl[op.b.j]) + 1;
            wl[op.b.i] = wl[op.b.j] = ly2;
            d = max(d, ly2);
        }
    }
    return d;
}

// Fast AVX2 evaluation directly on SymOp list (no vector allocation!)
static int eval_sym_avx2(
    const PackedBatch256& pb,
    const vector<SymOp>& ops,
    const vector<int>& out_wires,
    int check_outputs, // can check just half outputs when symmetric!
    vector<State>* out_cex = nullptr,
    int max_cex = 0
) {
    int total_err = 0;
    alignas(32) __m256i w[128];
    const int n = pb.n;
    const int nops = (int)ops.size();
    const SymOp* op_ptr = ops.data();

    for (int b = 0; b < pb.num_blocks; b++) {
        memcpy(w, &pb.wires[(size_t)b * n], sizeof(Vec256) * n);
        for (int c = 0; c < nops; c++) {
            int i = op_ptr[c].a.i, j = op_ptr[c].a.j;
            __m256i a = w[i], bv = w[j];
            w[i] = _mm256_and_si256(a, bv);
            w[j] = _mm256_or_si256(a, bv);
            if (!(op_ptr[c].a == op_ptr[c].b)) {
                int i2 = op_ptr[c].b.i, j2 = op_ptr[c].b.j;
                __m256i a2 = w[i2], b2 = w[j2];
                w[i2] = _mm256_and_si256(a2, b2);
                w[j2] = _mm256_or_si256(a2, b2);
            }
        }
        __m256i vm = pb.valid_mask[b];
        __m256i any_bad = _mm256_setzero_si256();
        for (int p = 0; p < check_outputs; p++) {
            __m256i diff = _mm256_and_si256(_mm256_xor_si256(w[out_wires[p]], pb.exp_out[(size_t)b * pb.num_outputs + p]), vm);
            total_err += popcnt256(diff);
            any_bad = _mm256_or_si256(any_bad, diff);
        }
        if (out_cex && (int)out_cex->size() < max_cex && !_mm256_testz_si256(any_bad, any_bad)) {
            alignas(32) uint64_t bm[4];
            _mm256_store_si256((__m256i*)bm, any_bad);
            for (int lane = 0; lane < 4 && (int)out_cex->size() < max_cex; lane++) {
                uint64_t m = bm[lane];
                while (m && (int)out_cex->size() < max_cex) {
                    int bit = __builtin_ctzll(m);
                    m &= m - 1;
                    int idx = b * 256 + lane * 64 + bit;
                    if (idx < pb.num_states) out_cex->push_back(pb.raw_states[idx]);
                }
            }
        }
    }
    return total_err;
}

static vector<SymOp> sym_greedy_prune(
    const WindowTask& task,
    vector<SymOp> ops,
    const vector<int>& out_wires,
    int check_outs,
    const PackedBatch256* full_pb,
    bool use_cadical
) {
    bool changed = true;
    while (changed) {
        changed = false;
        for (int idx = (int)ops.size() - 1; idx >= 0; idx--) {
            SymOp saved = ops[idx];
            ops.erase(ops.begin() + idx);
            bool ok = true;
            if (full_pb) ok = (eval_sym_avx2(*full_pb, ops, out_wires, check_outs) == 0);
            if (ok && use_cadical) ok = verify_cadical_exact(task, flatten_sym(ops), out_wires);
            if (ok) { changed = true; break; }
            ops.insert(ops.begin() + idx, saved);
        }
    }
    return ops;
}

static bool run_sym_forge_one(
    const WindowTask& task,
    vector<SymOp>& best_ops,
    const vector<int>& out_wires,
    int check_outs,
    const PackedBatch256* crit_pb,
    bool use_cadical,
    int target_L,
    int max_D,
    int max_steps,
    uint64_t seed,
    bool from_scratch
) {
    Rng rng(seed);
    const int n = task.n;
    auto rand_op = [&]() -> SymOp {
        // 8% chance of self-mirror op (for odd L / odd N), 92% mirror pair
        if (rng.randint(100) < 10) {
            int a = rng.randint(n / 2);
            return SymOp::make(n, a, n - 1 - a);
        }
        int a = rng.randint(n);
        int b = rng.randint(n - 1);
        if (b >= a) b++;
        return SymOp::make(n, a, b);
    };

    // Active witness pool (compact for ~1M evals/sec!)
    vector<State> active_states;
    unordered_set<State, StateHash> seen;
    auto add_w = [&](const State& s) {
        if (seen.insert(s).second) active_states.push_back(s);
    };
    if (crit_pb && crit_pb->num_states <= 1536) {
        for (const auto& s : crit_pb->raw_states) add_w(s);
    } else if (crit_pb) {
        int want = 768;
        int step = max(1, crit_pb->num_states / want);
        for (int i = 0; i < crit_pb->num_states && (int)active_states.size() < want; i += step)
            add_w(crit_pb->raw_states[i]);
        for (int k = 0; k < 256; k++) add_w(crit_pb->raw_states[rng.randint(crit_pb->num_states)]);
    } else {
        for (int k = 0; k < 1024; k++) add_w(task.sample_critical(rng));
    }
    PackedBatch256 active_pb = pack_states_avx2(task, active_states);

    vector<SymOp> ops;
    if (from_scratch || best_ops.empty()) {
        int cur_ce = 0;
        while (cur_ce < target_L) {
            SymOp op = rand_op();
            if (cur_ce + op.nce() <= target_L) {
                ops.push_back(op);
                cur_ce += op.nce();
            } else {
                // need nce == 1 self-mirror
                int a = rng.randint(n / 2);
                ops.push_back(SymOp::make(n, a, n - 1 - a));
                cur_ce += 1;
            }
        }
    } else {
        ops = best_ops;
        // Least-damaging delete until count_sym_ce(ops) <= target_L!
        while (count_sym_ce(ops) > target_L && !ops.empty()) {
            int best_idx = -1, best_e = INT_MAX;
            for (int i = 0; i < (int)ops.size(); i++) {
                if (count_sym_ce(ops) - ops[i].nce() < target_L - 1) continue;
                SymOp sv = ops[i];
                ops.erase(ops.begin() + i);
                int e = eval_sym_avx2(active_pb, ops, out_wires, check_outs);
                if (e < best_e) { best_e = e; best_idx = i; }
                ops.insert(ops.begin() + i, sv);
            }
            if (best_idx < 0) best_idx = rng.randint((int)ops.size());
            ops.erase(ops.begin() + best_idx);
        }
        while (count_sym_ce(ops) < target_L) {
            int diff = target_L - count_sym_ce(ops);
            if (diff == 1) {
                int a = rng.randint(n / 2);
                ops.insert(ops.begin() + rng.randint((int)ops.size() + 1), SymOp::make(n, a, n - 1 - a));
            } else {
                ops.insert(ops.begin() + rng.randint((int)ops.size() + 1), rand_op());
            }
        }
    }

    auto score = [&](const vector<SymOp>& c, int& eo, int& do_) -> double {
        eo = eval_sym_avx2(active_pb, c, out_wires, check_outs);
        do_ = max_D > 0 ? sym_depth(n, c) : 0;
        double s = (double)eo;
        if (max_D > 0 && do_ > max_D) s += (do_ - max_D) * 18.0;
        return s;
    };

    int cur_e = 0, cur_d = 0;
    double cur_s = score(ops, cur_e, cur_d);
    double best_s = cur_s;
    double t_hi = max(1.5, min(25.0, cur_s * 0.2 + 1.5));
    double t_lo = 0.03;
    int stag = 0;

    for (int step = 0; step < max_steps; step++) {
        if (cur_e == 0 && (max_D == 0 || cur_d <= max_D)) {
            vector<State> cex;
            bool ok = true;
            if (crit_pb) {
                int fe = eval_sym_avx2(*crit_pb, ops, out_wires, check_outs, &cex, 48);
                ok = (fe == 0);
            }
            if (ok && use_cadical) {
                State sc{};
                if (!verify_cadical_exact(task, flatten_sym(ops), out_wires, &sc)) {
                    ok = false;
                    cex.push_back(sc);
                }
            }
            if (ok) {
                best_ops = ops;
                return true;
            }
            for (const auto& s : cex) add_w(s);
            active_pb = pack_states_avx2(task, active_states);
            cur_s = score(ops, cur_e, cur_d);
            best_s = cur_s;
            stag = 0;
        }

        double frac = (double)step / (double)max_steps;
        double temp = t_hi * pow(t_lo / t_hi, frac);
        if (stag > 15000) { temp = max(temp, 2.5); stag = 0; }

        int nops = (int)ops.size();
        if (nops == 0) break;
        int mv = rng.randint(100);
        if (mv < 52) {
            // Mutate one endpoint of a random op (preserving nce!)
            int idx = rng.randint(nops);
            SymOp old = ops[idx];
            SymOp nw_op = old;
            if (old.nce() == 1) {
                int a = rng.randint(n / 2);
                nw_op = SymOp::make(n, a, n - 1 - a);
            } else {
                int a = old.a.i, b = old.a.j;
                if (rng.randint(2) == 0) { a = rng.randint(n - 1); if (a >= b) a++; }
                else { b = rng.randint(n - 1); if (b >= a) b++; }
                nw_op = SymOp::make(n, a, b);
                if (nw_op.nce() != 2) continue;
            }
            ops[idx] = nw_op;
            int ne = 0, nd = 0;
            double ns = score(ops, ne, nd);
            if (ns <= cur_s || rng.uniform() < exp((cur_s - ns) / temp)) {
                cur_s = ns; cur_e = ne; cur_d = nd;
                if (ns < best_s) { best_s = ns; stag = 0; } else stag++;
            } else { ops[idx] = old; stag++; }
        } else if (mv < 70) {
            // Replace whole op with same nce (or split 2->1+1 / merge 1+1->2!)
            int idx = rng.randint(nops);
            SymOp old = ops[idx];
            if (old.nce() == 2 && rng.randint(4) == 0) {
                // Replace 2-CE op with two 1-CE self-mirror ops
                int a1 = rng.randint(n / 2), a2 = rng.randint(n / 2);
                ops[idx] = SymOp::make(n, a1, n - 1 - a1);
                int pos2 = rng.randint(nops + 1);
                ops.insert(ops.begin() + pos2, SymOp::make(n, a2, n - 1 - a2));
                int ne = 0, nd = 0;
                double ns = score(ops, ne, nd);
                if (ns <= cur_s || rng.uniform() < exp((cur_s - ns) / temp)) {
                    cur_s = ns; cur_e = ne; cur_d = nd;
                    if (ns < best_s) { best_s = ns; stag = 0; } else stag++;
                } else {
                    ops.erase(ops.begin() + pos2);
                    ops[idx] = old;
                    stag++;
                }
            } else {
                SymOp nw_op = old.nce() == 1 ? SymOp::make(n, rng.randint(n / 2), n - 1 - rng.randint(n / 2)) : rand_op();
                if (nw_op.nce() != old.nce()) continue;
                ops[idx] = nw_op;
                int ne = 0, nd = 0;
                double ns = score(ops, ne, nd);
                if (ns <= cur_s || rng.uniform() < exp((cur_s - ns) / temp)) {
                    cur_s = ns; cur_e = ne; cur_d = nd;
                    if (ns < best_s) { best_s = ns; stag = 0; } else stag++;
                } else { ops[idx] = old; stag++; }
            }
        } else if (mv < 92 && nops >= 2) {
            // Relocate or swap two ops
            int a = rng.randint(nops), b = rng.randint(nops);
            if (a == b) continue;
            if (rng.randint(2) == 0) {
                swap(ops[a], ops[b]);
                int ne = 0, nd = 0;
                double ns = score(ops, ne, nd);
                if (ns <= cur_s || rng.uniform() < exp((cur_s - ns) / temp)) {
                    cur_s = ns; cur_e = ne; cur_d = nd;
                    if (ns < best_s) { best_s = ns; stag = 0; } else stag++;
                } else { swap(ops[a], ops[b]); stag++; }
            } else {
                SymOp tmp = ops[a];
                ops.erase(ops.begin() + a);
                ops.insert(ops.begin() + b, tmp);
                int ne = 0, nd = 0;
                double ns = score(ops, ne, nd);
                if (ns <= cur_s || rng.uniform() < exp((cur_s - ns) / temp)) {
                    cur_s = ns; cur_e = ne; cur_d = nd;
                    if (ns < best_s) { best_s = ns; stag = 0; } else stag++;
                } else {
                    ops.erase(ops.begin() + b);
                    ops.insert(ops.begin() + a, tmp);
                    stag++;
                }
            }
        } else {
            // Merge two 1-CE self-mirror ops into one 2-CE pair op!
            int i1 = -1, i2 = -1;
            for (int k = 0; k < nops; k++) {
                if (ops[k].nce() == 1) {
                    if (i1 < 0) i1 = k;
                    else { i2 = k; break; }
                }
            }
            if (i1 >= 0 && i2 >= 0) {
                SymOp s1 = ops[i1], s2 = ops[i2];
                SymOp rep = rand_op();
                if (rep.nce() != 2) continue;
                ops.erase(ops.begin() + i2);
                ops[i1] = rep;
                int ne = 0, nd = 0;
                double ns = score(ops, ne, nd);
                if (ns <= cur_s || rng.uniform() < exp((cur_s - ns) / temp)) {
                    cur_s = ns; cur_e = ne; cur_d = nd;
                    if (ns < best_s) { best_s = ns; stag = 0; } else stag++;
                } else {
                    ops[i1] = s1;
                    ops.insert(ops.begin() + i2, s2);
                    stag++;
                }
            }
        }
    }
    return false;
}

// ============================================================================
// Valid-Manifold Surfer (both Asymmetric & Antipodal-Symmetric) + Depth Squeeze
// ============================================================================
static vector<int> critical_ce_indices(int n, const vector<CE>& nw) {
    int m = (int)nw.size();
    vector<int> wl(n, 0), ly(m, 0);
    int max_d = 0;
    for (int k = 0; k < m; k++) {
        int l = max(wl[nw[k].i], wl[nw[k].j]) + 1;
        wl[nw[k].i] = wl[nw[k].j] = l;
        ly[k] = l;
        max_d = max(max_d, l);
    }
    vector<int> latest(n, max_d);
    vector<int> crit;
    for (int k = m - 1; k >= 0; k--) {
        int req = min(latest[nw[k].i], latest[nw[k].j]);
        if (ly[k] >= req) crit.push_back(k);
        int prev = max(0, req - 1);
        latest[nw[k].i] = latest[nw[k].j] = prev;
    }
    return crit;
}

static void run_valid_manifold_surf(
    const WindowTask& task,
    vector<CE> nw,
    vector<int> out_wires,
    int target_D,       // 0 = minimize L (ignore D), >0 = minimize L subject to D <= target_D (or squeeze D down!)
    int surf_secs,
    const string& out_dir,
    uint64_t seed
) {
    Rng rng(seed);
    const int n = task.n;
    auto t0 = chrono::steady_clock::now();
    bool use_full_pb = (task.total_states <= 2500000);
    PackedBatch256 crit_pb, full_pb, fast_pb;

    // Fast filter batch (<= 512 states = 2 AVX2 blocks -> ~0.8us per eval!)
    vector<State> fast_states;
    unordered_set<State, StateHash> fast_seen;
    auto add_fast = [&](const State& s) {
        if (fast_seen.insert(s).second) fast_states.push_back(s);
    };

    if (use_full_pb) {
        auto crit = task.enum_critical_states();
        crit_pb = pack_states_avx2(task, crit);
        int want = min(512, crit_pb.num_states);
        int step = max(1, crit_pb.num_states / want);
        for (int i = 0; i < crit_pb.num_states && (int)fast_states.size() < want; i += step)
            add_fast(crit_pb.raw_states[i]);
    } else {
        for (int k = 0; k < 512; k++) add_fast(task.sample_critical(rng));
    }
    fast_pb = pack_states_avx2(task, fast_states);

    auto is_valid = [&](const vector<CE>& cand) -> bool {
        if (eval_batch_avx2(fast_pb, cand, out_wires) != 0) return false;
        if (use_full_pb) {
            vector<State> cex;
            int fe = eval_batch_avx2(crit_pb, cand, out_wires, &cex, 16);
            if (fe != 0) {
                if (fast_states.size() < 2048) {
                    for (const auto& s : cex) add_fast(s);
                    fast_pb = pack_states_avx2(task, fast_states);
                }
                return false;
            }
            return true;
        } else {
            State sc{};
            if (!verify_cadical_exact(task, cand, out_wires, &sc)) {
                if (fast_states.size() < 2048) {
                    add_fast(sc);
                    fast_pb = pack_states_avx2(task, fast_states);
                }
                return false;
            }
            return true;
        }
    };

    // Initial prune
    nw = analyze_and_prune(n, nw, out_wires, task.sort_all).pruned;
    assert(is_valid(nw));
    auto full_drop = [&](vector<CE>& cur) {
        bool dropped = true;
        while (dropped) {
            dropped = false;
            // Try dropping in random order for diversity
            vector<int> order(cur.size());
            iota(order.begin(), order.end(), 0);
            for (int k = (int)order.size() - 1; k > 0; k--) swap(order[k], order[rng.randint(k + 1)]);
            for (int idx : order) {
                CE sv = cur[idx];
                cur.erase(cur.begin() + idx);
                if (is_valid(cur)) {
                    cur = analyze_and_prune(n, cur, out_wires, task.sort_all).pruned;
                    dropped = true;
                    break;
                }
                cur.insert(cur.begin() + idx, sv);
            }
        }
    };
    full_drop(nw);

    // Track Pareto frontier: best L for each D (and global best L)
    map<int, vector<CE>> pareto;
    auto record_if_best = [&](const vector<CE>& cand) {
        auto st = analyze_and_prune(n, cand, out_wires, task.sort_all);
        // Check if nondominated: no existing entry with D' <= st.D and L' <= st.L
        for (const auto& [d, c2] : pareto) {
            if (d <= st.D && (int)c2.size() <= st.L) return;
        }
        // Full double verification before saving!
        if (use_full_pb) {
            if (full_pb.num_states == 0) {
                auto all = task.enum_all_states();
                full_pb = pack_states_avx2(task, all);
            }
            assert(eval_batch_avx2(full_pb, st.pruned, out_wires) == 0);
            assert(verify_pruned_half_ce_exhaustive(task, st.pruned, out_wires, full_pb));
        }
        assert(verify_cadical_exact(task, st.pruned, out_wires));
        // Remove newly dominated entries
        for (auto it = pareto.begin(); it != pareto.end(); ) {
            if (it->first >= st.D && (int)it->second.size() >= st.L) it = pareto.erase(it);
            else ++it;
        }
        pareto[st.D] = st.pruned;
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("[SURF %s %.1fs] NEW PARETO! L=%d D=%d (F=%d H=%d ops=%d)\n",
               task.name.c_str(), el, st.L, st.D, st.F, st.H, st.ops);
        fflush(stdout);
        string fname = out_dir + "/" + task.name + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
        string pm = use_full_pb ? "exhaustive_swar+cadical_unsat" : "cadical_tseitin_unsat";
        save_window_json(fname, task, st.pruned, out_wires, pm, "valid-manifold surf");
    };

    record_if_best(nw);
    vector<CE> best_nw = nw;
    int best_L = (int)nw.size();
    int best_D = compute_depth(n, nw);

    long long accepted = 0;
    long long iters = 0;
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < surf_secs) {
        iters++;
        int m = (int)nw.size();
        int cur_d = compute_depth(n, nw);
        int mv = rng.randint(100);

        // Pick target gate index (if target_D > 0 and cur_d > target_D, focus 70% on critical path!)
        int idx = rng.randint(m);
        if (target_D > 0 && cur_d > target_D && rng.randint(100) < 70) {
            auto cr = critical_ce_indices(n, nw);
            if (!cr.empty()) idx = cr[rng.randint((int)cr.size())];
        }

        if (mv < 35) {
            // 1) Relocate gate idx to another position
            int pos = rng.randint(m);
            if (pos == idx) continue;
            CE tmp = nw[idx];
            nw.erase(nw.begin() + idx);
            nw.insert(nw.begin() + pos, tmp);
            int nd = compute_depth(n, nw);
            if ((target_D > 0 && cur_d <= target_D && nd > target_D) || !is_valid(nw)) {
                nw.erase(nw.begin() + pos);
                nw.insert(nw.begin() + idx, tmp);
            } else {
                accepted++;
                if (nd < cur_d) { full_drop(nw); record_if_best(nw); }
            }
        } else if (mv < 65) {
            // 2) Mutate one endpoint of gate idx
            CE old = nw[idx];
            int a = old.i, b = old.j;
            if (rng.randint(2) == 0) { a = rng.randint(n - 1); if (a >= b) a++; }
            else { b = rng.randint(n - 1); if (b >= a) b++; }
            if (a > b) swap(a, b);
            nw[idx] = {a, b};
            int nd = compute_depth(n, nw);
            if ((target_D > 0 && cur_d <= target_D && nd > target_D) || !is_valid(nw)) {
                nw[idx] = old;
            } else {
                accepted++;
                if (nd < cur_d) { full_drop(nw); record_if_best(nw); }
            }
        } else if (mv < 82) {
            // 3) 2-for-1 compression! Delete idx and another gate j, insert 1 new gate!
            if (m < 3) continue;
            int idx2 = rng.randint(m - 1);
            if (idx2 >= idx) idx2++;
            int lo_i = min(idx, idx2), hi_i = max(idx, idx2);
            CE c1 = nw[lo_i], c2 = nw[hi_i];
            vector<CE> cand = nw;
            cand.erase(cand.begin() + hi_i);
            cand.erase(cand.begin() + lo_i);
            int ins_pos = lo_i + rng.randint(hi_i - lo_i + 1);
            int a = rng.randint(n), b = rng.randint(n - 1);
            if (b >= a) b++;
            if (a > b) swap(a, b);
            cand.insert(cand.begin() + ins_pos, {a, b});
            int nd = compute_depth(n, cand);
            if ((target_D == 0 || nd <= max(target_D, cur_d)) && is_valid(cand)) {
                nw = cand;
                full_drop(nw);
                accepted++;
                record_if_best(nw);
            }
        } else if (mv < 95) {
            // 4) Insert 1 helper gate (up to best_L + 2) to unlock deeper manifold, then try dropping >= 2 gates!
            if ((int)nw.size() < best_L + 2) {
                int pos = rng.randint(m + 1);
                int a = rng.randint(n), b = rng.randint(n - 1);
                if (b >= a) b++;
                if (a > b) swap(a, b);
                nw.insert(nw.begin() + pos, {a, b});
                // Immediately check if we can drop 2 other gates!
                vector<CE> tmp = nw;
                full_drop(tmp);
                int nd = compute_depth(n, tmp);
                if ((int)tmp.size() < m || (target_D > 0 && nd < cur_d && (int)tmp.size() <= best_L + 2)) {
                    nw = tmp;
                    accepted++;
                    record_if_best(nw);
                } else if ((int)tmp.size() == m && rng.randint(3) == 0) {
                    // Accept neutral topology jump!
                    nw = tmp;
                    accepted++;
                } else {
                    nw.erase(nw.begin() + pos);
                }
            }
        } else {
            // 5) Periodic full greedy drop scan!
            int old_m = (int)nw.size();
            full_drop(nw);
            if ((int)nw.size() < old_m) {
                accepted++;
                record_if_best(nw);
            }
        }

        // Update best & occasionally restart from best Pareto point if drifted
        if ((int)nw.size() < best_L || ((int)nw.size() == best_L && compute_depth(n, nw) < best_D)) {
            best_nw = nw;
            best_L = (int)nw.size();
            best_D = compute_depth(n, nw);
        }
        if (iters % 40000 == 0 && (int)nw.size() > best_L + 2) {
            nw = best_nw;
        }
    }
    printf("[SURF %s] Done: %lld iters, %lld accepted, best L=%d D=%d\n",
           task.name.c_str(), iters, accepted, best_L, best_D);
}

// ============================================================================
// Antipodal-Symmetric Layered CaDiCaL SAT Synthesizer (`sat-sym`)
// Cuts gate variables in HALF -> solves 2D_5x5, Core_4x5_Mid6, Core_6x3_Mid10!
// ============================================================================
static SatSynthResult sat_synth_sym_layered(
    const WindowTask& task,
    int D,
    int max_ce,
    int timeout_sec,
    const vector<State>& verify_states
) {
    auto t0 = chrono::steady_clock::now();
    SatSynthResult result;
    const int n = task.n;
    vector<int> out_wires;
    for (const auto& os : task.outputs) out_wires.push_back(os.rank);

    SatHelper sh;
    TimeoutTerminator term;
    term.deadline = t0 + chrono::seconds(timeout_sec);
    sh.solver.connect_terminator(&term);

    // Build canonical antipodal-symmetric ops (strictly wire-disjoint mirror pairs or self-mirror!)
    vector<SymOp> ops;
    set<pair<CE, CE>> seen_op;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            SymOp op = SymOp::make(n, i, j);
            // For layered parallel execution, mirror pair must be wire-disjoint (or self-mirror)!
            if (!(op.a == op.b)) {
                if (op.a.i == op.b.i || op.a.i == op.b.j || op.a.j == op.b.i || op.a.j == op.b.j) continue;
            }
            if (seen_op.insert({op.a, op.b}).second) ops.push_back(op);
        }
    }
    const int M = (int)ops.size();
    // Incidence: wire w -> list of (op_idx, partner_wire, is_hi)
    struct Inc { int oi, partner; bool is_hi; };
    vector<vector<Inc>> inc(n);
    for (int oi = 0; oi < M; oi++) {
        inc[ops[oi].a.i].push_back({oi, ops[oi].a.j, false});
        inc[ops[oi].a.j].push_back({oi, ops[oi].a.i, true});
        if (!(ops[oi].a == ops[oi].b)) {
            inc[ops[oi].b.i].push_back({oi, ops[oi].b.j, false});
            inc[ops[oi].b.j].push_back({oi, ops[oi].b.i, true});
        }
    }

    vector<vector<int>> g(D, vector<int>(M, 0));
    vector<vector<int>> idle(D, vector<int>(n, 0));
    vector<int> ce_weight_vars;
    for (int l = 0; l < D; l++) {
        for (int oi = 0; oi < M; oi++) {
            if (l == 0 && task.same_run(ops[oi].a.i, ops[oi].a.j)) continue;
            int v = sh.new_var();
            g[l][oi] = v;
            ce_weight_vars.push_back(v);
            if (ops[oi].nce() == 2) ce_weight_vars.push_back(v); // counts as 2 CEs in Sinz counter!
        }
        // Only need idle vars for w < (n+1)/2 since w and n-1-w have identical incidence!
        for (int w = 0; w < (n + 1) / 2; w++) {
            int iv = sh.new_var();
            idle[l][w] = iv;
            idle[l][n - 1 - w] = iv;
            vector<int> e1 = {iv};
            for (const auto& ic : inc[w]) if (g[l][ic.oi]) e1.push_back(g[l][ic.oi]);
            sh.encode_exactly_one(e1);
        }
    }
    if (max_ce > 0) sh.enforce_at_most(ce_weight_vars, max_ce);

    const int F_FALSE = 0;
    const int F_TRUE = numeric_limits<int>::max();
    auto fneg = [&](int x) { return x == F_FALSE ? F_TRUE : (x == F_TRUE ? F_FALSE : -x); };
    auto add_fcl = [&](initializer_list<int> ls) {
        for (int l : ls) if (l == F_TRUE) return;
        for (int l : ls) if (l != F_FALSE) sh.solver.add(l);
        sh.solver.add(0);
    };
    auto imp_and = [&](int a, int b, int c, int d) {
        add_fcl({fneg(a), fneg(b), c});
        add_fcl({fneg(a), fneg(b), d});
        add_fcl({fneg(a), b, fneg(c), fneg(d)});
    };
    auto imp_or = [&](int a, int b, int c, int d) {
        add_fcl({fneg(a), b, fneg(c)});
        add_fcl({fneg(a), b, fneg(d)});
        add_fcl({fneg(a), fneg(b), c, d});
    };

    int check_outs = ((int)out_wires.size() + 1) / 2;
    auto add_example = [&](const State& s) {
        vector<int> cur(n);
        for (int w = 0; w < n; w++) cur[w] = s.get(w) ? F_TRUE : F_FALSE;
        for (int l = 0; l < D; l++) {
            vector<int> nxt(n);
            for (int w = 0; w < n; w++) nxt[w] = sh.new_var();
            for (int w = 0; w < n; w++) {
                int iv = idle[l][w];
                add_fcl({-iv, -nxt[w], cur[w]});
                add_fcl({-iv, nxt[w], fneg(cur[w])});
                for (const auto& ic : inc[w]) {
                    int gv = g[l][ic.oi];
                    if (!gv) continue;
                    if (!ic.is_hi) imp_and(gv, nxt[w], cur[w], cur[ic.partner]);
                    else imp_or(gv, nxt[w], cur[ic.partner], cur[w]);
                }
            }
            cur.swap(nxt);
        }
        for (int p = 0; p < check_outs; p++) {
            int want = task.expected_out_bit(s, p);
            sh.cl(want ? cur[out_wires[p]] : -cur[out_wires[p]]);
        }
    };

    auto pb = pack_states_avx2(task, verify_states);
    int step = max(1, (int)verify_states.size() / 24);
    for (int i = 0; i < (int)verify_states.size(); i += step) add_example(verify_states[i]);

    while (true) {
        int res = sh.solver.solve();
        result.elapsed_sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (res == 20) { result.proven_unsat = true; return result; }
        if (res != 10) return result;
        vector<CE> cand;
        for (int l = 0; l < D; l++)
            for (int oi = 0; oi < M; oi++)
                if (g[l][oi] && sh.solver.val(g[l][oi]) > 0) {
                    cand.push_back(ops[oi].a);
                    if (!(ops[oi].a == ops[oi].b)) cand.push_back(ops[oi].b);
                }
        vector<State> cex;
        int err = eval_batch_avx2(pb, cand, out_wires, &cex, 8);
        if (err == 0) {
            result.found = true;
            result.nw = cand;
            result.out_wires = out_wires;
            return result;
        }
        for (const auto& s : cex) add_example(s);
    }
}

// ============================================================================
// TRUE Per-State Guided Local Search (GLS) Shrinker & Depth Squeezer!
// Uses exact per-state penalty weights + least-damaging delete + tabu/reheat!
// ============================================================================
static pair<int, int> eval_gls_weighted(
    const PackedBatch256& pb,
    const vector<CE>& nw,
    const vector<int>& out_wires,
    const vector<uint32_t>& pen,
    const vector<uint8_t>& blk_boosted,
    vector<int>* failing_indices = nullptr
) {
    int raw_err = 0;
    int w_err = 0;
    alignas(32) __m256i w[128];
    const int n = pb.n;
    const int nce = (int)nw.size();
    const CE* ce_ptr = nw.data();
    if (failing_indices) failing_indices->clear();

    for (int b = 0; b < pb.num_blocks; b++) {
        memcpy(w, &pb.wires[(size_t)b * n], sizeof(Vec256) * n);
        for (int c = 0; c < nce; c++) {
            int i = ce_ptr[c].i, j = ce_ptr[c].j;
            __m256i a = w[i], bv = w[j];
            w[i] = _mm256_and_si256(a, bv);
            w[j] = _mm256_or_si256(a, bv);
        }
        __m256i vm = pb.valid_mask[b];
        for (int p = 0; p < pb.num_outputs; p++) {
            __m256i diff = _mm256_and_si256(
                _mm256_xor_si256(w[out_wires[p]], pb.exp_out[(size_t)b * pb.num_outputs + p]),
                vm
            );
            if (_mm256_testz_si256(diff, diff)) continue;
            if (!blk_boosted[b] && !failing_indices) {
                int c = popcnt256(diff);
                raw_err += c;
                w_err += c;
            } else {
                alignas(32) uint64_t bm[4];
                _mm256_store_si256((__m256i*)bm, diff);
                for (int lane = 0; lane < 4; lane++) {
                    uint64_t m = bm[lane];
                    while (m) {
                        int bit = __builtin_ctzll(m);
                        m &= m - 1;
                        int sidx = b * 256 + lane * 64 + bit;
                        if (sidx < pb.num_states) {
                            raw_err++;
                            w_err += (int)pen[sidx];
                            if (failing_indices) failing_indices->push_back(sidx);
                        }
                    }
                }
            }
        }
    }
    return {raw_err, w_err};
}

static void run_gls_shrink(
    const WindowTask& task,
    vector<CE> nw,
    vector<int> out_wires,
    int target_L,
    int max_D,
    int total_secs,
    const string& out_dir,
    uint64_t seed
) {
    Rng rng(seed);
    const int n = task.n;
    auto t0 = chrono::steady_clock::now();
    bool use_full_pb = (task.total_states <= 2500000);
    PackedBatch256 crit_pb, full_pb;

    vector<State> active_states;
    unordered_set<State, StateHash> seen;
    auto add_w = [&](const State& s) {
        if (seen.insert(s).second) active_states.push_back(s);
    };

    if (use_full_pb) {
        auto crit = task.enum_critical_states();
        crit_pb = pack_states_avx2(task, crit);
        if (crit_pb.num_states <= 2048) {
            for (const auto& s : crit_pb.raw_states) add_w(s);
        } else {
            int want = 1024;
            int step = max(1, crit_pb.num_states / want);
            for (int i = 0; i < crit_pb.num_states && (int)active_states.size() < want; i += step)
                add_w(crit_pb.raw_states[i]);
            for (int k = 0; k < 256; k++) add_w(crit_pb.raw_states[rng.randint(crit_pb.num_states)]);
        }
        printf("[GLS %s] N=%d active=%zu crit=%d total=%llu\n",
               task.name.c_str(), n, active_states.size(), crit_pb.num_states, (unsigned long long)task.total_states);
    } else {
        for (int k = 0; k < 1536; k++) add_w(task.sample_critical(rng));
        printf("[GLS %s] N=%d active=%zu (CaDiCaL CEGAR)\n", task.name.c_str(), n, active_states.size());
    }
    fflush(stdout);

    PackedBatch256 active_pb = pack_states_avx2(task, active_states);
    vector<uint32_t> pen(active_pb.num_states, 1);
    vector<uint8_t> blk_boosted(active_pb.num_blocks, 0);

    auto rebuild_active = [&]() {
        size_t old_sz = pen.size();
        active_pb = pack_states_avx2(task, active_states);
        pen.resize(active_pb.num_states, 1);
        for (size_t i = old_sz; i < pen.size(); i++) pen[i] = 3; // newly discovered counterexamples start boosted!
        blk_boosted.assign(active_pb.num_blocks, 0);
        for (int i = 0; i < active_pb.num_states; i++)
            if (pen[i] > 1) blk_boosted[i / 256] = 1;
    };

    auto verify_and_save = [&](vector<CE>& cand) -> bool {
        // First prune dead outputs
        cand = analyze_and_prune(n, cand, out_wires, task.sort_all).pruned;
        if (max_D > 0 && compute_depth(n, cand) > max_D) return false;
        vector<State> cex;
        if (use_full_pb) {
            int fe = eval_batch_avx2(crit_pb, cand, out_wires, &cex, 48);
            if (fe != 0) {
                for (const auto& s : cex) add_w(s);
                rebuild_active();
                return false;
            }
            if (full_pb.num_states == 0) {
                auto all = task.enum_all_states();
                full_pb = pack_states_avx2(task, all);
            }
            assert(eval_batch_avx2(full_pb, cand, out_wires) == 0);
            assert(verify_pruned_half_ce_exhaustive(task, cand, out_wires, full_pb));
        } else {
            State sc{};
            if (!verify_cadical_exact(task, cand, out_wires, &sc)) {
                add_w(sc);
                rebuild_active();
                return false;
            }
        }
        assert(verify_cadical_exact(task, cand, out_wires));
        // Greedy prune any remaining redundant gates!
        cand = greedy_prune_ces(task, cand, out_wires, use_full_pb ? &crit_pb : nullptr, !use_full_pb);
        auto st = analyze_and_prune(n, cand, out_wires, task.sort_all);
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("[GLS %s %.1fs] VERIFIED! L=%d D=%d (F=%d H=%d ops=%d) active=%zu\n",
               task.name.c_str(), el, st.L, st.D, st.F, st.H, st.ops, active_states.size());
        fflush(stdout);
        string fname = out_dir + "/" + task.name + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
        string pm = use_full_pb ? "exhaustive_swar+cadical_unsat" : "cadical_tseitin_unsat";
        save_window_json(fname, task, st.pruned, out_wires, pm, "guided-local-search");
        return true;
    };

    // Start from valid nw
    nw = analyze_and_prune(n, nw, out_wires, task.sort_all).pruned;
    if (eval_batch_avx2(active_pb, nw, out_wires) == 0 && (max_D == 0 || compute_depth(n, nw) <= max_D)) {
        verify_and_save(nw);
    }

    vector<CE> best_valid = nw;
    vector<int> fail_idx;

    while (((int)best_valid.size() > target_L || (max_D > 0 && compute_depth(n, best_valid) > max_D)) &&
           chrono::duration<double>(chrono::steady_clock::now() - t0).count() < total_secs) {
        // Choose next candidate by deleting least-damaging CE from best_valid!
        vector<CE> cur = best_valid;
        int cur_d_val = compute_depth(n, cur);
        bool shrinking_depth_only = (max_D > 0 && cur_d_val > max_D);
        if (shrinking_depth_only) {
            // Add slack CEs up to target_L (if target_L > cur.size()) so GLS has extra wires to flatten depth!
            while ((int)cur.size() < target_L) {
                int a = rng.randint(n), b = rng.randint(n - 1);
                if (b >= a) b++;
                if (a > b) swap(a, b);
                cur.insert(cur.begin() + rng.randint((int)cur.size() + 1), {a, b});
            }
        } else {
            // Find top-3 least-damaging deletions and pick randomly among them for diversity!
            vector<pair<int, int>> del_scores;
            for (int i = 0; i < (int)cur.size(); i++) {
                CE sv = cur[i];
                cur.erase(cur.begin() + i);
                int e = eval_batch_avx2(active_pb, cur, out_wires);
                del_scores.push_back({e, i});
                cur.insert(cur.begin() + i, sv);
            }
            sort(del_scores.begin(), del_scores.end());
            int pick = rng.randint(min(8, (int)del_scores.size()));
            cur.erase(cur.begin() + del_scores[pick].second);
        }

        // Reset penalties lightly
        fill(pen.begin(), pen.end(), 1);
        fill(blk_boosted.begin(), blk_boosted.end(), 0);

        auto [raw_e, w_e] = eval_gls_weighted(active_pb, cur, out_wires, pen, blk_boosted);
        int cd = max_D > 0 ? compute_depth(n, cur) : 0;
        int cur_obj = w_e + (max_D > 0 && cd > max_D ? (cd - max_D) * 20 : 0);
        int best_raw = raw_e;
        int stag = 0;
        int gls_boosts = 0;
        bool solved = false;
        int cur_L = (int)cur.size();

        // Run up to 2.5M GLS repair moves (~1.5-2.5s per restart!) so err=1 finishes!
        for (int step = 0; step < 2500000; step++) {
            if ((step & 4095) == 0 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() >= total_secs)
                break;

            if (raw_e == 0 && (max_D == 0 || cd <= max_D)) {
                vector<CE> tmp = cur;
                if (verify_and_save(tmp)) {
                    best_valid = tmp;
                    solved = true;
                    break;
                } else {
                    // Counterexamples added to active_pb! Re-evaluate
                    tie(raw_e, w_e) = eval_gls_weighted(active_pb, cur, out_wires, pen, blk_boosted);
                    cd = max_D > 0 ? compute_depth(n, cur) : 0;
                    cur_obj = w_e + (max_D > 0 && cd > max_D ? (cd - max_D) * 20 : 0);
                    best_raw = raw_e;
                    stag = 0;
                }
            }

            // GLS penalty update when stuck!
            if (stag >= 1200) {
                stag = 0;
                gls_boosts++;
                tie(raw_e, w_e) = eval_gls_weighted(active_pb, cur, out_wires, pen, blk_boosted, &fail_idx);
                uint32_t mxp = 1;
                for (int sidx : fail_idx) {
                    pen[sidx]++;
                    blk_boosted[sidx / 256] = 1;
                    mxp = max(mxp, pen[sidx]);
                }
                if (mxp > 128) {
                    for (size_t i = 0; i < pen.size(); i++) pen[i] = max(1u, pen[i] >> 1);
                }
                tie(raw_e, w_e) = eval_gls_weighted(active_pb, cur, out_wires, pen, blk_boosted);
                cur_obj = w_e + (max_D > 0 && cd > max_D ? (cd - max_D) * 20 : 0);
                // Every 15 boosts, apply a 2-gate perturbation kick
                if (gls_boosts % 15 == 0) {
                    for (int k = 0; k < 2; k++) {
                        int idx = rng.randint(cur_L);
                        int a = cur[idx].i, b = cur[idx].j;
                        if (rng.randint(2) == 0) { a = rng.randint(n - 1); if (a >= b) a++; }
                        else { b = rng.randint(n - 1); if (b >= a) b++; }
                        if (a > b) swap(a, b);
                        cur[idx] = {a, b};
                    }
                    tie(raw_e, w_e) = eval_gls_weighted(active_pb, cur, out_wires, pen, blk_boosted);
                    cd = max_D > 0 ? compute_depth(n, cur) : 0;
                    cur_obj = w_e + (max_D > 0 && cd > max_D ? (cd - max_D) * 20 : 0);
                }
            }

            // Propose a move (fast stochastic hill-climb + weight-scaled SA noise on GLS objective)
            double avg_w = raw_e > 0 ? (double)w_e / (double)raw_e : 1.0;
            double temp = (stag < 400) ? (0.35 * avg_w) : (1.1 * avg_w);
            int mv = rng.randint(100);
            if (mv < 60) {
                int idx = rng.randint(cur_L);
                if (max_D > 0 && cd > max_D && rng.randint(100) < 60) {
                    auto cr = critical_ce_indices(n, cur);
                    if (!cr.empty()) idx = cr[rng.randint((int)cr.size())];
                }
                CE old = cur[idx];
                int a = old.i, b = old.j;
                if (rng.randint(2) == 0) { a = rng.randint(n - 1); if (a >= b) a++; }
                else { b = rng.randint(n - 1); if (b >= a) b++; }
                if (a > b) swap(a, b);
                cur[idx] = {a, b};
                auto [nr, nw_e] = eval_gls_weighted(active_pb, cur, out_wires, pen, blk_boosted);
                int nd = max_D > 0 ? compute_depth(n, cur) : 0;
                int nobj = nw_e + (max_D > 0 && nd > max_D ? (nd - max_D) * 20 : 0);
                if (nobj <= cur_obj || rng.uniform() < exp((double)(cur_obj - nobj) / temp)) {
                    if (nobj < cur_obj || nr < best_raw) stag = 0; else stag++;
                    if (nr < best_raw) best_raw = nr;
                    raw_e = nr; w_e = nw_e; cd = nd; cur_obj = nobj;
                } else { cur[idx] = old; stag++; }
            } else if (mv < 82 && cur_L >= 2) {
                int a = rng.randint(cur_L), b = rng.randint(cur_L);
                if (a == b) continue;
                CE tmp = cur[a];
                cur.erase(cur.begin() + a);
                cur.insert(cur.begin() + b, tmp);
                auto [nr, nw_e] = eval_gls_weighted(active_pb, cur, out_wires, pen, blk_boosted);
                int nd = max_D > 0 ? compute_depth(n, cur) : 0;
                int nobj = nw_e + (max_D > 0 && nd > max_D ? (nd - max_D) * 20 : 0);
                if (nobj <= cur_obj || rng.uniform() < exp((double)(cur_obj - nobj) / temp)) {
                    if (nobj < cur_obj || nr < best_raw) stag = 0; else stag++;
                    if (nr < best_raw) best_raw = nr;
                    raw_e = nr; w_e = nw_e; cd = nd; cur_obj = nobj;
                } else {
                    cur.erase(cur.begin() + b);
                    cur.insert(cur.begin() + a, tmp);
                    stag++;
                }
            } else {
                // Replace whole CE
                int idx = rng.randint(cur_L);
                CE old = cur[idx];
                int a = rng.randint(n), b = rng.randint(n - 1);
                if (b >= a) b++;
                if (a > b) swap(a, b);
                cur[idx] = {a, b};
                auto [nr, nw_e] = eval_gls_weighted(active_pb, cur, out_wires, pen, blk_boosted);
                int nd = max_D > 0 ? compute_depth(n, cur) : 0;
                int nobj = nw_e + (max_D > 0 && nd > max_D ? (nd - max_D) * 20 : 0);
                if (nobj <= cur_obj || rng.uniform() < exp((double)(cur_obj - nobj) / temp)) {
                    if (nobj < cur_obj || nr < best_raw) stag = 0; else stag++;
                    if (nr < best_raw) best_raw = nr;
                    raw_e = nr; w_e = nw_e; cd = nd; cur_obj = nobj;
                } else { cur[idx] = old; stag++; }
            }
        }
        if (!solved) {
            printf("[GLS %s] Restarting from L=%zu (best_raw=%d at L=%d)\n",
                   task.name.c_str(), best_valid.size(), best_raw, cur_L);
            fflush(stdout);
        }
    }
}

// ============================================================================
// CaDiCaL SAT-LNS (Sliding-Window Size & Depth Compression) + Neutral Surf Remix
// ============================================================================
static bool sat_lns_replace_window(
    const WindowTask& task,
    const vector<CE>& prefix,
    const vector<CE>& suffix,
    const vector<int>& touched, // sorted global wire indices allowed in replacement
    const vector<int>& out_wires,
    int try_D,
    int max_ce,
    int timeout_ms,
    const PackedBatch256& crit_pb,
    vector<CE>& out_repl
) {
    const int n = task.n;
    const int W = (int)touched.size();
    if (W < 2 || try_D <= 0) return false;

    auto t0 = chrono::steady_clock::now();
    SatHelper sh;
    TimeoutTerminator term;
    term.deadline = t0 + chrono::milliseconds(timeout_ms);
    sh.solver.connect_terminator(&term);

    // Local pairs among touched wires (u < v -> global touched[u] < touched[v])
    vector<pair<int, int>> pairs;
    for (int u = 0; u < W; u++)
        for (int v = u + 1; v < W; v++)
            pairs.push_back({u, v});
    const int P = (int)pairs.size();
    vector<vector<pair<int, int>>> inc(W);
    for (int pi = 0; pi < P; pi++) {
        inc[pairs[pi].first].push_back({pi, 0});
        inc[pairs[pi].second].push_back({pi, 1});
    }

    vector<vector<int>> g(try_D, vector<int>(P, 0));
    vector<vector<int>> idle(try_D, vector<int>(W, 0));
    vector<int> all_g;
    bool is_layer0 = prefix.empty();
    for (int l = 0; l < try_D; l++) {
        for (int pi = 0; pi < P; pi++) {
            int ga = touched[pairs[pi].first], gb = touched[pairs[pi].second];
            if (is_layer0 && l == 0 && task.same_run(ga, gb)) continue;
            int v = sh.new_var();
            g[l][pi] = v;
            all_g.push_back(v);
        }
        for (int u = 0; u < W; u++) {
            int iv = sh.new_var();
            idle[l][u] = iv;
            vector<int> e1 = {iv};
            for (auto [pi, _] : inc[u]) if (g[l][pi]) e1.push_back(g[l][pi]);
            sh.encode_exactly_one(e1);
        }
    }
    if (max_ce > 0) sh.enforce_at_most(all_g, max_ce);

    // Prune fixed suffix to live-only gates for fast constant-folded encoding
    auto suf_st = analyze_and_prune(n, suffix, out_wires, task.sort_all);

    const int F_FALSE = 0;
    const int F_TRUE = numeric_limits<int>::max();
    auto fneg = [&](int x) { return x == F_FALSE ? F_TRUE : (x == F_TRUE ? F_FALSE : -x); };
    auto add_fcl = [&](initializer_list<int> ls) {
        for (int l : ls) if (l == F_TRUE) return;
        for (int l : ls) if (l != F_FALSE) sh.solver.add(l);
        sh.solver.add(0);
    };
    auto imp_and = [&](int a, int b, int c, int d) {
        add_fcl({fneg(a), fneg(b), c});
        add_fcl({fneg(a), fneg(b), d});
        add_fcl({fneg(a), b, fneg(c), fneg(d)});
    };
    auto imp_or = [&](int a, int b, int c, int d) {
        add_fcl({fneg(a), b, fneg(c)});
        add_fcl({fneg(a), b, fneg(d)});
        add_fcl({fneg(a), fneg(b), c, d});
    };
    auto f_and = [&](int a, int b) -> int {
        if (a == F_FALSE || b == F_FALSE) return F_FALSE;
        if (a == F_TRUE) return b;
        if (b == F_TRUE || a == b) return a;
        int lo = sh.new_var();
        sh.cl(-lo, a); sh.cl(-lo, b); sh.cl(-a, -b, lo);
        return lo;
    };
    auto f_or = [&](int a, int b) -> int {
        if (a == F_TRUE || b == F_TRUE) return F_TRUE;
        if (a == F_FALSE) return b;
        if (b == F_FALSE || a == b) return a;
        int hi = sh.new_var();
        sh.cl(-a, hi); sh.cl(-b, hi); sh.cl(-hi, a, b);
        return hi;
    };

    auto add_example = [&](const State& s) {
        // 1) Concretely simulate prefix
        uint8_t bits[128];
        for (int w = 0; w < n; w++) bits[w] = s.get(w) ? 1 : 0;
        for (auto c : prefix) {
            if (bits[c.i] > bits[c.j]) swap(bits[c.i], bits[c.j]);
        }
        vector<int> cur(n);
        for (int w = 0; w < n; w++) cur[w] = bits[w] ? F_TRUE : F_FALSE;

        // 2) Encode try_D SAT layers on touched wires
        vector<int> loc(W);
        for (int u = 0; u < W; u++) loc[u] = cur[touched[u]];
        for (int l = 0; l < try_D; l++) {
            vector<int> nxt(W);
            for (int u = 0; u < W; u++) nxt[u] = sh.new_var();
            for (int u = 0; u < W; u++) {
                int iv = idle[l][u];
                add_fcl({-iv, -nxt[u], loc[u]});
                add_fcl({-iv, nxt[u], fneg(loc[u])});
                for (auto [pi, role] : inc[u]) {
                    int gv = g[l][pi];
                    if (!gv) continue;
                    int a = pairs[pi].first, b = pairs[pi].second;
                    if (role == 0) imp_and(gv, nxt[u], loc[a], loc[b]);
                    else imp_or(gv, nxt[u], loc[a], loc[b]);
                }
            }
            loc.swap(nxt);
        }
        for (int u = 0; u < W; u++) cur[touched[u]] = loc[u];

        // 3) Constant-folded fixed suffix
        for (size_t idx = 0; idx < suf_st.pruned.size(); idx++) {
            auto c = suf_st.pruned[idx];
            uint8_t kd = suf_st.kind[idx];
            int a = cur[c.i], b = cur[c.j];
            if (kd & 1) cur[c.i] = f_and(a, b);
            if (kd & 2) cur[c.j] = f_or(a, b);
        }

        // 4) Postcondition
        for (size_t p = 0; p < out_wires.size(); p++) {
            int want = task.expected_out_bit(s, (int)p);
            int lit = want ? cur[out_wires[p]] : fneg(cur[out_wires[p]]);
            if (lit == F_FALSE) { sh.cl(vector<int>{}); return; }
            if (lit != F_TRUE) sh.cl(lit);
        }
    };

    // Seed CEGIS with up to 24 spread critical states
    int step = max(1, crit_pb.num_states / 24);
    for (int i = 0; i < crit_pb.num_states; i += step) add_example(crit_pb.raw_states[i]);

    while (true) {
        int res = sh.solver.solve();
        if (res != 10) return false; // UNSAT or timeout
        vector<CE> repl;
        for (int l = 0; l < try_D; l++)
            for (int pi = 0; pi < P; pi++)
                if (g[l][pi] && sh.solver.val(g[l][pi]) > 0)
                    repl.push_back({touched[pairs[pi].first], touched[pairs[pi].second]});
        vector<CE> full;
        full.reserve(prefix.size() + repl.size() + suffix.size());
        full.insert(full.end(), prefix.begin(), prefix.end());
        full.insert(full.end(), repl.begin(), repl.end());
        full.insert(full.end(), suffix.begin(), suffix.end());
        vector<State> cex;
        if (eval_batch_avx2(crit_pb, full, out_wires, &cex, 8) == 0) {
            out_repl = std::move(repl);
            return true;
        }
        for (const auto& s : cex) add_example(s);
    }
}

static void run_sat_lns(
    const WindowTask& task,
    vector<CE> nw,
    vector<int> out_wires,
    const string& mode, // "size" or "depth"
    int total_secs,
    const string& out_dir,
    uint64_t seed
) {
    Rng rng(seed);
    const int n = task.n;
    auto t0 = chrono::steady_clock::now();
    auto crit = task.enum_critical_states();
    auto crit_pb = pack_states_avx2(task, crit);
    PackedBatch256 full_pb;

    auto verify_and_save = [&](const vector<CE>& cand, const char* tag) {
        auto st = analyze_and_prune(n, cand, out_wires, task.sort_all);
        if (full_pb.num_states == 0) {
            auto all = task.enum_all_states();
            full_pb = pack_states_avx2(task, all);
        }
        assert(eval_batch_avx2(full_pb, st.pruned, out_wires) == 0);
        assert(verify_pruned_half_ce_exhaustive(task, st.pruned, out_wires, full_pb));
        assert(verify_cadical_exact(task, st.pruned, out_wires));
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("[SAT-LNS-%s %s %.1fs] VERIFIED! L=%d D=%d (F=%d H=%d ops=%d) [%s]\n",
               mode.c_str(), task.name.c_str(), el, st.L, st.D, st.F, st.H, st.ops, tag);
        fflush(stdout);
        string fname = out_dir + "/" + task.name + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
        save_window_json(fname, task, st.pruned, out_wires, "exhaustive_swar+cadical_unsat", "sat-lns compression");
    };

    nw = analyze_and_prune(n, nw, out_wires, task.sort_all).pruned;
    assert(eval_batch_avx2(crit_pb, nw, out_wires) == 0);
    printf("[SAT-LNS-%s %s] Start L=%zu D=%d crit=%d\n",
           mode.c_str(), task.name.c_str(), nw.size(), compute_depth(n, nw), crit_pb.num_states);
    fflush(stdout);

    // Quick neutral remix on crit_pb (<= 2s) to diversify gate adjacencies between SAT sweeps
    auto neutral_remix = [&](vector<CE>& cur, int steps, int max_D_cap) {
        // Fast filter batch (<= 512 states)
        vector<State> fs;
        int stp = max(1, crit_pb.num_states / 512);
        for (int i = 0; i < crit_pb.num_states && fs.size() < 512; i += stp) fs.push_back(crit_pb.raw_states[i]);
        auto fpb = pack_states_avx2(task, fs);
        int m = (int)cur.size();
        for (int s = 0; s < steps; s++) {
            int idx = rng.randint(m);
            if (rng.randint(2) == 0) {
                int pos = rng.randint(m);
                if (pos == idx) continue;
                CE tmp = cur[idx];
                cur.erase(cur.begin() + idx);
                cur.insert(cur.begin() + pos, tmp);
                if ((max_D_cap > 0 && compute_depth(n, cur) > max_D_cap) ||
                    eval_batch_avx2(fpb, cur, out_wires) != 0 ||
                    eval_batch_avx2(crit_pb, cur, out_wires) != 0) {
                    cur.erase(cur.begin() + pos);
                    cur.insert(cur.begin() + idx, tmp);
                }
            } else {
                CE old = cur[idx];
                int a = old.i, b = old.j;
                if (rng.randint(2) == 0) { a = rng.randint(n - 1); if (a >= b) a++; }
                else { b = rng.randint(n - 1); if (b >= a) b++; }
                if (a > b) swap(a, b);
                cur[idx] = {a, b};
                if ((max_D_cap > 0 && compute_depth(n, cur) > max_D_cap) ||
                    eval_batch_avx2(fpb, cur, out_wires) != 0 ||
                    eval_batch_avx2(crit_pb, cur, out_wires) != 0) {
                    cur[idx] = old;
                }
            }
        }
    };

    int round = 0;
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < total_secs) {
        round++;
        bool improved = false;

        if (mode == "depth") {
            auto layers = split_layers(n, nw);
            int D = (int)layers.size();
            // Try compressing every band of B=3 layers -> 2 layers (and B=4 -> 3 layers!)
            for (int B : {3, 4}) {
                for (int l0 = 0; l0 + B <= D && chrono::duration<double>(chrono::steady_clock::now() - t0).count() < total_secs; l0++) {
                    vector<CE> pref, mid, suf;
                    for (int l = 0; l < l0; l++) pref.insert(pref.end(), layers[l].begin(), layers[l].end());
                    for (int l = l0; l < l0 + B; l++) mid.insert(mid.end(), layers[l].begin(), layers[l].end());
                    for (int l = l0 + B; l < D; l++) suf.insert(suf.end(), layers[l].begin(), layers[l].end());

                    vector<int> touched;
                    if (n <= 27 && B == 3) {
                        // Allow ALL wires on 3->2 band for maximum flexibility!
                        touched.resize(n);
                        iota(touched.begin(), touched.end(), 0);
                    } else {
                        set<int> ws;
                        for (auto c : mid) { ws.insert(c.i); ws.insert(c.j); }
                        for (int w : ws) touched.push_back(w);
                        if ((int)touched.size() > 20) continue;
                    }

                    vector<CE> repl;
                    int tms = (B == 3) ? 4000 : 7000;
                    if (sat_lns_replace_window(task, pref, suf, touched, out_wires, B - 1, 0, tms, crit_pb, repl)) {
                        vector<CE> full = pref;
                        full.insert(full.end(), repl.begin(), repl.end());
                        full.insert(full.end(), suf.begin(), suf.end());
                        full = greedy_prune_ces(task, full, out_wires, &crit_pb, false);
                        if (compute_depth(n, full) < D) {
                            nw = full;
                            verify_and_save(nw, B == 3 ? "band 3->2" : "band 4->3");
                            improved = true;
                            break;
                        }
                    }
                }
                if (improved) break;
            }
            if (!improved) {
                // Remix neutrally keeping D <= current D!
                neutral_remix(nw, 2500, D);
            }
        } else {
            // SIZE compression: reorder into layers, pick contiguous gate windows [lo..hi) with <= 14 touched wires
            int m = (int)nw.size();
            vector<int> starts;
            for (int lo = 0; lo + 5 < m; lo += 2) starts.push_back(lo);
            for (int k = (int)starts.size() - 1; k > 0; k--) swap(starts[k], starts[rng.randint(k + 1)]);

            for (int lo : starts) {
                if (chrono::duration<double>(chrono::steady_clock::now() - t0).count() >= total_secs) break;
                // Grow hi until K in [7..13] and touched <= 14
                int target_K = 8 + rng.randint(6); // 8..13
                int hi = min(m, lo + target_K);
                set<int> ws;
                for (int idx = lo; idx < hi; idx++) { ws.insert(nw[idx].i); ws.insert(nw[idx].j); }
                while ((int)ws.size() > 14 && hi - lo > 6) {
                    hi--;
                    ws.clear();
                    for (int idx = lo; idx < hi; idx++) { ws.insert(nw[idx].i); ws.insert(nw[idx].j); }
                }
                int K = hi - lo;
                if (K < 6 || (int)ws.size() > 14) continue;

                vector<CE> pref(nw.begin(), nw.begin() + lo);
                vector<CE> mid(nw.begin() + lo, nw.begin() + hi);
                vector<CE> suf(nw.begin() + hi, nw.end());
                vector<int> touched(ws.begin(), ws.end());
                int mid_D = compute_depth(n, mid);
                int try_D = min(mid_D + 1, 6);

                vector<CE> repl;
                if (sat_lns_replace_window(task, pref, suf, touched, out_wires, try_D, K - 1, 2500, crit_pb, repl)) {
                    vector<CE> full = pref;
                    full.insert(full.end(), repl.begin(), repl.end());
                    full.insert(full.end(), suf.begin(), suf.end());
                    full = greedy_prune_ces(task, full, out_wires, &crit_pb, false);
                    if ((int)full.size() < m) {
                        nw = full;
                        verify_and_save(nw, "window K->K-1");
                        improved = true;
                        break;
                    }
                }
            }
            if (!improved) {
                // Also try a 2-layer / 3-layer slice compression on wire-grouped subset, plus neutral remix!
                neutral_remix(nw, 3000, 0);
            }
        }
    }
    printf("[SAT-LNS-%s %s] Done after %d rounds: final L=%zu D=%d\n",
           mode.c_str(), task.name.c_str(), round, nw.size(), compute_depth(n, nw));
}

// ============================================================================
// Fixed-Depth Matching SA (`layer-forge`): ZERO depth penalty + joint (err, L) optimization!
// Explicitly maintains D disjoint matchings partner[l][0..N-1], enabling 600k moves/sec
// and escaping local minima cleanly to discover ultra-low-depth AND ultra-low-L networks!
// ============================================================================
static pair<vector<CE>, vector<int>> load_window_json(const string& path);

// Hybrid SA-to-SAT Suffix Repair: takes a near-valid directed network (err = 1..20)
// and lets CaDiCaL SAT synthesize an exact replacement for the last B layers (depth_mode)
// or last K gates (size_mode) to achieve err == 0 on ALL crit_pb!
static bool try_sat_suffix_repair(
    const WindowTask& task,
    const vector<CE>& dir_nw,
    const vector<int>& dir_ow,
    bool depth_mode,
    int target_D,
    int target_L,
    const PackedBatch256& crit_pb,
    vector<CE>& out_std_nw,
    vector<int>& out_std_ow
) {
    const int n = task.n;
    vector<pair<int, int>> dpairs;
    dpairs.reserve(dir_nw.size());
    for (auto c : dir_nw) dpairs.push_back({c.i, c.j});
    auto [std_nw, std_ow] = to_standard_form(n, dpairs, dir_ow);

    if (depth_mode) {
        auto layers = split_layers(n, std_nw);
        int D = (int)layers.size();
        if (D > target_D) return false;
        // Pad empty layers if D < target_D
        while ((int)layers.size() < target_D) layers.push_back({});
        D = target_D;
        for (int B : {3, 4}) {
            if (B > D) continue;
            // Try tail window [D-B..D) and shifted [D-B-1..D-1)
            vector<int> starts = {D - B};
            if (D - B - 1 >= 1) starts.push_back(D - B - 1);
            for (int l0 : starts) {
                vector<CE> pref, mid, suf;
                for (int l = 0; l < l0; l++) pref.insert(pref.end(), layers[l].begin(), layers[l].end());
                for (int l = l0; l < l0 + B; l++) mid.insert(mid.end(), layers[l].begin(), layers[l].end());
                for (int l = l0 + B; l < D; l++) suf.insert(suf.end(), layers[l].begin(), layers[l].end());

                // Collect live wires entering the tail (back-trace from std_ow through suf + mid!)
                vector<uint8_t> live(n, 0);
                for (int w : std_ow) live[w] = 1;
                for (int k = (int)suf.size() - 1; k >= 0; k--) {
                    if (live[suf[k].i] || live[suf[k].j]) { live[suf[k].i] = 1; live[suf[k].j] = 1; }
                }
                set<int> ws;
                for (int w = 0; w < n; w++) if (live[w]) ws.insert(w);
                for (int k = (int)mid.size() - 1; k >= 0; k--) {
                    if (ws.count(mid[k].i) || ws.count(mid[k].j)) {
                        ws.insert(mid[k].i);
                        ws.insert(mid[k].j);
                    }
                }
                // If too small (< 8), add a few other mid-touched wires up to 14
                for (auto c : mid) {
                    if (ws.size() >= 14) break;
                    ws.insert(c.i);
                    if (ws.size() < 14) ws.insert(c.j);
                }
                if ((int)ws.size() > 16 || ws.size() < 2) continue;
                vector<int> touched(ws.begin(), ws.end());
                vector<CE> repl;
                int tms = (B == 3) ? 2500 : 4000;
                if (sat_lns_replace_window(task, pref, suf, touched, std_ow, B, 0, tms, crit_pb, repl)) {
                    vector<CE> full = pref;
                    full.insert(full.end(), repl.begin(), repl.end());
                    full.insert(full.end(), suf.begin(), suf.end());
                    full = greedy_prune_ces(task, full, std_ow, &crit_pb, false);
                    if (compute_depth(n, full) <= target_D) {
                        out_std_nw = std::move(full);
                        out_std_ow = std_ow;
                        return true;
                    }
                }
            }
        }
        return false;
    } else {
        // Size mode: replace tail window [m-K..m) (and shifted windows) with <= K gates!
        int m = (int)std_nw.size();
        if (m > target_L) return false;
        // First prune dead tail gates so remaining budget slack is available to SAT!
        auto pr = analyze_and_prune(n, std_nw, std_ow, task.sort_all);
        std_nw = pr.pruned;
        m = (int)std_nw.size();
        int slack = target_L - m;
        for (int K : {10, 14, 18}) {
            if (K > m) continue;
            for (int shift : {0, 4}) {
                int hi = m - shift;
                int lo = hi - K;
                if (lo < 0) continue;
                vector<CE> pref(std_nw.begin(), std_nw.begin() + lo);
                vector<CE> mid(std_nw.begin() + lo, std_nw.begin() + hi);
                vector<CE> suf(std_nw.begin() + hi, std_nw.end());
                set<int> ws;
                for (auto c : mid) { ws.insert(c.i); ws.insert(c.j); }
                if (shift == 0) for (int w : std_ow) ws.insert(w);
                if ((int)ws.size() > 15 || ws.size() < 2) continue;
                vector<int> touched(ws.begin(), ws.end());
                int try_D = min(7, max(4, compute_depth(n, mid) + 1));
                vector<CE> repl;
                if (sat_lns_replace_window(task, pref, suf, touched, std_ow, try_D, K + slack, 3000, crit_pb, repl)) {
                    vector<CE> full = pref;
                    full.insert(full.end(), repl.begin(), repl.end());
                    full.insert(full.end(), suf.begin(), suf.end());
                    full = greedy_prune_ces(task, full, std_ow, &crit_pb, false);
                    if ((int)full.size() <= target_L) {
                        out_std_nw = std::move(full);
                        out_std_ow = std_ow;
                        return true;
                    }
                }
            }
        }
        return false;
    }
}

static void run_layer_forge(
    const WindowTask& task,
    int D,
    int total_secs,
    int restarts,
    const string& out_dir,
    const string& seed_json,
    uint64_t base_seed
) {
    const int n = task.n;
    auto t0 = chrono::steady_clock::now();
    vector<int> out_wires;
    for (const auto& os : task.outputs) out_wires.push_back(os.rank);

    auto crit = task.enum_critical_states();
    auto crit_pb = pack_states_avx2(task, crit);
    PackedBatch256 full_pb;

    Rng rng(base_seed);
    vector<State> active_states;
    unordered_set<State, StateHash> seen;
    auto add_w = [&](const State& s) {
        if (seen.insert(s).second) active_states.push_back(s);
    };
    if (crit_pb.num_states <= 2048) {
        for (const auto& s : crit_pb.raw_states) add_w(s);
    } else {
        int want = 1536;
        int stp = max(1, crit_pb.num_states / want);
        for (int i = 0; i < crit_pb.num_states && (int)active_states.size() < want; i += stp)
            add_w(crit_pb.raw_states[i]);
        for (int k = 0; k < 512; k++) add_w(crit_pb.raw_states[rng.randint(crit_pb.num_states)]);
    }
    auto active_pb = pack_states_avx2(task, active_states);
    PackedBatch256 hard_pb;
    int hard_mult = 0;

    printf("[LAYER-FORGE-DIR %s D=%d] N=%d active=%zu crit=%d\n",
           task.name.c_str(), D, n, active_states.size(), crit_pb.num_states);
    fflush(stdout);

    vector<CE> seed_nw;
    if (!seed_json.empty() && seed_json != "none") {
        auto [snw, sow] = load_window_json(seed_json);
        seed_nw = snw;
        out_wires = sow;
    }

    int best_L_found = INT_MAX;
    int best_D_found = D;
    vector<CE> best_dir_nw;

    auto extract_ces = [&](const vector<array<int8_t, 128>>& part, const vector<array<int8_t, 128>>& dmin) {
        vector<CE> nw;
        nw.reserve(D * (n / 2));
        for (int l = 0; l < D; l++) {
            for (int w = 0; w < n; w++) {
                int p = part[l][w];
                if (p >= 0 && dmin[l][w]) nw.push_back({w, p});
            }
        }
        return nw;
    };

    auto load_into_part = [&](const vector<CE>& nw, vector<array<int8_t, 128>>& part, vector<array<int8_t, 128>>& dmin) -> bool {
        auto lys = split_layers(n, nw);
        if ((int)lys.size() > D) return false;
        for (int l = 0; l < D; l++) { part[l].fill(-1); dmin[l].fill(0); }
        for (int l = 0; l < (int)lys.size(); l++) {
            for (auto c : lys[l]) {
                part[l][c.i] = (int8_t)c.j; dmin[l][c.i] = 1;
                part[l][c.j] = (int8_t)c.i; dmin[l][c.j] = 0;
            }
        }
        return true;
    };

    auto eval_batch_fast = [&](const PackedBatch256& pb, const CE* ces, int nce) -> int {
        int total_err = 0;
        alignas(32) __m256i w[128];
        for (int b = 0; b < pb.num_blocks; b++) {
            memcpy(w, &pb.wires[(size_t)b * n], sizeof(Vec256) * n);
            for (int c = 0; c < nce; c++) {
                int i = ces[c].i, j = ces[c].j;
                __m256i a = w[i], bv = w[j];
                w[i] = _mm256_and_si256(a, bv);
                w[j] = _mm256_or_si256(a, bv);
            }
            __m256i vm = pb.valid_mask[b];
            for (size_t p = 0; p < out_wires.size(); p++) {
                __m256i diff = _mm256_and_si256(
                    _mm256_xor_si256(w[out_wires[p]], pb.exp_out[(size_t)b * pb.num_outputs + p]),
                    vm
                );
                total_err += popcnt256(diff);
            }
        }
        return total_err;
    };

    auto eval_part_avx2 = [&](const vector<array<int8_t, 128>>& part, const vector<array<int8_t, 128>>& dmin, int& nce_out, int& raw_err_out) -> int {
        CE ces[1024];
        int nce = 0;
        for (int l = 0; l < D; l++) {
            for (int i = 0; i < n; i++) {
                int p = part[l][i];
                if (p >= 0 && dmin[l][i]) ces[nce++] = {i, p};
            }
        }
        nce_out = nce;
        int raw = eval_batch_fast(active_pb, ces, nce);
        raw_err_out = raw;
        return raw;
    };

    auto verify_and_record = [&](vector<CE> dir_cand, int r_idx) -> vector<CE> {
        dir_cand = greedy_prune_ces(task, dir_cand, out_wires, &crit_pb, false);
        vector<pair<int, int>> dpairs;
        dpairs.reserve(dir_cand.size());
        for (auto c : dir_cand) dpairs.push_back({c.i, c.j});
        auto [std_nw, std_ow] = to_standard_form(n, dpairs, out_wires);
        auto st = analyze_and_prune(n, std_nw, std_ow, task.sort_all);
        if (st.D <= D && (st.L < best_L_found || (st.L == best_L_found && st.D < best_D_found))) {
            if (full_pb.num_states == 0) {
                auto all = task.enum_all_states();
                full_pb = pack_states_avx2(task, all);
            }
            assert(eval_batch_avx2(full_pb, st.pruned, std_ow) == 0);
            assert(verify_pruned_half_ce_exhaustive(task, st.pruned, std_ow, full_pb));
            assert(verify_cadical_exact(task, st.pruned, std_ow));
            best_L_found = st.L;
            best_D_found = st.D;
            best_dir_nw = dir_cand;
            double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            printf("[LAYER-FORGE-DIR %s D=%d %.1fs] VERIFIED! L=%d D=%d (F=%d H=%d ops=%d) r=%d active=%zu\n",
                   task.name.c_str(), D, el, st.L, st.D, st.F, st.H, st.ops, r_idx, active_states.size());
            fflush(stdout);
            string fname = out_dir + "/" + task.name + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
            save_window_json(fname, task, st.pruned, std_ow, "exhaustive_swar+cadical_unsat", "directed fixed-depth matching SA");
        }
        return dir_cand;
    };

    int per_restart_secs = max(5, total_secs / max(1, restarts));
    for (int r = 0; r < restarts; r++) {
        if (chrono::duration<double>(chrono::steady_clock::now() - t0).count() >= total_secs) break;
        auto rt0 = chrono::steady_clock::now();
        double restart_budget = (double)per_restart_secs;
        Rng rrng(base_seed ^ ((uint64_t)(r + 1) * 0x9e3779b97f4a7c15ULL) ^ ((uint64_t)D * 1315423911ULL));

        vector<array<int8_t, 128>> part(D), dmin(D);
        for (int l = 0; l < D; l++) { part[l].fill(-1); dmin[l].fill(0); }

        int L_cap = INT_MAX;
        if (!best_dir_nw.empty() && r > 0) {
            load_into_part(best_dir_nw, part, dmin);
            L_cap = best_L_found - 1;
            vector<pair<int, int>> edges;
            for (int l = 0; l < D; l++)
                for (int i = 0; i < n; i++)
                    if (part[l][i] >= 0 && dmin[l][i]) edges.push_back({l, i});
            if (!edges.empty()) {
                auto [el, ei] = edges[rrng.randint((int)edges.size())];
                int ej = part[el][ei];
                part[el][ei] = -1; part[el][ej] = -1; dmin[el][ei] = 0; dmin[el][ej] = 0;
            }
        } else if (!seed_nw.empty() && r % 2 == 0) {
            auto lys = split_layers(n, seed_nw);
            for (int l = 0; l < min(D, (int)lys.size()); l++) {
                for (auto c : lys[l]) {
                    part[l][c.i] = (int8_t)c.j; dmin[l][c.i] = 1;
                    part[l][c.j] = (int8_t)c.i; dmin[l][c.j] = 0;
                }
            }
        } else {
            bool sym_init = (r % 4 != 3);
            for (int l = 0; l < D; l++) {
                vector<int> ws(n);
                iota(ws.begin(), ws.end(), 0);
                for (int k = n - 1; k > 0; k--) swap(ws[k], ws[rrng.randint(k + 1)]);
                for (int k = 0; k + 1 < n; k += 2) {
                    if (rrng.randint(100) < 82) {
                        int a = ws[k], b = ws[k + 1];
                        if (part[l][a] >= 0 || part[l][b] >= 0) continue;
                        if (l == 0 && task.same_run(a, b)) continue;
                        part[l][a] = (int8_t)b; dmin[l][a] = 1;
                        part[l][b] = (int8_t)a; dmin[l][b] = 0;
                        if (sym_init) {
                            int ta = n - 1 - b, tb = n - 1 - a;
                            if (ta != a && ta != b && tb != a && tb != b && part[l][ta] < 0 && part[l][tb] < 0 && !(l == 0 && task.same_run(ta, tb))) {
                                part[l][ta] = (int8_t)tb; dmin[l][ta] = 1;
                                part[l][tb] = (int8_t)ta; dmin[l][tb] = 0;
                            }
                        }
                    }
                }
            }
        }

        hard_mult = 0;
        hard_pb = PackedBatch256{};
        int cur_nce = 0, cur_raw_err = 0;
        int cur_sc = eval_part_avx2(part, dmin, cur_nce, cur_raw_err);
        int best_r_err = cur_raw_err;
        vector<CE> best_r_nw = extract_ces(part, dmin);
        long long last_imp_step = 0;
        int cegis_hits = 0;

        double t_hi = (L_cap < INT_MAX) ? 2.2 : ((n <= 27) ? 14.0 : 22.0);
        double t_lo = 0.025;
        auto cool_t0 = rt0;
        double cool_span = restart_budget;
        auto last_imp_time = rt0;
        long long step = 0;

        while (true) {
            step++;
            if ((step & 2047) == 0) {
                auto now = chrono::steady_clock::now();
                double el_r = chrono::duration<double>(now - rt0).count();
                double el_tot = chrono::duration<double>(now - t0).count();
                if (el_r >= restart_budget || el_tot >= total_secs) break;
                if (cur_raw_err > 0 && cur_raw_err <= 16 &&
                    chrono::duration<double>(now - last_imp_time).count() >= 3.0 &&
                    chrono::duration<double>(now - cool_t0).count() >= 3.0) {
                    t_hi = min(1.4, max(0.55, 0.12 * cur_raw_err + 0.4));
                    cool_t0 = now;
                    cool_span = 3.5;
                    last_imp_time = now;
                }
            }
            double frac = min(1.0, chrono::duration<double>(chrono::steady_clock::now() - cool_t0).count() / max(1.0, cool_span));
            double temp = t_hi * pow(t_lo / t_hi, frac);

            if (cur_raw_err == 0) {
                auto cand = extract_ces(part, dmin);
                vector<State> cex;
                if (eval_batch_avx2(crit_pb, cand, out_wires, &cex, 256) == 0) {
                    auto pruned_dir = verify_and_record(cand, r);
                    L_cap = best_L_found - 1;
                    if (load_into_part(pruned_dir, part, dmin)) {
                        vector<pair<int, int>> edges;
                        for (int l = 0; l < D; l++)
                            for (int i = 0; i < n; i++)
                                if (part[l][i] >= 0 && dmin[l][i]) edges.push_back({l, i});
                        int to_del = max(1, (int)edges.size() - L_cap);
                        for (int d = 0; d < to_del && !edges.empty(); d++) {
                            int idx = rrng.randint((int)edges.size());
                            auto [el, ei] = edges[idx];
                            int ej = part[el][ei];
                            part[el][ei] = -1; part[el][ej] = -1; dmin[el][ei] = 0; dmin[el][ej] = 0;
                            edges.erase(edges.begin() + idx);
                        }
                    }
                    cur_sc = eval_part_avx2(part, dmin, cur_nce, cur_raw_err);
                    best_r_err = cur_raw_err;
                    last_imp_step = step;
                    t_hi = min(2.5, max(0.8, 0.25 * cur_raw_err + 0.5));
                    cool_t0 = chrono::steady_clock::now();
                    cool_span = 8.0;
                    last_imp_time = cool_t0;
                    double el_r = chrono::duration<double>(cool_t0 - rt0).count();
                    restart_budget = max(restart_budget, el_r + 12.0);
                    continue;
                } else {
                    cegis_hits++;
                    for (const auto& s : cex) {
                        if (active_states.size() < 16384) add_w(s);
                    }
                    if (active_states.size() >= 16384) {
                        for (size_t k = 0; k < cex.size(); k++) {
                            active_states[(cegis_hits * 256 + k) % active_states.size()] = cex[k];
                        }
                    }
                    active_pb = pack_states_avx2(task, active_states);
                    cur_sc = eval_part_avx2(part, dmin, cur_nce, cur_raw_err);
                    best_r_err = cur_raw_err;
                    last_imp_step = step;
                    t_hi = min(4.0, max(0.8, 0.20 * cur_raw_err + 0.5));
                    cool_t0 = chrono::steady_clock::now();
                    cool_span = 7.0;
                    last_imp_time = cool_t0;
                    double el_r = chrono::duration<double>(cool_t0 - rt0).count();
                    restart_budget = max(restart_budget, el_r + 12.0);
                }
            }

            int l = rrng.randint(D);
            int mv = rrng.randint(100);
            int a = rrng.randint(n);
            int8_t pa = part[l][a];

            if (mv < 14 && pa >= 0) {
                dmin[l][a] ^= 1;
                dmin[l][pa] ^= 1;
                int nn = 0, nraw = 0;
                int ns = eval_part_avx2(part, dmin, nn, nraw);
                if (ns <= cur_sc || rrng.uniform() < exp((cur_sc - ns) / temp)) {
                    cur_sc = ns; cur_nce = nn; cur_raw_err = nraw;
                    if (nraw < best_r_err) { best_r_err = nraw; best_r_nw = extract_ces(part, dmin); last_imp_step = step; last_imp_time = chrono::steady_clock::now(); }
                } else {
                    dmin[l][a] ^= 1;
                    dmin[l][pa] ^= 1;
                }
            } else if (mv < 26 && pa >= 0) {
                int8_t da = dmin[l][a], dpa = dmin[l][pa];
                part[l][a] = -1; part[l][pa] = -1; dmin[l][a] = 0; dmin[l][pa] = 0;
                int nn = 0, nraw = 0;
                int ns = eval_part_avx2(part, dmin, nn, nraw);
                if (ns <= cur_sc || rrng.uniform() < exp((cur_sc - ns) / temp)) {
                    cur_sc = ns; cur_nce = nn; cur_raw_err = nraw;
                    if (nraw < best_r_err) { best_r_err = nraw; best_r_nw = extract_ces(part, dmin); last_imp_step = step; last_imp_time = chrono::steady_clock::now(); }
                } else {
                    part[l][a] = pa; part[l][pa] = (int8_t)a; dmin[l][a] = da; dmin[l][pa] = dpa;
                }
            } else if (mv < 36 && pa >= 0 && D >= 2) {
                int l2 = rrng.randint(D - 1);
                if (l2 >= l) l2++;
                if (part[l2][a] < 0 && part[l2][pa] < 0 && !(l2 == 0 && task.same_run(a, pa))) {
                    int8_t da = dmin[l][a], dpa = dmin[l][pa];
                    part[l][a] = -1; part[l][pa] = -1; dmin[l][a] = 0; dmin[l][pa] = 0;
                    part[l2][a] = pa; part[l2][pa] = (int8_t)a; dmin[l2][a] = da; dmin[l2][pa] = dpa;
                    int nn = 0, nraw = 0;
                    int ns = eval_part_avx2(part, dmin, nn, nraw);
                    if (ns <= cur_sc || rrng.uniform() < exp((cur_sc - ns) / temp)) {
                        cur_sc = ns; cur_nce = nn; cur_raw_err = nraw;
                        if (nraw < best_r_err) { best_r_err = nraw; best_r_nw = extract_ces(part, dmin); last_imp_step = step; last_imp_time = chrono::steady_clock::now(); }
                    } else {
                        part[l2][a] = -1; part[l2][pa] = -1; dmin[l2][a] = 0; dmin[l2][pa] = 0;
                        part[l][a] = pa; part[l][pa] = (int8_t)a; dmin[l][a] = da; dmin[l][pa] = dpa;
                    }
                }
            } else if (mv < 60) {
                int c = rrng.randint(n - 1);
                if (c >= a) c++;
                if (c == pa || (l == 0 && task.same_run(a, c))) continue;
                int ta = n - 1 - c, tc = n - 1 - a;
                if (ta == a || ta == c || tc == a || tc == c || (l == 0 && task.same_run(ta, tc))) continue;
                array<int8_t, 128> sp = part[l], sd = dmin[l];
                int8_t pc = part[l][c];
                if (pa >= 0) { part[l][pa] = -1; dmin[l][pa] = 0; }
                if (pc >= 0) { part[l][pc] = -1; dmin[l][pc] = 0; }
                part[l][a] = (int8_t)c; dmin[l][a] = 1;
                part[l][c] = (int8_t)a; dmin[l][c] = 0;
                int8_t pta = part[l][ta], ptc = part[l][tc];
                if (pta >= 0) { part[l][pta] = -1; dmin[l][pta] = 0; }
                if (ptc >= 0) { part[l][ptc] = -1; dmin[l][ptc] = 0; }
                part[l][ta] = (int8_t)tc; dmin[l][ta] = 1;
                part[l][tc] = (int8_t)ta; dmin[l][tc] = 0;
                int nn = 0, nraw = 0;
                int ns = eval_part_avx2(part, dmin, nn, nraw);
                if (nn <= L_cap && (ns <= cur_sc || rrng.uniform() < exp((cur_sc - ns) / temp))) {
                    cur_sc = ns; cur_nce = nn; cur_raw_err = nraw;
                    if (nraw < best_r_err) { best_r_err = nraw; best_r_nw = extract_ces(part, dmin); last_imp_step = step; last_imp_time = chrono::steady_clock::now(); }
                } else {
                    part[l] = sp; dmin[l] = sd;
                }
            } else {
                int c = rrng.randint(n - 1);
                if (c >= a) c++;
                if (c == pa) continue;
                if (l == 0 && task.same_run(a, c)) continue;
                int8_t pc = part[l][c];
                bool two_opt = (pa >= 0 && pc >= 0 && mv < 82 && !(l == 0 && task.same_run(pa, pc)));
                int delta_nce = 1 - (pa >= 0 ? 1 : 0) - (pc >= 0 ? 1 : 0) + (two_opt ? 1 : 0);
                if (cur_nce + delta_nce > L_cap) continue;

                array<int8_t, 128> sp = part[l], sd = dmin[l];
                if (pa >= 0) { part[l][pa] = -1; dmin[l][pa] = 0; }
                if (pc >= 0) { part[l][pc] = -1; dmin[l][pc] = 0; }
                part[l][a] = (int8_t)c; dmin[l][a] = 1;
                part[l][c] = (int8_t)a; dmin[l][c] = 0;
                if (two_opt) {
                    part[l][pa] = pc; dmin[l][pa] = 1;
                    part[l][pc] = pa; dmin[l][pc] = 0;
                }
                int nn = 0, nraw = 0;
                int ns = eval_part_avx2(part, dmin, nn, nraw);
                if (ns <= cur_sc || rrng.uniform() < exp((cur_sc - ns) / temp)) {
                    cur_sc = ns; cur_nce = nn; cur_raw_err = nraw;
                    if (nraw < best_r_err) { best_r_err = nraw; best_r_nw = extract_ces(part, dmin); last_imp_step = step; last_imp_time = chrono::steady_clock::now(); }
                } else {
                    part[l] = sp; dmin[l] = sd;
                }
            }
        }
        if (best_L_found == INT_MAX) {
            printf("[LAYER-FORGE-DIR %s D=%d r=%d] best_err=%d cegis=%d active=%zu (steps=%lld)\n",
                   task.name.c_str(), D, r, best_r_err, cegis_hits, active_states.size(), step);
            fflush(stdout);
            if (best_r_err > 0 && best_r_err <= 20) {
                vector<CE> rep_nw;
                vector<int> rep_ow;
                if (try_sat_suffix_repair(task, best_r_nw, out_wires, true, D, INT_MAX, crit_pb, rep_nw, rep_ow)) {
                    auto st = analyze_and_prune(n, rep_nw, rep_ow, task.sort_all);
                    if (full_pb.num_states == 0) {
                        auto all = task.enum_all_states();
                        full_pb = pack_states_avx2(task, all);
                    }
                    assert(eval_batch_avx2(full_pb, st.pruned, rep_ow) == 0);
                    assert(verify_pruned_half_ce_exhaustive(task, st.pruned, rep_ow, full_pb));
                    assert(verify_cadical_exact(task, st.pruned, rep_ow));
                    best_L_found = st.L;
                    best_D_found = st.D;
                    best_dir_nw = st.pruned;
                    out_wires = rep_ow;
                    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                    printf("[SA+SAT-REPAIR %s D=%d %.1fs] VERIFIED! L=%d D=%d (F=%d H=%d ops=%d) r=%d\n",
                           task.name.c_str(), D, el, st.L, st.D, st.F, st.H, st.ops, r);
                    fflush(stdout);
                    string fname = out_dir + "/" + task.name + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
                    save_window_json(fname, task, st.pruned, rep_ow, "exhaustive_swar+cadical_unsat", "SA+SAT suffix repair");
                }
            }
        }
    }
}

// ============================================================================
// SorterHunter-Style Cold-Start Fixed-L SA (`cold-forge`):
// ZERO depth penalty! Starts from scratch at target_L (unbiased by S_M basins),
// runs at 1.5M-5M evals/sec on AVX2, CEGIS-refines to 100% formal verification,
// then auto-shrinks target_L = best_L - 1!
// ============================================================================
static void run_cold_forge(
    const WindowTask& task,
    int start_L,
    int total_secs,
    int restarts,
    const string& out_dir,
    uint64_t base_seed
) {
    const int n = task.n;
    auto t0 = chrono::steady_clock::now();
    vector<int> out_wires;
    for (const auto& os : task.outputs) out_wires.push_back(os.rank);

    auto crit = task.enum_critical_states();
    auto crit_pb = pack_states_avx2(task, crit);
    PackedBatch256 full_pb;

    Rng rng(base_seed);
    vector<State> active_states;
    unordered_set<State, StateHash> seen;
    auto add_w = [&](const State& s) {
        if (seen.insert(s).second) active_states.push_back(s);
    };
    if (crit_pb.num_states <= 2048) {
        for (const auto& s : crit_pb.raw_states) add_w(s);
    } else {
        int want = 1536;
        int stp = max(1, crit_pb.num_states / want);
        for (int i = 0; i < crit_pb.num_states && (int)active_states.size() < want; i += stp)
            add_w(crit_pb.raw_states[i]);
        for (int k = 0; k < 512; k++) add_w(crit_pb.raw_states[rng.randint(crit_pb.num_states)]);
    }
    auto active_pb = pack_states_avx2(task, active_states);

    printf("[COLD-FORGE-DIR %s start_L=%d] N=%d active=%zu crit=%d\n",
           task.name.c_str(), start_L, n, active_states.size(), crit_pb.num_states);
    fflush(stdout);

    auto eval_nw_fast = [&](const PackedBatch256& pb, const CE* nw, int m) -> int {
        int total_err = 0;
        alignas(32) __m256i w[128];
        for (int b = 0; b < pb.num_blocks; b++) {
            memcpy(w, &pb.wires[(size_t)b * n], sizeof(Vec256) * n);
            for (int c = 0; c < m; c++) {
                int i = nw[c].i, j = nw[c].j;
                __m256i a = w[i], bv = w[j];
                w[i] = _mm256_and_si256(a, bv);
                w[j] = _mm256_or_si256(a, bv);
            }
            __m256i vm = pb.valid_mask[b];
            for (size_t p = 0; p < out_wires.size(); p++) {
                __m256i diff = _mm256_and_si256(
                    _mm256_xor_si256(w[out_wires[p]], pb.exp_out[(size_t)b * pb.num_outputs + p]),
                    vm
                );
                total_err += popcnt256(diff);
            }
        }
        return total_err;
    };

    int best_L_found = INT_MAX;
    vector<CE> best_nw_global;
    int cur_target_L = start_L;
    int per_restart_secs = max(6, total_secs / max(1, restarts));

    for (int r = 0; r < restarts; r++) {
        if (chrono::duration<double>(chrono::steady_clock::now() - t0).count() >= total_secs) break;
        auto rt0 = chrono::steady_clock::now();
        double restart_budget = (double)per_restart_secs;
        Rng rrng(base_seed ^ ((uint64_t)(r + 1) * 0x9e3779b97f4a7c15ULL) ^ ((uint64_t)cur_target_L * 1315423911ULL));

        CE nw[512];
        int m = cur_target_L;
        if (!best_nw_global.empty() && r % 2 == 1) {
            // Warm shrink from best_nw_global
            m = min(cur_target_L, (int)best_nw_global.size() - 1);
            vector<CE> tmp = best_nw_global;
            while ((int)tmp.size() > m) {
                int best_del = 0, best_e = INT_MAX;
                for (int k = 0; k < (int)tmp.size(); k++) {
                    CE sv = tmp[k];
                    tmp.erase(tmp.begin() + k);
                    int e = eval_nw_fast(active_pb, tmp.data(), (int)tmp.size());
                    if (e < best_e) { best_e = e; best_del = k; }
                    tmp.insert(tmp.begin() + k, sv);
                }
                tmp.erase(tmp.begin() + best_del);
            }
            for (int k = 0; k < m; k++) nw[k] = tmp[k];
        } else {
            // Completely cold DIRECTED random init (2/3 antipodal-paired!)
            bool sym_init = (r % 3 != 2);
            int k = 0;
            while (k < m) {
                int a = rrng.randint(n), b = rrng.randint(n - 1);
                if (b >= a) b++;
                if (k < n / 2 && task.same_run(a, b)) continue;
                nw[k++] = {a, b};
                if (sym_init && k < m) {
                    int ta = n - 1 - b, tb = n - 1 - a;
                    if (ta != a || tb != b) nw[k++] = {ta, tb};
                }
            }
        }

        int cur_err = eval_nw_fast(active_pb, nw, m);
        int best_r_err = cur_err;
        vector<CE> best_r_nw(nw, nw + m);
        double t_hi = (!best_nw_global.empty() && r % 2 == 1) ? 2.5 : ((n <= 27) ? 16.0 : 24.0);
        double t_lo = 0.025;
        auto cool_t0 = rt0;
        double cool_span = restart_budget;
        auto last_imp_time = rt0;
        int cegis_hits = 0;
        long long step = 0;

        while (true) {
            step++;
            if ((step & 2047) == 0) {
                auto now = chrono::steady_clock::now();
                double el_r = chrono::duration<double>(now - rt0).count();
                double el_tot = chrono::duration<double>(now - t0).count();
                if (el_r >= restart_budget || el_tot >= total_secs) break;
                if (cur_err > 0 && cur_err <= 16 &&
                    chrono::duration<double>(now - last_imp_time).count() >= 3.0 &&
                    chrono::duration<double>(now - cool_t0).count() >= 3.0) {
                    t_hi = min(1.4, max(0.55, 0.12 * cur_err + 0.4));
                    cool_t0 = now;
                    cool_span = 3.5;
                    last_imp_time = now;
                }
            }
            double frac = min(1.0, chrono::duration<double>(chrono::steady_clock::now() - cool_t0).count() / max(1.0, cool_span));
            double temp = t_hi * pow(t_lo / t_hi, frac);

            if (cur_err == 0) {
                vector<CE> cand(nw, nw + m);
                vector<State> cex;
                if (eval_batch_avx2(crit_pb, cand, out_wires, &cex, 256) == 0) {
                    auto pruned_dir = greedy_prune_ces(task, cand, out_wires, &crit_pb, false);
                    vector<pair<int, int>> dpairs;
                    dpairs.reserve(pruned_dir.size());
                    for (auto c : pruned_dir) dpairs.push_back({c.i, c.j});
                    auto [std_nw, std_ow] = to_standard_form(n, dpairs, out_wires);
                    auto st = analyze_and_prune(n, std_nw, std_ow, task.sort_all);
                    if (st.L < best_L_found) {
                        if (full_pb.num_states == 0) {
                            auto all = task.enum_all_states();
                            full_pb = pack_states_avx2(task, all);
                        }
                        assert(eval_batch_avx2(full_pb, st.pruned, std_ow) == 0);
                        assert(verify_pruned_half_ce_exhaustive(task, st.pruned, std_ow, full_pb));
                        assert(verify_cadical_exact(task, st.pruned, std_ow));
                        best_L_found = st.L;
                        best_nw_global = pruned_dir;
                        cur_target_L = st.L - 1;
                        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                        printf("[COLD-FORGE-DIR %s %.1fs] VERIFIED! L=%d D=%d (F=%d H=%d ops=%d) r=%d active=%zu\n",
                               task.name.c_str(), el, st.L, st.D, st.F, st.H, st.ops, r, active_states.size());
                        fflush(stdout);
                        string fname = out_dir + "/" + task.name + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
                        save_window_json(fname, task, st.pruned, std_ow, "exhaustive_swar+cadical_unsat", "directed cold-start fixed-L SA");
                    }
                    vector<CE> tmp = best_nw_global;
                    int best_del = 0, best_e = INT_MAX;
                    for (int k = 0; k < (int)tmp.size(); k++) {
                        CE sv = tmp[k];
                        tmp.erase(tmp.begin() + k);
                        int e = eval_nw_fast(active_pb, tmp.data(), (int)tmp.size());
                        if (e < best_e) { best_e = e; best_del = k; }
                        tmp.insert(tmp.begin() + k, sv);
                    }
                    tmp.erase(tmp.begin() + best_del);
                    m = (int)tmp.size();
                    for (int k = 0; k < m; k++) nw[k] = tmp[k];
                    cur_err = eval_nw_fast(active_pb, nw, m);
                    best_r_err = cur_err;
                    t_hi = min(2.5, max(0.8, 0.25 * cur_err + 0.5));
                    cool_t0 = chrono::steady_clock::now();
                    cool_span = 8.0;
                    last_imp_time = cool_t0;
                    double el_r = chrono::duration<double>(cool_t0 - rt0).count();
                    restart_budget = max(restart_budget, el_r + 14.0);
                    continue;
                } else {
                    cegis_hits++;
                    for (const auto& s : cex) {
                        if (active_states.size() < 16384) add_w(s);
                    }
                    if (active_states.size() >= 16384) {
                        for (size_t k = 0; k < cex.size(); k++)
                            active_states[(cegis_hits * 256 + k) % active_states.size()] = cex[k];
                    }
                    active_pb = pack_states_avx2(task, active_states);
                    cur_err = eval_nw_fast(active_pb, nw, m);
                    best_r_err = cur_err;
                    t_hi = min(3.8, max(0.8, 0.20 * cur_err + 0.5));
                    cool_t0 = chrono::steady_clock::now();
                    cool_span = 7.0;
                    last_imp_time = cool_t0;
                    double el_r = chrono::duration<double>(cool_t0 - rt0).count();
                    restart_budget = max(restart_budget, el_r + 14.0);
                }
            }

            int mv = rrng.randint(100);
            int idx = rrng.randint(m);
            if (mv < 14) {
                swap(nw[idx].i, nw[idx].j);
                int ne = eval_nw_fast(active_pb, nw, m);
                if (ne <= cur_err || rrng.uniform() < exp((cur_err - ne) / temp)) {
                    cur_err = ne;
                    if (ne < best_r_err) { best_r_err = ne; best_r_nw.assign(nw, nw + m); last_imp_time = chrono::steady_clock::now(); }
                } else swap(nw[idx].i, nw[idx].j);
            } else if (mv < 48) {
                CE old = nw[idx];
                int a = old.i, b = old.j;
                if (rrng.randint(2) == 0) { a = rrng.randint(n - 1); if (a >= b) a++; }
                else { b = rrng.randint(n - 1); if (b >= a) b++; }
                nw[idx] = {a, b};
                int ne = eval_nw_fast(active_pb, nw, m);
                if (ne <= cur_err || rrng.uniform() < exp((cur_err - ne) / temp)) {
                    cur_err = ne;
                    if (ne < best_r_err) { best_r_err = ne; best_r_nw.assign(nw, nw + m); last_imp_time = chrono::steady_clock::now(); }
                } else nw[idx] = old;
            } else if (mv < 68) {
                CE old = nw[idx];
                int a = rrng.randint(n), b = rrng.randint(n - 1);
                if (b >= a) b++;
                nw[idx] = {a, b};
                int ne = eval_nw_fast(active_pb, nw, m);
                if (ne <= cur_err || rrng.uniform() < exp((cur_err - ne) / temp)) {
                    cur_err = ne;
                    if (ne < best_r_err) { best_r_err = ne; best_r_nw.assign(nw, nw + m); last_imp_time = chrono::steady_clock::now(); }
                } else nw[idx] = old;
            } else if (mv < 86) {
                // Swap two gates
                int j = rrng.randint(m - 1);
                if (j >= idx) j++;
                swap(nw[idx], nw[j]);
                int ne = eval_nw_fast(active_pb, nw, m);
                if (ne <= cur_err || rrng.uniform() < exp((cur_err - ne) / temp)) {
                    cur_err = ne;
                    if (ne < best_r_err) { best_r_err = ne; best_r_nw.assign(nw, nw + m); last_imp_time = chrono::steady_clock::now(); }
                } else swap(nw[idx], nw[j]);
            } else {
                // Shift gate idx to random pos
                int pos = rrng.randint(m);
                if (pos == idx) continue;
                CE sv = nw[idx];
                if (pos < idx) memmove(&nw[pos + 1], &nw[pos], sizeof(CE) * (idx - pos));
                else memmove(&nw[idx], &nw[idx + 1], sizeof(CE) * (pos - idx));
                nw[pos] = sv;
                int ne = eval_nw_fast(active_pb, nw, m);
                if (ne <= cur_err || rrng.uniform() < exp((cur_err - ne) / temp)) {
                    cur_err = ne;
                    if (ne < best_r_err) { best_r_err = ne; best_r_nw.assign(nw, nw + m); last_imp_time = chrono::steady_clock::now(); }
                } else {
                    if (pos < idx) memmove(&nw[pos], &nw[pos + 1], sizeof(CE) * (idx - pos));
                    else memmove(&nw[idx + 1], &nw[idx], sizeof(CE) * (pos - idx));
                    nw[idx] = sv;
                }
            }
        }
        printf("[COLD-FORGE %s L=%d r=%d] best_err=%d cegis=%d active=%zu (steps=%lld)\n",
               task.name.c_str(), m, r, best_r_err, cegis_hits, active_states.size(), step);
        fflush(stdout);
        if (best_r_err > 0 && best_r_err <= 20) {
            vector<CE> rep_nw;
            vector<int> rep_ow;
            if (try_sat_suffix_repair(task, best_r_nw, out_wires, false, 0, m, crit_pb, rep_nw, rep_ow)) {
                auto st = analyze_and_prune(n, rep_nw, rep_ow, task.sort_all);
                if (st.L < best_L_found) {
                    if (full_pb.num_states == 0) {
                        auto all = task.enum_all_states();
                        full_pb = pack_states_avx2(task, all);
                    }
                    assert(eval_batch_avx2(full_pb, st.pruned, rep_ow) == 0);
                    assert(verify_pruned_half_ce_exhaustive(task, st.pruned, rep_ow, full_pb));
                    assert(verify_cadical_exact(task, st.pruned, rep_ow));
                    best_L_found = st.L;
                    best_nw_global = st.pruned;
                    out_wires = rep_ow;
                    cur_target_L = st.L - 1;
                    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                    printf("[COLD+SAT-REPAIR %s %.1fs] VERIFIED! L=%d D=%d (F=%d H=%d ops=%d) r=%d\n",
                           task.name.c_str(), el, st.L, st.D, st.F, st.H, st.ops, r);
                    fflush(stdout);
                    string fname = out_dir + "/" + task.name + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
                    save_window_json(fname, task, st.pruned, rep_ow, "exhaustive_swar+cadical_unsat", "cold-forge + SAT suffix repair");
                }
            }
        }
    }
}

// ============================================================================
// Hard-Capped Sequential Shrink-and-Repair (`shrink-forge`):
// SorterHunter-style exact L_cap = best_L - 1 SA + AVX2 hard-witness GLS!
// Runs at 1M-10M evals/sec on critical states, driving L strictly lower!
// ============================================================================
static void run_shrink_forge(
    const WindowTask& task,
    const string& seed_json,
    int max_D, // <= 0 unconstrained
    int total_secs,
    const string& out_dir,
    uint64_t base_seed
) {
    const int n = task.n;
    auto t0 = chrono::steady_clock::now();
    auto [seed_nw, out_wires] = load_window_json(seed_json);

    auto crit = task.enum_critical_states();
    auto crit_pb = pack_states_avx2(task, crit);
    PackedBatch256 full_pb;

    Rng rng(base_seed);
    vector<State> active_states;
    unordered_set<State, StateHash> seen;
    auto add_w = [&](const State& s) {
        if (seen.insert(s).second) active_states.push_back(s);
    };
    if (crit_pb.num_states <= 2048) {
        for (const auto& s : crit_pb.raw_states) add_w(s);
    } else {
        int want = 768;
        int stp = max(1, crit_pb.num_states / want);
        for (int i = 0; i < crit_pb.num_states && (int)active_states.size() < want; i += stp)
            add_w(crit_pb.raw_states[i]);
        for (int k = 0; k < 256; k++) add_w(crit_pb.raw_states[rng.randint(crit_pb.num_states)]);
    }
    auto active_pb = pack_states_avx2(task, active_states);
    PackedBatch256 hard_pb;
    int hard_mult = 0;

    seed_nw = greedy_prune_ces(task, seed_nw, out_wires, &crit_pb, false);
    auto st0 = analyze_and_prune(n, seed_nw, out_wires, task.sort_all);
    vector<CE> best_nw = st0.pruned;
    int best_L = st0.L;
    int best_D = st0.D;
    printf("[SHRINK-FORGE %s] seed L=%d D=%d (ops=%d) max_D=%d active=%zu crit=%d\n",
           task.name.c_str(), best_L, best_D, st0.ops, max_D, active_states.size(), crit_pb.num_states);
    fflush(stdout);

    auto eval_nw_fast = [&](const PackedBatch256& pb, const vector<CE>& nw) -> int {
        int total_err = 0;
        alignas(32) __m256i w[128];
        const int m = (int)nw.size();
        for (int b = 0; b < pb.num_blocks; b++) {
            memcpy(w, &pb.wires[(size_t)b * n], sizeof(Vec256) * n);
            for (int c = 0; c < m; c++) {
                int i = nw[c].i, j = nw[c].j;
                __m256i a = w[i], bv = w[j];
                w[i] = _mm256_and_si256(a, bv);
                w[j] = _mm256_or_si256(a, bv);
            }
            __m256i vm = pb.valid_mask[b];
            for (size_t p = 0; p < out_wires.size(); p++) {
                __m256i diff = _mm256_and_si256(
                    _mm256_xor_si256(w[out_wires[p]], pb.exp_out[(size_t)b * pb.num_outputs + p]),
                    vm
                );
                total_err += popcnt256(diff);
            }
        }
        return total_err;
    };

    auto eval_sc = [&](const vector<CE>& nw, int& raw_out) -> int {
        int raw = eval_nw_fast(active_pb, nw);
        raw_out = raw;
        if (hard_mult > 0 && hard_pb.num_states > 0 && raw > 0)
            return raw + hard_mult * eval_nw_fast(hard_pb, nw);
        return raw;
    };

    int round = 0;
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < total_secs) {
        round++;
        int target_L = best_L - 1;
        vector<CE> nw = best_nw;
        // Delete 1 gate (preferring the gate whose removal causes smallest error!)
        int best_del = 0, best_del_err = INT_MAX;
        for (int k = 0; k < (int)nw.size(); k++) {
            CE sv = nw[k];
            nw.erase(nw.begin() + k);
            int e = eval_nw_fast(active_pb, nw);
            if (e < best_del_err || (e == best_del_err && rng.randint(3) == 0)) {
                best_del_err = e; best_del = k;
            }
            nw.insert(nw.begin() + k, sv);
        }
        // On alternating rounds, pick a random gate to diversify basins!
        if (round % 3 == 0) best_del = rng.randint((int)nw.size());
        nw.erase(nw.begin() + best_del);
        // Optional kick on later stalled rounds
        if (round > 3 && round % 2 == 0) {
            int kicks = 1 + (round % 3);
            for (int kk = 0; kk < kicks; kk++) {
                int idx = rng.randint((int)nw.size());
                int a = rng.randint(n), b = rng.randint(n - 1);
                if (b >= a) b++;
                if (a > b) swap(a, b);
                nw[idx] = {a, b};
            }
        }

        hard_mult = 0;
        hard_pb = PackedBatch256{};
        int cur_raw = 0;
        int cur_sc = eval_sc(nw, cur_raw);
        int best_r_raw = cur_raw;
        long long last_imp = 0;
        double t_hi = max(1.2, min(4.5, 0.25 * cur_raw + 1.0));
        double t_lo = 0.02;
        auto cool_t0 = chrono::steady_clock::now();
        double round_budget = min(14.0, max(5.0, total_secs * 0.20));
        double cool_span = round_budget;
        int cegis_hits = 0;
        auto rt0 = cool_t0;
        long long step = 0;
        bool improved = false;

        while (true) {
            step++;
            if ((step & 2047) == 0) {
                double el_r = chrono::duration<double>(chrono::steady_clock::now() - rt0).count();
                double el_tot = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                if (el_r >= round_budget || el_tot >= total_secs) break;
            }
            double frac = min(1.0, chrono::duration<double>(chrono::steady_clock::now() - cool_t0).count() / max(1.0, cool_span));
            double temp = t_hi * pow(t_lo / t_hi, frac);

            if (cur_raw == 0) {
                vector<State> cex;
                if (eval_batch_avx2(crit_pb, nw, out_wires, &cex, 128) == 0) {
                    auto pruned = greedy_prune_ces(task, nw, out_wires, &crit_pb, false);
                    auto st = analyze_and_prune(n, pruned, out_wires, task.sort_all);
                    if ((max_D <= 0 || st.D <= max_D) && st.L < best_L) {
                        if (full_pb.num_states == 0) {
                            auto all = task.enum_all_states();
                            full_pb = pack_states_avx2(task, all);
                        }
                        assert(eval_batch_avx2(full_pb, st.pruned, out_wires) == 0);
                        assert(verify_pruned_half_ce_exhaustive(task, st.pruned, out_wires, full_pb));
                        assert(verify_cadical_exact(task, st.pruned, out_wires));
                        best_nw = st.pruned;
                        best_L = st.L;
                        best_D = st.D;
                        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                        printf("[SHRINK-FORGE %s %.1fs] VERIFIED! L=%d D=%d (F=%d H=%d ops=%d) r=%d\n",
                               task.name.c_str(), el, st.L, st.D, st.F, st.H, st.ops, round);
                        fflush(stdout);
                        string fname = out_dir + "/" + task.name + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
                        save_window_json(fname, task, st.pruned, out_wires, "exhaustive_swar+cadical_unsat", "hard-capped shrink-forge SA");
                        improved = true;
                        break;
                    }
                } else {
                    cegis_hits++;
                    for (const auto& s : cex) {
                        if (active_states.size() < 4096) add_w(s);
                    }
                    if (active_states.size() >= 4096) {
                        for (size_t k = 0; k < cex.size(); k++)
                            active_states[(cegis_hits * 128 + k) % active_states.size()] = cex[k];
                    }
                    active_pb = pack_states_avx2(task, active_states);
                    cur_sc = eval_sc(nw, cur_raw);
                    best_r_raw = cur_raw;
                    last_imp = step;
                    t_hi = min(3.5, max(0.8, 0.20 * cur_raw + 0.5));
                    cool_t0 = chrono::steady_clock::now();
                    cool_span = 6.0;
                    double el_r = chrono::duration<double>(chrono::steady_clock::now() - rt0).count();
                    round_budget = max(round_budget, el_r + 10.0);
                }
            }

            int m = (int)nw.size();
            int mv = rng.randint(100);
            int idx = rng.randint(m);

            if (mv < 46) {
                // Tweak one endpoint of gate idx
                CE old = nw[idx];
                int a = old.i, b = old.j;
                if (rng.randint(2) == 0) { a = rng.randint(n - 1); if (a >= b) a++; }
                else { b = rng.randint(n - 1); if (b >= a) b++; }
                if (a > b) swap(a, b);
                nw[idx] = {a, b};
                if (max_D > 0 && compute_depth(n, nw) > max_D) { nw[idx] = old; continue; }
                int nraw = 0;
                int ns = eval_sc(nw, nraw);
                if (ns <= cur_sc || rng.uniform() < exp((cur_sc - ns) / temp)) {
                    cur_sc = ns; cur_raw = nraw;
                    if (nraw < best_r_raw) { best_r_raw = nraw; last_imp = step; }
                } else nw[idx] = old;
            } else if (mv < 66) {
                // Replace gate idx completely
                CE old = nw[idx];
                int a = rng.randint(n), b = rng.randint(n - 1);
                if (b >= a) b++;
                if (a > b) swap(a, b);
                nw[idx] = {a, b};
                if (max_D > 0 && compute_depth(n, nw) > max_D) { nw[idx] = old; continue; }
                int nraw = 0;
                int ns = eval_sc(nw, nraw);
                if (ns <= cur_sc || rng.uniform() < exp((cur_sc - ns) / temp)) {
                    cur_sc = ns; cur_raw = nraw;
                    if (nraw < best_r_raw) { best_r_raw = nraw; last_imp = step; }
                } else nw[idx] = old;
            } else if (mv < 86) {
                // Relocate gate idx to another position pos
                int pos = rng.randint(m);
                if (pos == idx) continue;
                CE tmp = nw[idx];
                nw.erase(nw.begin() + idx);
                nw.insert(nw.begin() + pos, tmp);
                if (max_D > 0 && compute_depth(n, nw) > max_D) {
                    nw.erase(nw.begin() + pos);
                    nw.insert(nw.begin() + idx, tmp);
                    continue;
                }
                int nraw = 0;
                int ns = eval_sc(nw, nraw);
                if (ns <= cur_sc || rng.uniform() < exp((cur_sc - ns) / temp)) {
                    cur_sc = ns; cur_raw = nraw;
                    if (nraw < best_r_raw) { best_r_raw = nraw; last_imp = step; }
                } else {
                    nw.erase(nw.begin() + pos);
                    nw.insert(nw.begin() + idx, tmp);
                }
            } else {
                // Delete gate idx and insert fresh random gate at random pos (keeps L == target_L!)
                int pos = rng.randint(m);
                CE old = nw[idx];
                int a = rng.randint(n), b = rng.randint(n - 1);
                if (b >= a) b++;
                if (a > b) swap(a, b);
                nw.erase(nw.begin() + idx);
                nw.insert(nw.begin() + pos, {a, b});
                if (max_D > 0 && compute_depth(n, nw) > max_D) {
                    nw.erase(nw.begin() + pos);
                    nw.insert(nw.begin() + idx, old);
                    continue;
                }
                int nraw = 0;
                int ns = eval_sc(nw, nraw);
                if (ns <= cur_sc || rng.uniform() < exp((cur_sc - ns) / temp)) {
                    cur_sc = ns; cur_raw = nraw;
                    if (nraw < best_r_raw) { best_r_raw = nraw; last_imp = step; }
                } else {
                    nw.erase(nw.begin() + pos);
                    nw.insert(nw.begin() + idx, old);
                }
            }
        }
        if (!improved) {
            printf("[SHRINK-FORGE %s target=%d r=%d] best_err=%d (steps=%lld)\n",
                   task.name.c_str(), target_L, round, best_r_raw, step);
            fflush(stdout);
        } else {
            round = 0;
        }
    }
}

// ============================================================================
// CLI Commands
// ============================================================================
static void print_usage() {
    printf("Usage:\n");
    printf("  window_synth sat-exact <task> <D> [max_ce] [max_ops] [timeout_s] [out.json]\n");
    printf("  window_synth sat-seq <task> <L> [max_ops] [timeout_s] [out.json]\n");
    printf("  window_synth prove-small\n");
    printf("  window_synth forge <task> <start_L> <target_L> <max_D> <steps> <restarts> <out_dir> [seed_json]\n");
    printf("  window_synth verify <task> <json_file>\n");
}

static pair<vector<CE>, vector<int>> load_window_json(const string& path) {
    ifstream in(path);
    if (!in) { fprintf(stderr, "Cannot open %s\n", path.c_str()); exit(1); }
    stringstream ss; ss << in.rdbuf();
    string s = ss.str();
    vector<int> ow;
    auto pow = s.find("\"output_wires\"");
    if (pow != string::npos) {
        size_t b = s.find('[', pow), e = s.find(']', b);
        string sub = s.substr(b + 1, e - b - 1);
        stringstream s2(sub);
        string tok;
        while (getline(s2, tok, ',')) {
            if (!tok.empty()) ow.push_back(stoi(tok));
        }
    }
    vector<CE> nw;
    auto pnw = s.find("\"nw\"");
    if (pnw != string::npos) {
        size_t pos = s.find('[', pnw) + 1;
        size_t end_nw = s.find("]", pos);
        // find matching closing bracket of nw
        int depth = 1;
        size_t cur = pos;
        while (cur < s.size() && depth > 0) {
            if (s[cur] == '[') {
                depth++;
                if (depth == 2) {
                    size_t comma = s.find(',', cur);
                    size_t close = s.find(']', comma);
                    int a = stoi(s.substr(cur + 1, comma - cur - 1));
                    int b = stoi(s.substr(comma + 1, close - comma - 1));
                    if (a > b) swap(a, b);
                    nw.push_back({a, b});
                    cur = close;
                    depth--;
                }
            } else if (s[cur] == ']') {
                depth--;
            }
            cur++;
        }
    }
    return {nw, ow};
}

// Optimize an M-wire rank selector (M <= 9) outputting exact sorted ranks `want_ranks`
// on ALL 2^M binary inputs -> provably 100% S_M-invariant!
static vector<CE> optimize_row_selector(int M, const vector<int>& want_ranks, double secs, uint64_t seed) {
    vector<CE> rnw;
    vector<int> idM(M);
    iota(idM.begin(), idM.end(), 0);
    sort_wires_ascending(idM, rnw);
    rnw = analyze_and_prune(M, rnw, want_ranks).pruned;

    // Prepack all 2^M binary inputs into 1..8 uint64_t SWAR chunks for ~100ns evaluation!
    const int nst = 1 << M;
    const int nblk = (nst + 63) / 64;
    uint64_t in_w[8][10] = {};
    uint64_t exp_w[8][10] = {};
    uint64_t vmask[8] = {};
    for (int x = 0; x < nst; x++) {
        int b = x >> 6, bit = x & 63;
        vmask[b] |= (1ULL << bit);
        for (int w = 0; w < M; w++) if ((x >> w) & 1) in_w[b][w] |= (1ULL << bit);
        int zeros = M - __builtin_popcount(x);
        for (int p : want_ranks) if (p >= zeros) exp_w[b][p] |= (1ULL << bit);
    }

    auto check = [&](const vector<CE>& cand) -> bool {
        uint64_t w[10];
        for (int b = 0; b < nblk; b++) {
            for (int i = 0; i < M; i++) w[i] = in_w[b][i];
            for (auto c : cand) {
                uint64_t a = w[c.i], bv = w[c.j];
                w[c.i] = a & bv;
                w[c.j] = a | bv;
            }
            for (int p : want_ranks) {
                if (((w[p] ^ exp_w[b][p]) & vmask[b]) != 0) return false;
            }
        }
        return true;
    };

    auto full_drop = [&](vector<CE>& cur) {
        bool ch = true;
        while (ch) {
            ch = false;
            for (int idx = (int)cur.size() - 1; idx >= 0; idx--) {
                CE sv = cur[idx];
                cur.erase(cur.begin() + idx);
                if (check(cur)) {
                    cur = analyze_and_prune(M, cur, want_ranks).pruned;
                    ch = true; break;
                }
                cur.insert(cur.begin() + idx, sv);
            }
        }
    };

    assert(check(rnw));
    full_drop(rnw);
    vector<CE> best = rnw;
    Rng rng(seed);
    auto t0 = chrono::steady_clock::now();
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < secs) {
        int m = (int)rnw.size();
        int mv = rng.randint(100);
        int idx = rng.randint(m);
        if (mv < 38) {
            int pos = rng.randint(m);
            if (pos == idx) continue;
            CE tmp = rnw[idx];
            rnw.erase(rnw.begin() + idx);
            rnw.insert(rnw.begin() + pos, tmp);
            if (!check(rnw)) { rnw.erase(rnw.begin() + pos); rnw.insert(rnw.begin() + idx, tmp); }
            else if (rnw.size() == best.size() && compute_depth(M, rnw) < compute_depth(M, best)) best = rnw;
        } else if (mv < 70) {
            CE old = rnw[idx];
            int a = old.i, b = old.j;
            if (rng.randint(2) == 0) { a = rng.randint(M - 1); if (a >= b) a++; }
            else { b = rng.randint(M - 1); if (b >= a) b++; }
            if (a > b) swap(a, b);
            rnw[idx] = {a, b};
            if (!check(rnw)) rnw[idx] = old;
            else if (rnw.size() == best.size() && compute_depth(M, rnw) < compute_depth(M, best)) best = rnw;
        } else if (mv < 92) {
            if ((int)rnw.size() < (int)best.size() + 2) {
                int pos = rng.randint(m + 1);
                int a = rng.randint(M), b = rng.randint(M - 1);
                if (b >= a) b++;
                if (a > b) swap(a, b);
                rnw.insert(rnw.begin() + pos, {a, b});
                vector<CE> tmp = rnw;
                full_drop(tmp);
                if (tmp.size() < rnw.size() - 1) {
                    rnw = tmp;
                    if (rnw.size() < best.size() || (rnw.size() == best.size() && compute_depth(M, rnw) < compute_depth(M, best)))
                        best = rnw;
                } else if (tmp.size() == rnw.size() - 1 && rng.randint(3) == 0) {
                    rnw = tmp;
                } else {
                    rnw.erase(rnw.begin() + pos);
                }
            }
        } else {
            full_drop(rnw);
            if (rnw.size() < best.size() || (rnw.size() == best.size() && compute_depth(M, rnw) < compute_depth(M, best)))
                best = rnw;
        }
    }
    assert(check(best));
    return best;
}

int main(int argc, char** argv) {
    if (argc < 2) { print_usage(); return 1; }
    string cmd = argv[1];

    if (cmd == "sat-exact") {
        string tname = argv[2];
        int D = stoi(argv[3]);
        int max_ce = argc > 4 ? stoi(argv[4]) : 0;
        int max_ops = argc > 5 ? stoi(argv[5]) : 0;
        int timeout = argc > 6 ? stoi(argv[6]) : 60;
        string out_json = argc > 7 ? argv[7] : "";
        auto task = WindowTask::make(tname);
        auto crit = task.enum_critical_states();
        auto res = sat_synth_layered(task, D, max_ce, max_ops, timeout, crit);
        if (res.found) {
            // Double-check against ALL states + Half-CE pruned + CaDiCaL!
            auto all = task.enum_all_states();
            auto full_pb = pack_states_avx2(task, all);
            assert(eval_batch_avx2(full_pb, res.nw, res.out_wires) == 0);
            assert(verify_pruned_half_ce_exhaustive(task, res.nw, res.out_wires, full_pb));
            assert(verify_cadical_exact(task, res.nw, res.out_wires));
            auto st = analyze_and_prune(task.n, res.nw, res.out_wires, task.sort_all);
            printf("[SAT-EXACT %s D=%d maxL=%d maxOps=%d] SAT! L=%d D=%d (F=%d H=%d ops=%d) out=[",
                   tname.c_str(), D, max_ce, max_ops, st.L, st.D, st.F, st.H, st.ops);
            for (size_t i = 0; i < res.out_wires.size(); i++) printf("%s%d", i ? "," : "", res.out_wires[i]);
            printf("] %.2fs\n", res.elapsed_sec);
            if (!out_json.empty()) {
                save_window_json(out_json, task, res.nw, res.out_wires, "exhaustive_swar+cadical_unsat");
            }
        } else if (res.proven_unsat) {
            printf("[SAT-EXACT %s D=%d maxL=%d maxOps=%d] PROVEN UNSAT (%.2fs)\n",
                   tname.c_str(), D, max_ce, max_ops, res.elapsed_sec);
        } else {
            printf("[SAT-EXACT %s D=%d maxL=%d maxOps=%d] TIMEOUT (%.2fs)\n",
                   tname.c_str(), D, max_ce, max_ops, res.elapsed_sec);
        }
        return 0;
    }

    if (cmd == "sat-seq") {
        string tname = argv[2];
        int L = stoi(argv[3]);
        int max_ops = argc > 4 ? stoi(argv[4]) : 0;
        int timeout = argc > 5 ? stoi(argv[5]) : 60;
        string out_json = argc > 6 ? argv[6] : "";
        auto task = WindowTask::make(tname);
        auto crit = task.enum_critical_states();
        auto res = sat_synth_sequential(task, L, max_ops, timeout, crit);
        if (res.found) {
            auto all = task.enum_all_states();
            auto full_pb = pack_states_avx2(task, all);
            assert(eval_batch_avx2(full_pb, res.nw, res.out_wires) == 0);
            assert(verify_pruned_half_ce_exhaustive(task, res.nw, res.out_wires, full_pb));
            assert(verify_cadical_exact(task, res.nw, res.out_wires));
            auto st = analyze_and_prune(task.n, res.nw, res.out_wires, task.sort_all);
            printf("[SAT-SEQ %s L=%d maxOps=%d] SAT! L=%d D=%d (F=%d H=%d ops=%d) out=[",
                   tname.c_str(), L, max_ops, st.L, st.D, st.F, st.H, st.ops);
            for (size_t i = 0; i < res.out_wires.size(); i++) printf("%s%d", i ? "," : "", res.out_wires[i]);
            printf("] %.2fs\n", res.elapsed_sec);
            if (!out_json.empty()) {
                save_window_json(out_json, task, res.nw, res.out_wires, "exhaustive_swar+cadical_unsat");
            }
        } else if (res.proven_unsat) {
            printf("[SAT-SEQ %s L=%d maxOps=%d] PROVEN UNSAT (%.2fs)\n",
                   tname.c_str(), L, max_ops, res.elapsed_sec);
        } else {
            printf("[SAT-SEQ %s L=%d maxOps=%d] TIMEOUT (%.2fs)\n",
                   tname.c_str(), L, max_ops, res.elapsed_sec);
        }
        return 0;
    }

    if (cmd == "seed-check") {
        string tname = argv[2];
        string out_json = argc > 3 ? argv[3] : "";
        auto task = WindowTask::make(tname);
        auto [nw, ow] = build_constructive_seed(task);
        auto st = analyze_and_prune(task.n, nw, ow, task.sort_all);
        printf("[SEED %s] L=%d D=%d F=%d H=%d ops=%d out=%d\n",
               tname.c_str(), st.L, st.D, st.F, st.H, st.ops, ow[0]);
        bool ok = verify_cadical_exact(task, st.pruned, ow);
        printf("[SEED %s] CaDiCaL UNSAT exact verify: %s\n", tname.c_str(), ok ? "PASS" : "FAIL");
        assert(ok);
        if (task.total_states <= 2500000) {
            auto all = task.enum_all_states();
            auto full_pb = pack_states_avx2(task, all);
            assert(eval_batch_avx2(full_pb, st.pruned, ow) == 0);
            assert(verify_pruned_half_ce_exhaustive(task, st.pruned, ow, full_pb));
            printf("[SEED %s] Exhaustive AVX2 verify (%zu states): PASS\n", tname.c_str(), all.size());
        }
        if (!out_json.empty()) {
            string pm = task.total_states <= 2500000 ? "exhaustive_swar+cadical_unsat" : "cadical_tseitin_unsat";
            save_window_json(out_json, task, st.pruned, ow, pm, "diagonal-pruned constructive seed");
        }
        return 0;
    }

    if (cmd == "forge") {
        // window_synth forge <task> <start_L> <target_L> <max_D> <steps> <restarts> <out_dir> [seed_json]
        string tname = argv[2];
        int start_L = stoi(argv[3]);
        int target_L = stoi(argv[4]);
        int max_D = stoi(argv[5]);
        int steps = stoi(argv[6]);
        int restarts = stoi(argv[7]);
        string out_dir = argv[8];
        string seed_json = argc > 9 ? argv[9] : "";

        auto task = WindowTask::make(tname);
        bool use_full_pb = (task.total_states <= 2500000);
        PackedBatch256 crit_pb, full_pb;
        if (use_full_pb) {
            auto crit = task.enum_critical_states();
            crit_pb = pack_states_avx2(task, crit);
            printf("[FORGE %s] N=%d crit_states=%d (total=%llu)\n",
                   tname.c_str(), task.n, crit_pb.num_states, (unsigned long long)task.total_states);
        } else {
            printf("[FORGE %s] N=%d huge state space -> CaDiCaL CEGAR oracle!\n", tname.c_str(), task.n);
        }

        vector<CE> cur_nw;
        vector<int> cur_ow;
        if (!seed_json.empty()) {
            tie(cur_nw, cur_ow) = load_window_json(seed_json);
            printf("[FORGE %s] Loaded seed %s: L=%zu D=%d\n",
                   tname.c_str(), seed_json.c_str(), cur_nw.size(), compute_depth(task.n, cur_nw));
        } else if (task.family == "2d" || task.name == "3D_3x3x3" ||
                   task.family == "joint_core" || task.family == "joint_branch" ||
                   task.family == "merge_med") {
            tie(cur_nw, cur_ow) = build_constructive_seed(task);
            printf("[FORGE %s] Constructive seed: L=%zu D=%d\n",
                   tname.c_str(), cur_nw.size(), compute_depth(task.n, cur_nw));
        }

        int L = cur_nw.empty() ? start_L : min(start_L, (int)cur_nw.size());
        if (!cur_nw.empty()) {
            // Greedy prune seed first!
            auto pruned = greedy_prune_ces(task, cur_nw, cur_ow, use_full_pb ? &crit_pb : nullptr, !use_full_pb);
            auto st = analyze_and_prune(task.n, pruned, cur_ow, task.sort_all);
            printf("[FORGE %s] After greedy prune: L=%d D=%d F=%d H=%d ops=%d\n",
                   tname.c_str(), st.L, st.D, st.F, st.H, st.ops);
            cur_nw = st.pruned;
            L = min(L, st.L);
        }

        bool have_valid = !cur_nw.empty();
        // If we already have a valid seed and max_D constraint isn't satisfied or we want smaller L:
        int cur_try = have_valid ? (max_D > 0 && compute_depth(task.n, cur_nw) > max_D ? (int)cur_nw.size() : (int)cur_nw.size() - 1) : start_L;
        if (cur_try < target_L) cur_try = target_L;

        int consecutive_fails = 0;
        while (cur_try >= target_L && consecutive_fails < 2) {
            bool found = false;
            for (int r = 0; r < restarts; r++) {
                uint64_t seed = 0x123456789abcdef1ULL ^ ((uint64_t)cur_try * 1000003ULL) ^ ((uint64_t)r * 999983ULL) ^ (uint64_t)max_D;
                auto gr = gls_optimize(
                    task, cur_nw, cur_ow,
                    use_full_pb ? &crit_pb : nullptr,
                    !use_full_pb,
                    cur_try, max_D, steps, seed,
                    cur_ow.empty() || !have_valid || (r % 2 == 1)
                );
                if (gr.valid) {
                    // Greedy prune + Half-CE ops polish!
                    auto pr = greedy_prune_ces(task, gr.nw, gr.out_wires, use_full_pb ? &crit_pb : nullptr, !use_full_pb);
                    auto [pol_nw, pol_ow] = optimize_half_ce_ops(
                        task, pr, gr.out_wires,
                        use_full_pb ? &crit_pb : nullptr,
                        !use_full_pb,
                        (int)pr.size(), max_D, 15000, seed + 777
                    );
                    // FULL DOUBLE VERIFICATION before saving!
                    if (use_full_pb) {
                        if (full_pb.num_states == 0) {
                            auto all = task.enum_all_states();
                            full_pb = pack_states_avx2(task, all);
                        }
                        assert(eval_batch_avx2(full_pb, pol_nw, pol_ow) == 0);
                        assert(verify_pruned_half_ce_exhaustive(task, pol_nw, pol_ow, full_pb));
                    }
                    assert(verify_cadical_exact(task, pol_nw, pol_ow));

                    auto st = analyze_and_prune(task.n, pol_nw, pol_ow, task.sort_all);
                    printf("[FORGE %s] VERIFIED! L=%d D=%d (F=%d H=%d ops=%d) restart=%d\n",
                           tname.c_str(), st.L, st.D, st.F, st.H, st.ops, r);
                    fflush(stdout);

                    string fname = out_dir + "/" + tname + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
                    string pm = use_full_pb ? "exhaustive_swar+cadical_unsat" : "cadical_tseitin_unsat";
                    save_window_json(fname, task, st.pruned, pol_ow, pm);

                    cur_nw = st.pruned;
                    cur_ow = pol_ow;
                    have_valid = true;
                    cur_try = st.L - 1;
                    found = true;
                    consecutive_fails = 0;
                    break;
                }
            }
            if (!found) {
                printf("[FORGE %s] Failed L=%d D<=%d after %d restarts\n", tname.c_str(), cur_try, max_D, restarts);
                fflush(stdout);
                consecutive_fails++;
                if (!have_valid) {
                    cur_try += 4;
                    consecutive_fails = 0;
                    if (cur_try > start_L + 40) break;
                } else {
                    break;
                }
            }
        }
        return 0;
    }

    if (cmd == "sym-forge") {
        // window_synth sym-forge <task> <start_L> <target_L> <max_D> <steps> <restarts> <out_dir> [seed_json]
        string tname = argv[2];
        int start_L = stoi(argv[3]);
        int target_L = stoi(argv[4]);
        int max_D = stoi(argv[5]);
        int steps = stoi(argv[6]);
        int restarts = stoi(argv[7]);
        string out_dir = argv[8];
        string seed_json = argc > 9 ? argv[9] : "";

        auto task = WindowTask::make(tname);
        vector<int> out_wires;
        for (const auto& os : task.outputs) out_wires.push_back(os.rank);
        // Check all outputs & both critical slices (allows mirror pairs sharing center wire m!)
        int check_outs = (int)out_wires.size();

        bool use_full_pb = (task.total_states <= 2500000);
        PackedBatch256 crit_pb, full_pb;
        if (use_full_pb) {
            auto crit = task.enum_critical_states();
            crit_pb = pack_states_avx2(task, crit);
            printf("[SYM-FORGE %s] N=%d sym_crit=%d (total=%llu) check_outs=%d\n",
                   tname.c_str(), task.n, crit_pb.num_states, (unsigned long long)task.total_states, check_outs);
            fflush(stdout);
        }

        vector<SymOp> cur_ops;
        bool have_valid = false;
        if (!seed_json.empty()) {
            auto [snw, sow] = load_window_json(seed_json);
            // Pair into sym ops if symmetric
            auto layers = split_layers(task.n, snw);
            for (const auto& ly : layers) {
                vector<uint8_t> used(ly.size(), 0);
                for (size_t i = 0; i < ly.size(); i++) {
                    if (used[i]) continue;
                    used[i] = 1;
                    SymOp op = SymOp::make(task.n, ly[i].i, ly[i].j);
                    if (op.nce() == 2) {
                        CE mir = (ly[i] == op.a) ? op.b : op.a;
                        for (size_t j = i + 1; j < ly.size(); j++)
                            if (!used[j] && ly[j] == mir) { used[j] = 1; break; }
                    }
                    cur_ops.push_back(op);
                }
            }
            if (!use_full_pb || eval_sym_avx2(crit_pb, cur_ops, out_wires, check_outs) == 0) {
                have_valid = true;
                printf("[SYM-FORGE %s] Loaded sym seed L=%d D=%d\n",
                       tname.c_str(), count_sym_ce(cur_ops), sym_depth(task.n, cur_ops));
            } else {
                cur_ops.clear();
            }
        }

        int cur_try = have_valid ? min(start_L, count_sym_ce(cur_ops) - 1) : start_L;
        if (have_valid && max_D > 0 && sym_depth(task.n, cur_ops) > max_D) cur_try = min(start_L, count_sym_ce(cur_ops));

        while (cur_try >= target_L) {
            bool found = false;
            for (int r = 0; r < restarts; r++) {
                uint64_t seed = 0x517cc1b727220a95ULL ^ ((uint64_t)cur_try * 1000003ULL) ^ ((uint64_t)r * 999983ULL) ^ ((uint64_t)max_D * 131ULL);
                vector<SymOp> cand = cur_ops;
                bool from_scratch = (!have_valid) || (r >= restarts / 2);
                if (run_sym_forge_one(task, cand, out_wires, check_outs, use_full_pb ? &crit_pb : nullptr, !use_full_pb, cur_try, max_D, steps, seed, from_scratch)) {
                    cand = sym_greedy_prune(task, cand, out_wires, check_outs, use_full_pb ? &crit_pb : nullptr, !use_full_pb);
                    auto flat = flatten_sym(cand);
                    auto st = analyze_and_prune(task.n, flat, out_wires, task.sort_all);
                    // FULL DOUBLE VERIFICATION!
                    if (use_full_pb) {
                        if (full_pb.num_states == 0) {
                            auto all = task.enum_all_states();
                            full_pb = pack_states_avx2(task, all);
                        }
                        assert(eval_batch_avx2(full_pb, st.pruned, out_wires) == 0);
                        assert(verify_pruned_half_ce_exhaustive(task, st.pruned, out_wires, full_pb));
                    }
                    assert(verify_cadical_exact(task, st.pruned, out_wires));
                    printf("[SYM-FORGE %s] VERIFIED! L=%d D=%d (F=%d H=%d ops=%d) restart=%d (%s)\n",
                           tname.c_str(), st.L, st.D, st.F, st.H, st.ops, r, from_scratch ? "scratch" : "shrink");
                    fflush(stdout);
                    string fname = out_dir + "/" + tname + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
                    string pm = use_full_pb ? "exhaustive_swar+cadical_unsat" : "cadical_tseitin_unsat";
                    save_window_json(fname, task, st.pruned, out_wires, pm, "antipodal-symmetric GLS");
                    cur_ops = cand;
                    have_valid = true;
                    cur_try = st.L - 1;
                    found = true;
                    break;
                }
            }
            if (!found) {
                printf("[SYM-FORGE %s] Stopped at L=%d D<=%d after %d restarts\n", tname.c_str(), cur_try, max_D, restarts);
                fflush(stdout);
                if (!have_valid) {
                    cur_try += 2;
                    if (cur_try > start_L + 24) break;
                } else break;
            }
        }
        return 0;
    }

    if (cmd == "compose-joint") {
        // window_synth compose-joint <joint_name> <core_json> <branch_json> <out_json>
        // Supports: Joint2_3x3, Joint4_3x3, Joint2_5x5, Joint2_7x7, Joint2_3x3x3
        string jname = argv[2];
        string core_path = argv[3];
        string branch_path = argv[4];
        string out_path = argv[5];

        auto jtask = WindowTask::make(jname);
        auto [core_nw_raw, core_ow] = load_window_json(core_path);
        auto [br_nw_raw, br_ow] = load_window_json(branch_path);
        assert(br_ow.size() == 1);

        // Determine core input wire mappings and branch input wire mappings!
        // Each core instance i runs on core_in_map[i] (size core_N), producing core_ow (size R).
        // Each branch p runs on (core_out[br_core_idx[p]] ++ private_wires[p]), producing med_p!
        struct CoreInst { vector<int> in_wires; };
        struct BranchInst { int core_idx; vector<int> priv_wires; };
        vector<CoreInst> cores;
        vector<BranchInst> branches;
        int core_N = 0, br_N = 0;

        if (jname == "Joint2_3x3") {
            core_N = 6; br_N = 7;
            cores.push_back({{3,4,5, 6,7,8}});
            branches.push_back({0, {0,1,2}});
            branches.push_back({0, {9,10,11}});
        } else if (jname == "Joint4_3x3") {
            core_N = 6; br_N = 7;
            cores.push_back({{3,4,5, 6,7,8}});
            cores.push_back({{9,10,11, 12,13,14}});
            branches.push_back({0, {0,1,2}});
            branches.push_back({0, {9,10,11}});
            branches.push_back({1, {6,7,8}});
            branches.push_back({1, {15,16,17}});
        } else if (jname == "Joint2_5x5") {
            core_N = 20; br_N = 11;
            vector<int> c0(20), p0(5), p1(5);
            iota(c0.begin(), c0.end(), 5);
            iota(p0.begin(), p0.end(), 0);
            iota(p1.begin(), p1.end(), 25);
            cores.push_back({c0});
            branches.push_back({0, p0});
            branches.push_back({0, p1});
        } else if (jname == "Joint2_7x7") {
            core_N = 42; br_N = 15;
            vector<int> c0(42), p0(7), p1(7);
            iota(c0.begin(), c0.end(), 7);
            iota(p0.begin(), p0.end(), 0);
            iota(p1.begin(), p1.end(), 49);
            cores.push_back({c0});
            branches.push_back({0, p0});
            branches.push_back({0, p1});
        } else if (jname == "Joint2_3x3x3") {
            core_N = 18; br_N = 19;
            vector<int> c0(18), p0(9), p1(9);
            iota(c0.begin(), c0.end(), 9);
            iota(p0.begin(), p0.end(), 0);
            iota(p1.begin(), p1.end(), 27);
            cores.push_back({c0});
            branches.push_back({0, p0});
            branches.push_back({0, p1});
        } else {
            fprintf(stderr, "Unsupported compose-joint target: %s\n", jname.c_str());
            return 1;
        }

        auto cst = analyze_and_prune(core_N, core_nw_raw, core_ow);
        auto bst = analyze_and_prune(br_N, br_nw_raw, br_ow);

        // END-TO-END VERIFICATION 1: Exhaustive AVX2 (when total_states <= 2.5M)
        if (jtask.total_states <= 2500000) {
            auto all = jtask.enum_all_states();
            auto pb = pack_states_avx2(jtask, all);
            for (int b = 0; b < pb.num_blocks; b++) {
                vector<vector<Vec256>> cstate(cores.size(), vector<Vec256>(core_N));
                for (size_t ci = 0; ci < cores.size(); ci++) {
                    for (int w = 0; w < core_N; w++) cstate[ci][w] = pb.wires[(size_t)b * jtask.n + cores[ci].in_wires[w]];
                    for (size_t gi = 0; gi < cst.pruned.size(); gi++) {
                        int i = cst.pruned[gi].i, j = cst.pruned[gi].j;
                        __m256i a = cstate[ci][i], bv = cstate[ci][j];
                        if (cst.kind[gi] & 1) cstate[ci][i] = _mm256_and_si256(a, bv);
                        if (cst.kind[gi] & 2) cstate[ci][j] = _mm256_or_si256(a, bv);
                    }
                }
                for (size_t pi = 0; pi < branches.size(); pi++) {
                    vector<Vec256> bs(br_N);
                    int R = (int)core_ow.size();
                    for (int r = 0; r < R; r++) bs[r] = cstate[branches[pi].core_idx][core_ow[r]];
                    for (size_t k = 0; k < branches[pi].priv_wires.size(); k++)
                        bs[R + k] = pb.wires[(size_t)b * jtask.n + branches[pi].priv_wires[k]];
                    for (size_t gi = 0; gi < bst.pruned.size(); gi++) {
                        int i = bst.pruned[gi].i, j = bst.pruned[gi].j;
                        __m256i a = bs[i], bv = bs[j];
                        if (bst.kind[gi] & 1) bs[i] = _mm256_and_si256(a, bv);
                        if (bst.kind[gi] & 2) bs[j] = _mm256_or_si256(a, bv);
                    }
                    __m256i diff = _mm256_and_si256(
                        _mm256_xor_si256(bs[br_ow[0]], pb.exp_out[(size_t)b * pb.num_outputs + pi]),
                        pb.valid_mask[b]
                    );
                    assert(_mm256_testz_si256(diff, diff));
                }
            }
            printf("[COMPOSE %s] End-to-End Exhaustive AVX2 (%zu states): PASS!\n", jname.c_str(), all.size());
        }

        // END-TO-END VERIFICATION 2: CaDiCaL Tseitin UNSAT over ALL precondition states!
        for (size_t pi = 0; pi < branches.size(); pi++) {
            const auto& os = jtask.outputs[pi];
            int sz = (int)os.window.size();
            int thresh = sz - os.rank;
            vector<uint8_t> in_win(jtask.n, 0);
            for (int w : os.window) in_win[w] = 1;
            vector<vector<int>> win_runs;
            for (const auto& run : jtask.runs) {
                vector<int> sub;
                for (int w : run) if (in_win[w]) sub.push_back(w);
                if (!sub.empty()) win_runs.push_back(std::move(sub));
            }
            for (int slice = 0; slice < 2; slice++) {
                SatHelper sh;
                vector<int> in_v(jtask.n);
                for (int w = 0; w < jtask.n; w++) in_v[w] = sh.new_var();
                for (const auto& run : jtask.runs)
                    for (size_t k = 0; k + 1 < run.size(); k++) sh.cl(-in_v[run[k]], in_v[run[k + 1]]);
                // Encode shared core
                int ci = branches[pi].core_idx;
                vector<int> cv(core_N);
                for (int w = 0; w < core_N; w++) cv[w] = in_v[cores[ci].in_wires[w]];
                for (size_t gi = 0; gi < cst.pruned.size(); gi++) {
                    int a = cv[cst.pruned[gi].i], b = cv[cst.pruned[gi].j];
                    if (cst.kind[gi] & 1) { int lo = sh.new_var(); sh.cl(-lo, a); sh.cl(-lo, b); sh.cl(-a, -b, lo); cv[cst.pruned[gi].i] = lo; }
                    if (cst.kind[gi] & 2) { int hi = sh.new_var(); sh.cl(-a, hi); sh.cl(-b, hi); sh.cl(-hi, a, b); cv[cst.pruned[gi].j] = hi; }
                }
                // Encode branch pi
                vector<int> bv(br_N);
                int R = (int)core_ow.size();
                for (int r = 0; r < R; r++) bv[r] = cv[core_ow[r]];
                for (size_t k = 0; k < branches[pi].priv_wires.size(); k++) bv[R + k] = in_v[branches[pi].priv_wires[k]];
                for (size_t gi = 0; gi < bst.pruned.size(); gi++) {
                    int a = bv[bst.pruned[gi].i], b = bv[bst.pruned[gi].j];
                    if (bst.kind[gi] & 1) { int lo = sh.new_var(); sh.cl(-lo, a); sh.cl(-lo, b); sh.cl(-a, -b, lo); bv[bst.pruned[gi].i] = lo; }
                    if (bst.kind[gi] & 2) { int hi = sh.new_var(); sh.cl(-a, hi); sh.cl(-b, hi); sh.cl(-hi, a, b); bv[bst.pruned[gi].j] = hi; }
                }
                if (slice == 0) {
                    sh.enforce_runs_at_most(win_runs, in_v, thresh - 1, false);
                    sh.cl(bv[br_ow[0]]);
                } else {
                    sh.enforce_runs_at_most(win_runs, in_v, sz - thresh, true);
                    sh.cl(-bv[br_ow[0]]);
                }
                int res = sh.solver.solve();
                assert(res == 20);
            }
        }
        printf("[COMPOSE %s] End-to-End CaDiCaL Tseitin UNSAT (%llu states): PASS!\n",
               jname.c_str(), (unsigned long long)jtask.total_states);

        int tot_L = (int)cores.size() * cst.L + (int)branches.size() * bst.L;
        int tot_F = (int)cores.size() * cst.F + (int)branches.size() * bst.F;
        int tot_H = (int)cores.size() * cst.H + (int)branches.size() * bst.H;
        int tot_ops = (int)cores.size() * cst.ops + (int)branches.size() * bst.ops;
        int tot_D = cst.D + bst.D;
        int P = (int)branches.size();
        printf("[COMPOSE %s] TOTAL: L=%d (%.2f/px), D=%d (%d+%d), F=%d H=%d ops=%d (%.2f/px)\n",
               jname.c_str(), tot_L, (double)tot_L / P, tot_D, cst.D, bst.D, tot_F, tot_H, tot_ops, (double)tot_ops / P);

        // Save structured Forked-DAG Joint JSON
        ofstream out(out_path);
        auto dump_ces = [&](const vector<CE>& ces) {
            out << "[";
            for (size_t i = 0; i < ces.size(); i++) {
                if (i) out << ", ";
                out << "[" << ces[i].i << "," << ces[i].j << "]";
            }
            out << "]";
        };
        auto dump_kinds = [&](const vector<uint8_t>& ks) {
            out << "[";
            for (size_t i = 0; i < ks.size(); i++) {
                if (i) out << ",";
                out << (ks[i] == 3 ? "\"F\"" : (ks[i] == 1 ? "\"min\"" : "\"max\""));
            }
            out << "]";
        };
        auto dump_ints = [&](const vector<int>& vs) {
            out << "[";
            for (size_t i = 0; i < vs.size(); i++) {
                if (i) out << ",";
                out << vs[i];
            }
            out << "]";
        };
        out << "{\n";
        out << "  \"task\": \"" << jname << "\",\n";
        out << "  \"family\": \"" << jtask.family << "\",\n";
        out << "  \"architecture\": \"shared_core_fork_dag\",\n";
        out << "  \"N\": " << jtask.n << ",\n";
        out << "  \"num_outputs\": " << P << ",\n";
        out << "  \"total_L\": " << tot_L << ",\n";
        out << "  \"L_per_pixel\": " << ((double)tot_L / P) << ",\n";
        out << "  \"D\": " << tot_D << ",\n";
        out << "  \"total_full_ces\": " << tot_F << ",\n";
        out << "  \"total_half_ces\": " << tot_H << ",\n";
        out << "  \"total_ops_2F_plus_H\": " << tot_ops << ",\n";
        out << "  \"ops_per_pixel\": " << ((double)tot_ops / P) << ",\n";
        out << "  \"verified_states\": " << (unsigned long long)jtask.total_states << ",\n";
        out << "  \"proof_method\": \"" << (jtask.total_states <= 2500000 ? "exhaustive_swar+cadical_unsat" : "cadical_tseitin_unsat") << "\",\n";
        out << "  \"core_stage\": {\n";
        out << "    \"N\": " << core_N << ", \"L\": " << cst.L << ", \"D\": " << cst.D << ", \"ops\": " << cst.ops << ",\n";
        out << "    \"output_wires\": "; dump_ints(core_ow); out << ",\n";
        out << "    \"instances\": [";
        for (size_t ci = 0; ci < cores.size(); ci++) { if (ci) out << ", "; dump_ints(cores[ci].in_wires); }
        out << "],\n";
        out << "    \"nw\": "; dump_ces(cst.pruned); out << ",\n";
        out << "    \"op_kinds\": "; dump_kinds(cst.kind); out << "\n";
        out << "  },\n";
        out << "  \"branch_stage\": {\n";
        out << "    \"N\": " << br_N << ", \"L\": " << bst.L << ", \"D\": " << bst.D << ", \"ops\": " << bst.ops << ",\n";
        out << "    \"output_wire\": " << br_ow[0] << ",\n";
        out << "    \"instances\": [\n";
        for (size_t pi = 0; pi < branches.size(); pi++) {
            out << "      {\"core_idx\": " << branches[pi].core_idx << ", \"private_wires\": ";
            dump_ints(branches[pi].priv_wires);
            out << "}" << (pi + 1 < branches.size() ? ",\n" : "\n");
        }
        out << "    ],\n";
        out << "    \"nw\": "; dump_ces(bst.pruned); out << ",\n";
        out << "    \"op_kinds\": "; dump_kinds(bst.kind); out << "\n";
        out << "  }\n";
        out << "}\n";
        out.close();
        return 0;
    }

    if (cmd == "layer-forge") {
        // window_synth layer-forge <task> <D> <secs> <restarts> <out_dir> [seed_json_or_none] [seed]
        string tname = argv[2];
        int D = stoi(argv[3]);
        int secs = stoi(argv[4]);
        int restarts = stoi(argv[5]);
        string out_dir = argv[6];
        string seed_json = argc > 7 ? argv[7] : "none";
        uint64_t seed = argc > 8 ? stoull(argv[8]) : 0xF00DCAFE12345678ULL;
        auto task = WindowTask::make(tname);
        run_layer_forge(task, D, secs, restarts, out_dir, seed_json, seed);
        return 0;
    }

    if (cmd == "cold-forge") {
        // window_synth cold-forge <task> <start_L> <secs> <restarts> <out_dir> [seed]
        string tname = argv[2];
        int start_L = stoi(argv[3]);
        int secs = stoi(argv[4]);
        int restarts = stoi(argv[5]);
        string out_dir = argv[6];
        uint64_t seed = argc > 7 ? stoull(argv[7]) : 0xC01DF08612345678ULL;
        auto task = WindowTask::make(tname);
        run_cold_forge(task, start_L, secs, restarts, out_dir, seed);
        return 0;
    }

    if (cmd == "shrink-forge") {
        // window_synth shrink-forge <task> <seed_json> <max_D> <secs> <out_dir> [seed]
        string tname = argv[2];
        string seed_json = argv[3];
        int max_D = stoi(argv[4]);
        int secs = stoi(argv[5]);
        string out_dir = argv[6];
        uint64_t seed = argc > 7 ? stoull(argv[7]) : 0x51A1C0DE98765432ULL;
        auto task = WindowTask::make(tname);
        run_shrink_forge(task, seed_json, max_D, secs, out_dir, seed);
        return 0;
    }

    if (cmd == "sat-lns") {
        // window_synth sat-lns <size|depth> <task> <seed_json> <secs> <out_dir> [seed]
        string mode = argv[2];
        string tname = argv[3];
        string seed_json = argv[4];
        int secs = stoi(argv[5]);
        string out_dir = argv[6];
        uint64_t seed = argc > 7 ? stoull(argv[7]) : 0xA1B2C3D4E5F60718ULL;
        auto task = WindowTask::make(tname);
        auto [nw, ow] = load_window_json(seed_json);
        run_sat_lns(task, nw, ow, mode, secs, out_dir, seed);
        return 0;
    }

    if (cmd == "gls") {
        // window_synth gls <task> <seed_json_or_auto> <target_L> <max_D> <secs> <out_dir> [seed]
        string tname = argv[2];
        string seed_arg = argv[3];
        int target_L = stoi(argv[4]);
        int max_D = stoi(argv[5]);
        int secs = stoi(argv[6]);
        string out_dir = argv[7];
        uint64_t seed = argc > 8 ? stoull(argv[8]) : 0xDEADBEEF12345678ULL;
        auto task = WindowTask::make(tname);
        vector<CE> nw;
        vector<int> ow;
        if (seed_arg == "auto") tie(nw, ow) = build_constructive_seed(task);
        else tie(nw, ow) = load_window_json(seed_arg);
        run_gls_shrink(task, nw, ow, target_L, max_D, secs, out_dir, seed);
        return 0;
    }

    if (cmd == "surf") {
        // window_synth surf <task> <seed_json_or_auto> <target_D> <secs> <out_dir> [seed]
        string tname = argv[2];
        string seed_arg = argv[3];
        int target_D = stoi(argv[4]);
        int secs = stoi(argv[5]);
        string out_dir = argv[6];
        uint64_t seed = argc > 7 ? stoull(argv[7]) : 0xCAFEBABE12345678ULL;
        auto task = WindowTask::make(tname);
        vector<CE> nw;
        vector<int> ow;
        if (seed_arg == "auto") tie(nw, ow) = build_constructive_seed(task);
        else tie(nw, ow) = load_window_json(seed_arg);
        run_valid_manifold_surf(task, nw, ow, target_D, secs, out_dir, seed);
        return 0;
    }

    if (cmd == "sat-sym") {
        // window_synth sat-sym <task> <D> [max_ce] [timeout_s] [out_json]
        string tname = argv[2];
        int D = stoi(argv[3]);
        int max_ce = argc > 4 ? stoi(argv[4]) : 0;
        int timeout = argc > 5 ? stoi(argv[5]) : 60;
        string out_json = argc > 6 ? argv[6] : "";
        auto task = WindowTask::make(tname);
        auto crit = task.enum_critical_states();
        if (task.outputs.size() == 1) {
            int m = task.n / 2;
            vector<State> half;
            for (const auto& s : crit) if (s.popcount() == m) half.push_back(s);
            crit.swap(half);
        }
        auto res = sat_synth_sym_layered(task, D, max_ce, timeout, crit);
        if (res.found) {
            auto all = task.enum_all_states();
            auto full_pb = pack_states_avx2(task, all);
            assert(eval_batch_avx2(full_pb, res.nw, res.out_wires) == 0);
            assert(verify_pruned_half_ce_exhaustive(task, res.nw, res.out_wires, full_pb));
            assert(verify_cadical_exact(task, res.nw, res.out_wires));
            auto st = analyze_and_prune(task.n, res.nw, res.out_wires, task.sort_all);
            printf("[SAT-SYM %s D=%d maxL=%d] SAT! L=%d D=%d (F=%d H=%d ops=%d) %.2fs\n",
                   tname.c_str(), D, max_ce, st.L, st.D, st.F, st.H, st.ops, res.elapsed_sec);
            if (!out_json.empty()) save_window_json(out_json, task, st.pruned, res.out_wires, "exhaustive_swar+cadical_unsat", "antipodal-symmetric SAT");
        } else if (res.proven_unsat) {
            printf("[SAT-SYM %s D=%d maxL=%d] PROVEN UNSAT (%.2fs)\n", tname.c_str(), D, max_ce, res.elapsed_sec);
        } else {
            printf("[SAT-SYM %s D=%d maxL=%d] TIMEOUT (%.2fs)\n", tname.c_str(), D, max_ce, res.elapsed_sec);
        }
        return 0;
    }

    if (cmd == "forge-sk") {
        // Generalized S_M-Quotient Two-Stage Synthesizer for 2D_5x5, 2D_7x7, 3D_3x3x3!
        // Stage 1: optimal pruned row/plane rank selectors -> exact S_M invariance!
        // Stage 2: ultra-fast surfing on canonical quotient states (~30-300 critical states = 1-2 AVX2 blocks!),
        // followed by FULL exhaustive verification over ALL (K+1)^M states + CaDiCaL Tseitin UNSAT!
        string tname = argv[2];
        int surf_secs = argc > 3 ? stoi(argv[3]) : 35;
        string out_dir = argc > 4 ? argv[4] : "records/window";
        auto task = WindowTask::make(tname);
        int M = (int)task.runs.size();     // number of columns/pillars (5, 7, 9, or 4/6 for Core!)
        int K = (int)task.runs[0].size();  // height (5, 7, or 3)
        int N = task.n;
        int lo_rank = task.outputs.front().rank;
        int hi_rank = task.outputs.back().rank;
        int nout = (int)task.outputs.size();

        vector<CE> stage1;
        vector<vector<int>> frag_runs;
        int discarded_low = 0;
        for (int r = 0; r < K; r++) {
            vector<int> row(M);
            for (int c = 0; c < M; c++) row[c] = c * K + r;
            vector<int> want_ranks;
            for (int p = 0; p < M; p++) {
                int lo_b = (r + 1) * (p + 1) - 1;       // guaranteed <=
                int hi_b = (K - r) * (M - p) - 1;       // guaranteed >=
                // Element can land in [lo_rank .. hi_rank] iff lo_b <= hi_rank && hi_b <= (N - 1 - lo_rank)
                if (lo_b <= hi_rank && hi_b <= (N - 1 - lo_rank)) want_ranks.push_back(p);
                else if (hi_b > (N - 1 - lo_rank)) discarded_low++;
            }
            if (want_ranks.empty()) continue;
            auto rnw = optimize_row_selector(M, want_ranks, 1.5, 0x100001ULL * (r + 1) + (uint64_t)N);
            for (auto c : rnw) stage1.push_back({row[c.i], row[c.j]});
            vector<int> frag;
            for (int p : want_ranks) frag.push_back(row[p]);
            frag_runs.push_back(frag);
        }
        printf("[SK %s] Stage 1 (optimized row selectors): L=%zu D=%d\n", tname.c_str(), stage1.size(), compute_depth(N, stage1));

        // Enumerate canonical column-ordered states 0 <= c0 <= ... <= c_{M-1} <= K
        vector<State> canon_all, canon_crit;
        function<void(int, int, int, State)> gen_canon = [&](int col, int min_w, int sum_w, State s) {
            if (col == M) {
                canon_all.push_back(s);
                // Critical iff sum_w is near any output threshold N - rank or N - rank - 1
                int w_lo = N - hi_rank - 1;
                int w_hi = N - lo_rank;
                if (sum_w >= w_lo && sum_w <= w_hi) canon_crit.push_back(s);
                return;
            }
            for (int w = min_w; w <= K; w++) {
                State ns = s;
                for (int t = 0; t < w; t++) ns.set(col * K + (K - 1 - t));
                gen_canon(col + 1, w, sum_w + w, ns);
            }
        };
        gen_canon(0, 0, 0, State{});

        vector<int> surv;
        for (const auto& f : frag_runs) for (int w : f) surv.push_back(w);
        sort(surv.begin(), surv.end());
        int S = (int)surv.size();
        unordered_map<int, int> w2loc;
        for (int i = 0; i < S; i++) w2loc[surv[i]] = i;

        vector<vector<int>> loc_runs;
        for (const auto& f : frag_runs) {
            vector<int> lf;
            for (int w : f) lf.push_back(w2loc[w]);
            loc_runs.push_back(lf);
        }
        vector<pair<int, int>> dnw2;
        auto merged2 = dir_merge_runs(loc_runs, dnw2);
        vector<int> loc_outs;
        for (const auto& os : task.outputs) loc_outs.push_back(merged2[os.rank - discarded_low]);
        auto [s2_nw, s2_ow] = to_standard_form(S, dnw2, loc_outs);
        s2_nw = analyze_and_prune(S, s2_nw, s2_ow).pruned;
        printf("[SK %s] Survivors S=%d, canon_crit=%zu, Stage 2 init L=%zu D=%d\n",
               tname.c_str(), S, canon_crit.size(), s2_nw.size(), compute_depth(S, s2_nw));
        fflush(stdout);

        auto eval_s1_S = [&](const vector<State>& in_states) {
            PackedBatch256 pb;
            pb.n = S;
            pb.num_states = (int)in_states.size();
            pb.num_blocks = (pb.num_states + 255) / 256;
            pb.num_outputs = nout;
            pb.wires.assign((size_t)pb.num_blocks * S, Vec256());
            pb.exp_out.assign((size_t)pb.num_blocks * nout, Vec256());
            pb.valid_mask.assign(pb.num_blocks, Vec256());
            auto pbN = pack_states_avx2(task, in_states);
            alignas(32) __m256i w[128];
            for (int b = 0; b < pbN.num_blocks; b++) {
                memcpy(w, &pbN.wires[(size_t)b * N], sizeof(Vec256) * N);
                for (auto c : stage1) {
                    __m256i a = w[c.i], bv = w[c.j];
                    w[c.i] = _mm256_and_si256(a, bv);
                    w[c.j] = _mm256_or_si256(a, bv);
                }
                for (int i = 0; i < S; i++) pb.wires[(size_t)b * S + i] = w[surv[i]];
                for (int p = 0; p < nout; p++) pb.exp_out[(size_t)b * nout + p] = pbN.exp_out[(size_t)b * nout + p];
                pb.valid_mask[b] = pbN.valid_mask[b];
            }
            return pb;
        };
        auto pbS_crit = eval_s1_S(canon_crit);
        assert(eval_batch_avx2(pbS_crit, s2_nw, s2_ow) == 0);

        Rng rng(0x55AA33CC11223344ULL ^ (uint64_t)N * 999983ULL);
        auto t0 = chrono::steady_clock::now();
        auto full_dropS = [&](vector<CE>& cur) {
            bool ch = true;
            while (ch) {
                ch = false;
                for (int idx = (int)cur.size() - 1; idx >= 0; idx--) {
                    CE sv = cur[idx];
                    cur.erase(cur.begin() + idx);
                    if (eval_batch_avx2(pbS_crit, cur, s2_ow) == 0) {
                        cur = analyze_and_prune(S, cur, s2_ow).pruned;
                        ch = true; break;
                    }
                    cur.insert(cur.begin() + idx, sv);
                }
            }
        };
        full_dropS(s2_nw);
        vector<CE> best_s2 = s2_nw;
        printf("[SK %s] Stage 2 after drop: L=%zu D=%d (total L=%zu)\n",
               tname.c_str(), best_s2.size(), compute_depth(S, best_s2), stage1.size() + best_s2.size());
        fflush(stdout);

        while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < surf_secs) {
            int m2 = (int)s2_nw.size();
            int mv = rng.randint(100);
            int idx = rng.randint(m2);
            if (mv < 38) {
                int pos = rng.randint(m2);
                if (pos == idx) continue;
                CE tmp = s2_nw[idx];
                s2_nw.erase(s2_nw.begin() + idx);
                s2_nw.insert(s2_nw.begin() + pos, tmp);
                if (eval_batch_avx2(pbS_crit, s2_nw, s2_ow) != 0) {
                    s2_nw.erase(s2_nw.begin() + pos);
                    s2_nw.insert(s2_nw.begin() + idx, tmp);
                } else if (s2_nw.size() == best_s2.size() && compute_depth(S, s2_nw) < compute_depth(S, best_s2)) {
                    best_s2 = s2_nw;
                }
            } else if (mv < 70) {
                CE old = s2_nw[idx];
                int a = old.i, b = old.j;
                if (rng.randint(2) == 0) { a = rng.randint(S - 1); if (a >= b) a++; }
                else { b = rng.randint(S - 1); if (b >= a) b++; }
                if (a > b) swap(a, b);
                s2_nw[idx] = {a, b};
                if (eval_batch_avx2(pbS_crit, s2_nw, s2_ow) != 0) s2_nw[idx] = old;
                else if (s2_nw.size() == best_s2.size() && compute_depth(S, s2_nw) < compute_depth(S, best_s2))
                    best_s2 = s2_nw;
            } else if (mv < 92) {
                if ((int)s2_nw.size() < (int)best_s2.size() + 2) {
                    int pos = rng.randint(m2 + 1);
                    int a = rng.randint(S), b = rng.randint(S - 1);
                    if (b >= a) b++;
                    if (a > b) swap(a, b);
                    s2_nw.insert(s2_nw.begin() + pos, {a, b});
                    vector<CE> tmp = s2_nw;
                    full_dropS(tmp);
                    if (tmp.size() < s2_nw.size() - 1) {
                        s2_nw = tmp;
                        if (s2_nw.size() < best_s2.size() ||
                            (s2_nw.size() == best_s2.size() && compute_depth(S, s2_nw) < compute_depth(S, best_s2))) {
                            best_s2 = s2_nw;
                            printf("[SK %s %.1fs] Stage 2 L=%zu D=%d -> total L=%zu\n",
                                   tname.c_str(), chrono::duration<double>(chrono::steady_clock::now() - t0).count(),
                                   best_s2.size(), compute_depth(S, best_s2), stage1.size() + best_s2.size());
                            fflush(stdout);
                        }
                    } else if (tmp.size() == s2_nw.size() - 1 && rng.randint(3) == 0) {
                        s2_nw = tmp;
                    } else {
                        s2_nw.erase(s2_nw.begin() + pos);
                    }
                }
            } else {
                full_dropS(s2_nw);
                if (s2_nw.size() < best_s2.size() ||
                    (s2_nw.size() == best_s2.size() && compute_depth(S, s2_nw) < compute_depth(S, best_s2))) {
                    best_s2 = s2_nw;
                    printf("[SK %s %.1fs] Stage 2 L=%zu D=%d -> total L=%zu\n",
                           tname.c_str(), chrono::duration<double>(chrono::steady_clock::now() - t0).count(),
                           best_s2.size(), compute_depth(S, best_s2), stage1.size() + best_s2.size());
                    fflush(stdout);
                }
            }
        }

        // Compose full network, prune, and DOUBLE-VERIFY across ALL (K+1)^M states + CaDiCaL UNSAT!
        vector<CE> full = stage1;
        for (auto c : best_s2) {
            int a = surv[c.i], b = surv[c.j];
            if (a > b) swap(a, b);
            full.push_back({a, b});
        }
        vector<int> outN;
        for (int ow : s2_ow) outN.push_back(surv[ow]);
        auto st = analyze_and_prune(N, full, outN);
        auto all = task.enum_all_states();
        auto full_pb = pack_states_avx2(task, all);
        assert(eval_batch_avx2(full_pb, st.pruned, outN) == 0);
        assert(verify_pruned_half_ce_exhaustive(task, st.pruned, outN, full_pb));
        assert(verify_cadical_exact(task, st.pruned, outN));
        printf("[SK %s] 100%% VERIFIED ALL %zu STATES + CaDiCaL UNSAT! L=%d D=%d (F=%d H=%d ops=%d)\n",
               tname.c_str(), all.size(), st.L, st.D, st.F, st.H, st.ops);
        string fname = out_dir + "/" + tname + "_L" + to_string(st.L) + "_D" + to_string(st.D) + ".json";
        save_window_json(fname, task, st.pruned, outN, "exhaustive_swar+cadical_unsat", "S_M-quotient two-stage surf");
        return 0;
    }

    if (cmd == "forge-9x9") {
        // Exact S_9-Quotient Verified 2D_9x9 Synthesizer & Prover (10^9 states!)
        // Stage 1: 9 row-wise rank selectors (each 100% verified on all 2^9 = 512 states -> exact S_9 invariance!)
        // Stage 2: 47-wire diagonal survivor network surfs over all C(18,9)=48,620 canonical column-ordered states!
        // Proved end-to-end by: 9x512 exhaustive + 48,620 exhaustive AVX2 + CaDiCaL Tseitin UNSAT!
        int surf_secs = argc > 2 ? stoi(argv[2]) : 45;
        string out_dir = argc > 3 ? argv[3] : "records/window";
        auto task = WindowTask::make("2D_9x9");
        const int k = 9, m = 40;

        // 1) Build & greedy-prune each of the 9 row selectors on all 2^9 = 512 states!
        vector<CE> stage1;
        vector<vector<int>> frag_runs;
        int discarded_low = 0;
        for (int r = 0; r < k; r++) {
            vector<int> row(k);
            for (int c = 0; c < k; c++) row[c] = c * k + r;
            vector<int> want_ranks;
            for (int p = 0; p < k; p++) {
                int lo_b = (r + 1) * (p + 1) - 1;
                int hi_b = (k - r) * (k - p) - 1;
                if (lo_b <= m && hi_b <= m) want_ranks.push_back(p);
                else if (hi_b > m) discarded_low++;
            }
            auto rnw = optimize_row_selector(9, want_ranks, 2.0, 0x900001ULL * (r + 1));
            for (auto c : rnw) stage1.push_back({row[c.i], row[c.j]});
            vector<int> frag;
            for (int p : want_ranks) frag.push_back(row[p]);
            frag_runs.push_back(frag);
        }
        printf("[9x9] Stage 1 (9 verified S_9-invariant row selectors): L=%zu D=%d\n",
               stage1.size(), compute_depth(81, stage1));

        // 2) Enumerate ALL C(18, 9) = 48,620 canonical column-ordered states 0 <= c0 <= ... <= c8 <= 9!
        vector<State> canon_all, canon_crit;
        function<void(int, int, int, State)> gen_canon = [&](int col, int min_w, int sum_w, State s) {
            if (col == 9) {
                canon_all.push_back(s);
                if (sum_w == 40 || sum_w == 41) canon_crit.push_back(s);
                return;
            }
            for (int w = min_w; w <= 9; w++) {
                State ns = s;
                for (int t = 0; t < w; t++) ns.set(col * 9 + (8 - t));
                gen_canon(col + 1, w, sum_w + w, ns);
            }
        };
        gen_canon(0, 0, 0, State{});
        printf("[9x9] Canonical S_9-quotient states: %zu total, %zu critical (w=40,41)\n",
               canon_all.size(), canon_crit.size());
        assert(canon_all.size() == 48620);

        // 3) Build Stage 2 initial merge on the 47 survivor wires
        vector<int> surv;
        for (const auto& f : frag_runs) for (int w : f) surv.push_back(w);
        sort(surv.begin(), surv.end());
        assert(surv.size() == 47);
        unordered_map<int, int> w2loc;
        for (int i = 0; i < 47; i++) w2loc[surv[i]] = i;

        vector<vector<int>> loc_runs;
        for (const auto& f : frag_runs) {
            vector<int> lf;
            for (int w : f) lf.push_back(w2loc[w]);
            loc_runs.push_back(lf);
        }
        vector<pair<int, int>> dnw2;
        auto merged2 = dir_merge_runs(loc_runs, dnw2);
        int loc_out = merged2[40 - discarded_low];
        auto [s2_nw, s2_ow] = to_standard_form(47, dnw2, {loc_out});
        s2_nw = analyze_and_prune(47, s2_nw, s2_ow).pruned;
        printf("[9x9] Stage 2 initial (47 survivors): L=%zu D=%d out_loc=%d\n",
               s2_nw.size(), compute_depth(47, s2_nw), s2_ow[0]);

        // Transform canon_all and canon_crit through Stage 1 -> 47-wire input states for Stage 2!
        auto eval_s1_47 = [&](const vector<State>& in_states) {
            WindowTask t47;
            t47.n = 47;
            t47.outputs.push_back({{}, 0, "med"});
            PackedBatch256 pb;
            pb.n = 47;
            pb.num_states = (int)in_states.size();
            pb.num_blocks = (pb.num_states + 255) / 256;
            pb.num_outputs = 1;
            pb.wires.assign((size_t)pb.num_blocks * 47, Vec256());
            pb.exp_out.assign((size_t)pb.num_blocks, Vec256());
            pb.valid_mask.assign(pb.num_blocks, Vec256());
            // Since canon inputs are ALREADY column-ordered, every row is ALREADY sorted in Stage 1!
            // Still explicitly run Stage 1 to be 100% concrete!
            auto pb81 = pack_states_avx2(task, in_states);
            alignas(32) __m256i w[81];
            for (int b = 0; b < pb81.num_blocks; b++) {
                memcpy(w, &pb81.wires[(size_t)b * 81], sizeof(Vec256) * 81);
                for (auto c : stage1) {
                    __m256i a = w[c.i], bv = w[c.j];
                    w[c.i] = _mm256_and_si256(a, bv);
                    w[c.j] = _mm256_or_si256(a, bv);
                }
                for (int i = 0; i < 47; i++) pb.wires[(size_t)b * 47 + i] = w[surv[i]];
                pb.exp_out[b] = pb81.exp_out[b];
                pb.valid_mask[b] = pb81.valid_mask[b];
            }
            return pb;
        };

        auto pb47_crit = eval_s1_47(canon_crit);
        auto pb47_all = eval_s1_47(canon_all);
        assert(eval_batch_avx2(pb47_all, s2_nw, s2_ow) == 0);

        // 4) Surf Stage 2 on 47 wires over all 4,216 critical canonical states!
        Rng rng(0x9999888877776666ULL);
        auto t0 = chrono::steady_clock::now();
        auto full_drop47 = [&](vector<CE>& cur) {
            bool ch = true;
            while (ch) {
                ch = false;
                for (int idx = (int)cur.size() - 1; idx >= 0; idx--) {
                    CE sv = cur[idx];
                    cur.erase(cur.begin() + idx);
                    if (eval_batch_avx2(pb47_crit, cur, s2_ow) == 0) {
                        cur = analyze_and_prune(47, cur, s2_ow).pruned;
                        ch = true; break;
                    }
                    cur.insert(cur.begin() + idx, sv);
                }
            }
        };
        full_drop47(s2_nw);
        printf("[9x9] Stage 2 after greedy drop: L=%zu D=%d\n", s2_nw.size(), compute_depth(47, s2_nw));
        fflush(stdout);

        vector<CE> best_s2 = s2_nw;
        while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < surf_secs) {
            int m2 = (int)s2_nw.size();
            int mv = rng.randint(100);
            int idx = rng.randint(m2);
            if (mv < 40) {
                int pos = rng.randint(m2);
                if (pos == idx) continue;
                CE tmp = s2_nw[idx];
                s2_nw.erase(s2_nw.begin() + idx);
                s2_nw.insert(s2_nw.begin() + pos, tmp);
                if (eval_batch_avx2(pb47_crit, s2_nw, s2_ow) != 0) {
                    s2_nw.erase(s2_nw.begin() + pos);
                    s2_nw.insert(s2_nw.begin() + idx, tmp);
                }
            } else if (mv < 72) {
                CE old = s2_nw[idx];
                int a = old.i, b = old.j;
                if (rng.randint(2) == 0) { a = rng.randint(46); if (a >= b) a++; }
                else { b = rng.randint(46); if (b >= a) b++; }
                if (a > b) swap(a, b);
                s2_nw[idx] = {a, b};
                if (eval_batch_avx2(pb47_crit, s2_nw, s2_ow) != 0) s2_nw[idx] = old;
            } else if (mv < 92) {
                if ((int)s2_nw.size() < (int)best_s2.size() + 2) {
                    int pos = rng.randint(m2 + 1);
                    int a = rng.randint(47), b = rng.randint(46);
                    if (b >= a) b++;
                    if (a > b) swap(a, b);
                    s2_nw.insert(s2_nw.begin() + pos, {a, b});
                    vector<CE> tmp = s2_nw;
                    full_drop47(tmp);
                    if (tmp.size() < s2_nw.size() - 1) {
                        s2_nw = tmp;
                        if (s2_nw.size() < best_s2.size() ||
                            (s2_nw.size() == best_s2.size() && compute_depth(47, s2_nw) < compute_depth(47, best_s2))) {
                            best_s2 = s2_nw;
                            printf("[9x9 %.1fs] Stage 2 improved! L=%zu D=%d (total L=%zu)\n",
                                   chrono::duration<double>(chrono::steady_clock::now() - t0).count(),
                                   best_s2.size(), compute_depth(47, best_s2), stage1.size() + best_s2.size());
                            fflush(stdout);
                        }
                    } else if (tmp.size() == s2_nw.size() - 1 && rng.randint(3) == 0) {
                        s2_nw = tmp;
                    } else {
                        s2_nw.erase(s2_nw.begin() + pos);
                    }
                }
            } else {
                full_drop47(s2_nw);
                if (s2_nw.size() < best_s2.size() ||
                    (s2_nw.size() == best_s2.size() && compute_depth(47, s2_nw) < compute_depth(47, best_s2))) {
                    best_s2 = s2_nw;
                    printf("[9x9 %.1fs] Stage 2 improved! L=%zu D=%d (total L=%zu)\n",
                           chrono::duration<double>(chrono::steady_clock::now() - t0).count(),
                           best_s2.size(), compute_depth(47, best_s2), stage1.size() + best_s2.size());
                    fflush(stdout);
                }
            }
        }

        // 5) Compose full 81-wire 2D_9x9 network & DOUBLE-VERIFY!
        vector<CE> full81 = stage1;
        for (auto c : best_s2) {
            int a = surv[c.i], b = surv[c.j];
            if (a > b) swap(a, b);
            full81.push_back({a, b});
        }
        vector<int> out81 = {surv[s2_ow[0]]};
        auto st81 = analyze_and_prune(81, full81, out81);

        // Verify 1: Exhaustive AVX2 over ALL 48,620 canonical column-ordered states (including Half-CE pruned!)
        auto pb81_all = pack_states_avx2(task, canon_all);
        assert(eval_batch_avx2(pb81_all, st81.pruned, out81) == 0);
        assert(verify_pruned_half_ce_exhaustive(task, st81.pruned, out81, pb81_all));

        // Verify 2: CaDiCaL Tseitin UNSAT over ALL column-ordered 81-wire inputs (coupled with 9x512 S_9-invariance = exact 10^9 proof!)
        for (int slice = 0; slice < 2; slice++) {
            SatHelper sh;
            vector<int> in_v(81);
            for (int w = 0; w < 81; w++) in_v[w] = sh.new_var();
            // Column monotonicity
            for (int c = 0; c < 9; c++)
                for (int r = 0; r < 8; r++) sh.cl(-in_v[c * 9 + r], in_v[c * 9 + r + 1]);
            // S_9 symmetry-breaking (proven exact by 9x512 verification of Stage 1!)
            for (int c = 0; c < 8; c++)
                for (int r = 0; r < 9; r++) sh.cl(-in_v[c * 9 + r], in_v[(c + 1) * 9 + r]);
            vector<int> cur = in_v;
            for (size_t idx = 0; idx < st81.pruned.size(); idx++) {
                auto c = st81.pruned[idx];
                uint8_t kd = st81.kind[idx];
                int a = cur[c.i], b = cur[c.j];
                if (kd & 1) { int lo = sh.new_var(); sh.cl(-lo, a); sh.cl(-lo, b); sh.cl(-a, -b, lo); cur[c.i] = lo; }
                if (kd & 2) { int hi = sh.new_var(); sh.cl(-a, hi); sh.cl(-b, hi); sh.cl(-hi, a, b); cur[c.j] = hi; }
            }
            if (slice == 0) { sh.enforce_runs_at_most(task.runs, in_v, 40, false); sh.cl(cur[out81[0]]); }
            else { sh.enforce_runs_at_most(task.runs, in_v, 40, true); sh.cl(-cur[out81[0]]); }
            int res = sh.solver.solve();
            assert(res == 20);
        }
        printf("[9x9] 100%% EXACT 10^9 PROOF PASSED (9x512 S_9-invariance + 48,620 AVX2 + CaDiCaL Tseitin UNSAT)!\n");
        printf("[9x9] FINAL: L=%d D=%d (F=%d H=%d ops=%d) out=%d\n",
               st81.L, st81.D, st81.F, st81.H, st81.ops, out81[0]);
        string fname = out_dir + "/2D_9x9_L" + to_string(st81.L) + "_D" + to_string(st81.D) + ".json";
        save_window_json(fname, task, st81.pruned, out81,
                         "s9_quotient_exhaustive_48620+9x512+cadical_tseitin_unsat",
                         "exact 10^9 column-monotonic proof via verified S_9-invariant Stage-1 + CaDiCaL UNSAT");
        return 0;
    }

    if (cmd == "compose-prefix") {
        // window_synth compose-prefix <target> <prefix_merge_json> <suffix_json> <out_json>
        // Composes parallel prefix merges (e.g. 2x MergeSort_5_5) + suffix (e.g. Merge3_10_5_10) -> target!
        string tname = argv[2];
        string pref_path = argv[3];
        string suf_path = argv[4];
        string out_path = argv[5];

        auto task = WindowTask::make(tname);
        auto [pnw, pow_] = load_window_json(pref_path);
        auto [snw, sow] = load_window_json(suf_path);
        vector<CE> full;
        vector<int> out_w;

        if (tname == "2D_5x5") {
            // Map Col0+Col1 -> [0..9], Col2 -> [10..14], Col3+Col4 -> [15..24]
            // Note: wires 0..9 = Col0+Col1, wires 10..14 = Col2, wires 15..24 = Col3+Col4!
            // That's IDENTITY wire mapping!!
            for (auto c : pnw) full.push_back({c.i, c.j});
            for (auto c : pnw) full.push_back({15 + c.i, 15 + c.j});
            for (auto c : snw) full.push_back(c);
            out_w = sow;
        } else if (tname == "Core_4x5_Mid6") {
            for (auto c : pnw) full.push_back({c.i, c.j});
            for (auto c : pnw) full.push_back({10 + c.i, 10 + c.j});
            for (auto c : snw) full.push_back(c);
            out_w = sow;
        } else if (tname == "3D_3x3x3") {
            for (int g = 0; g < 3; g++)
                for (auto c : pnw) full.push_back({g * 9 + c.i, g * 9 + c.j});
            for (auto c : snw) full.push_back(c);
            out_w = sow;
        } else if (tname == "Core_6x3_Mid10") {
            for (int g = 0; g < 2; g++)
                for (auto c : pnw) full.push_back({g * 9 + c.i, g * 9 + c.j});
            for (auto c : snw) full.push_back(c);
            out_w = sow;
        } else if (tname == "2D_7x7") {
            for (int g = 0; g < 3; g++)
                for (auto c : pnw) full.push_back({g * 14 + c.i, g * 14 + c.j});
            for (auto c : snw) full.push_back(c);
            out_w = sow;
        } else if (tname == "Core_6x7_Mid8") {
            for (int g = 0; g < 3; g++)
                for (auto c : pnw) full.push_back({g * 14 + c.i, g * 14 + c.j});
            for (auto c : snw) full.push_back(c);
            out_w = sow;
        } else {
            fprintf(stderr, "Unsupported compose-prefix target: %s\n", tname.c_str());
            return 1;
        }

        auto st = analyze_and_prune(task.n, full, out_w);
        auto all = task.enum_all_states();
        auto full_pb = pack_states_avx2(task, all);
        assert(eval_batch_avx2(full_pb, st.pruned, out_w) == 0);
        assert(verify_pruned_half_ce_exhaustive(task, st.pruned, out_w, full_pb));
        assert(verify_cadical_exact(task, st.pruned, out_w));
        printf("[COMPOSE-PREFIX %s] 100%% VERIFIED ALL %zu STATES + CaDiCaL UNSAT! L=%d D=%d (F=%d H=%d ops=%d)\n",
               tname.c_str(), all.size(), st.L, st.D, st.F, st.H, st.ops);
        save_window_json(out_path, task, st.pruned, out_w, "exhaustive_swar+cadical_unsat", "pairwise-merge + compressed median");
        return 0;
    }

    if (cmd == "compose-joint4-5x5") {
        // 3-Stage Hierarchical Shared-Core Forked-DAG for Joint4_5x5 (8 sorted cols of 5 = 40 wires -> 4 medians!)
        // Stage 0 (Pairwise): S12 = Merge55(Col1, Col2), S34 = Merge55(Col3, Col4), S56 = Merge55(Col5, Col6)
        //   (Note: S34 is shared by ALL 4 PIXELS!)
        // Stage 1 (Core):     CoreA = Core_2x10_Mid6(S12, S34) [shared by P0,P1], CoreB = Core_2x10_Mid6(S34, S56) [shared by P2,P3]
        // Stage 2 (Branch):   P0 = MergeMed_6_5(CoreA, Col0), P1 = MergeMed_6_5(CoreA, Col5),
        //                     P2 = MergeMed_6_5(CoreB, Col2), P3 = MergeMed_6_5(CoreB, Col7)
        // Verified end-to-end across ALL 6^8 = 1,679,616 states (Exhaustive AVX2 + CaDiCaL Tseitin UNSAT)!
        string m55_path = argv[2];
        string c20_path = argv[3];
        string br_path = argv[4];
        string out_path = argv[5];

        auto jtask = WindowTask::make("Joint4_5x5");
        auto [m55_raw, _m55ow] = load_window_json(m55_path);
        auto [c20_raw, c20_ow] = load_window_json(c20_path);
        auto [br_raw, br_ow] = load_window_json(br_path);
        assert(c20_ow.size() == 6 && br_ow.size() == 1);

        auto mst = analyze_and_prune(10, m55_raw, {}, true);
        auto cst = analyze_and_prune(20, c20_raw, c20_ow, false);
        auto bst = analyze_and_prune(11, br_raw, br_ow, false);

        // Pair instances: S0 = Cols 1,2 ([5..14]), S1 = Cols 3,4 ([15..24]), S2 = Cols 5,6 ([25..34])
        vector<vector<int>> pair_in = {
            {5,6,7,8,9, 10,11,12,13,14},
            {15,16,17,18,19, 20,21,22,23,24},
            {25,26,27,28,29, 30,31,32,33,34}
        };
        // Core instances: Core0 = (S0, S1), Core1 = (S1, S2)
        vector<pair<int, int>> core_pairs = {{0, 1}, {1, 2}};
        // Branch instances: (core_idx, priv_col_start)
        vector<pair<int, int>> br_insts = {
            {0, 0},  // P0: Core(1,2,3,4) + Col 0
            {0, 25}, // P1: Core(1,2,3,4) + Col 5
            {1, 10}, // P2: Core(3,4,5,6) + Col 2
            {1, 35}  // P3: Core(3,4,5,6) + Col 7
        };

        // 1) END-TO-END EXHAUSTIVE AVX2 over ALL 1,679,616 states!
        auto all = jtask.enum_all_states();
        auto pb = pack_states_avx2(jtask, all);
        for (int b = 0; b < pb.num_blocks; b++) {
            Vec256 S[3][10];
            for (int si = 0; si < 3; si++) {
                for (int w = 0; w < 10; w++) S[si][w] = pb.wires[(size_t)b * 40 + pair_in[si][w]];
                for (size_t gi = 0; gi < mst.pruned.size(); gi++) {
                    int i = mst.pruned[gi].i, j = mst.pruned[gi].j;
                    __m256i a = S[si][i], bv = S[si][j];
                    S[si][i] = _mm256_and_si256(a, bv);
                    S[si][j] = _mm256_or_si256(a, bv);
                }
            }
            Vec256 C[2][20];
            for (int ci = 0; ci < 2; ci++) {
                for (int w = 0; w < 10; w++) C[ci][w] = S[core_pairs[ci].first][w];
                for (int w = 0; w < 10; w++) C[ci][10 + w] = S[core_pairs[ci].second][w];
                for (size_t gi = 0; gi < cst.pruned.size(); gi++) {
                    int i = cst.pruned[gi].i, j = cst.pruned[gi].j;
                    __m256i a = C[ci][i], bv = C[ci][j];
                    if (cst.kind[gi] & 1) C[ci][i] = _mm256_and_si256(a, bv);
                    if (cst.kind[gi] & 2) C[ci][j] = _mm256_or_si256(a, bv);
                }
            }
            for (int pi = 0; pi < 4; pi++) {
                Vec256 B[11];
                int ci = br_insts[pi].first, pbase = br_insts[pi].second;
                for (int r = 0; r < 6; r++) B[r] = C[ci][c20_ow[r]];
                for (int k = 0; k < 5; k++) B[6 + k] = pb.wires[(size_t)b * 40 + pbase + k];
                for (size_t gi = 0; gi < bst.pruned.size(); gi++) {
                    int i = bst.pruned[gi].i, j = bst.pruned[gi].j;
                    __m256i a = B[i], bv = B[j];
                    if (bst.kind[gi] & 1) B[i] = _mm256_and_si256(a, bv);
                    if (bst.kind[gi] & 2) B[j] = _mm256_or_si256(a, bv);
                }
                __m256i diff = _mm256_and_si256(
                    _mm256_xor_si256(B[br_ow[0]], pb.exp_out[(size_t)b * 4 + pi]),
                    pb.valid_mask[b]
                );
                assert(_mm256_testz_si256(diff, diff));
            }
        }
        printf("[COMPOSE Joint4_5x5] End-to-End Exhaustive AVX2 (%zu states): PASS!\n", all.size());

        // 2) END-TO-END CaDiCaL Tseitin UNSAT for all 4 outputs!
        for (int pi = 0; pi < 4; pi++) {
            const auto& os = jtask.outputs[pi];
            int sz = (int)os.window.size();
            int thresh = sz - os.rank;
            vector<uint8_t> in_win(40, 0);
            for (int w : os.window) in_win[w] = 1;
            vector<vector<int>> win_runs;
            for (const auto& run : jtask.runs) {
                vector<int> sub;
                for (int w : run) if (in_win[w]) sub.push_back(w);
                if (!sub.empty()) win_runs.push_back(std::move(sub));
            }
            int ci = br_insts[pi].first, pbase = br_insts[pi].second;
            int sA = core_pairs[ci].first, sB = core_pairs[ci].second;
            for (int slice = 0; slice < 2; slice++) {
                SatHelper sh;
                vector<int> in_v(40);
                for (int w = 0; w < 40; w++) in_v[w] = sh.new_var();
                for (const auto& run : jtask.runs)
                    for (size_t k = 0; k + 1 < run.size(); k++) sh.cl(-in_v[run[k]], in_v[run[k + 1]]);
                auto enc_pair = [&](int si) {
                    vector<int> v(10);
                    for (int w = 0; w < 10; w++) v[w] = in_v[pair_in[si][w]];
                    for (auto c : mst.pruned) {
                        int a = v[c.i], b = v[c.j];
                        int lo = sh.new_var(), hi = sh.new_var();
                        sh.cl(-lo, a); sh.cl(-lo, b); sh.cl(-a, -b, lo);
                        sh.cl(-a, hi); sh.cl(-b, hi); sh.cl(-hi, a, b);
                        v[c.i] = lo; v[c.j] = hi;
                    }
                    return v;
                };
                auto vA = enc_pair(sA), vB = enc_pair(sB);
                vector<int> cv(20);
                for (int w = 0; w < 10; w++) { cv[w] = vA[w]; cv[10 + w] = vB[w]; }
                for (size_t gi = 0; gi < cst.pruned.size(); gi++) {
                    int a = cv[cst.pruned[gi].i], b = cv[cst.pruned[gi].j];
                    if (cst.kind[gi] & 1) { int lo = sh.new_var(); sh.cl(-lo, a); sh.cl(-lo, b); sh.cl(-a, -b, lo); cv[cst.pruned[gi].i] = lo; }
                    if (cst.kind[gi] & 2) { int hi = sh.new_var(); sh.cl(-a, hi); sh.cl(-b, hi); sh.cl(-hi, a, b); cv[cst.pruned[gi].j] = hi; }
                }
                vector<int> bv(11);
                for (int r = 0; r < 6; r++) bv[r] = cv[c20_ow[r]];
                for (int k = 0; k < 5; k++) bv[6 + k] = in_v[pbase + k];
                for (size_t gi = 0; gi < bst.pruned.size(); gi++) {
                    int a = bv[bst.pruned[gi].i], b = bv[bst.pruned[gi].j];
                    if (bst.kind[gi] & 1) { int lo = sh.new_var(); sh.cl(-lo, a); sh.cl(-lo, b); sh.cl(-a, -b, lo); bv[bst.pruned[gi].i] = lo; }
                    if (bst.kind[gi] & 2) { int hi = sh.new_var(); sh.cl(-a, hi); sh.cl(-b, hi); sh.cl(-hi, a, b); bv[bst.pruned[gi].j] = hi; }
                }
                if (slice == 0) { sh.enforce_runs_at_most(win_runs, in_v, thresh - 1, false); sh.cl(bv[br_ow[0]]); }
                else { sh.enforce_runs_at_most(win_runs, in_v, sz - thresh, true); sh.cl(-bv[br_ow[0]]); }
                assert(sh.solver.solve() == 20);
            }
        }
        printf("[COMPOSE Joint4_5x5] End-to-End CaDiCaL Tseitin UNSAT (1679616 states): PASS!\n");

        int tot_L = 3 * mst.L + 2 * cst.L + 4 * bst.L;
        int tot_F = 3 * mst.F + 2 * cst.F + 4 * bst.F;
        int tot_H = 3 * mst.H + 2 * cst.H + 4 * bst.H;
        int tot_ops = 3 * mst.ops + 2 * cst.ops + 4 * bst.ops;
        int tot_D = mst.D + cst.D + bst.D;
        printf("[COMPOSE Joint4_5x5] TOTAL: L=%d (%.2f/px), D=%d (%d+%d+%d), F=%d H=%d ops=%d (%.2f/px)\n",
               tot_L, tot_L / 4.0, tot_D, mst.D, cst.D, bst.D, tot_F, tot_H, tot_ops, tot_ops / 4.0);

        ofstream out(out_path);
        auto dump_ces = [&](const vector<CE>& ces) {
            out << "[";
            for (size_t i = 0; i < ces.size(); i++) { if (i) out << ", "; out << "[" << ces[i].i << "," << ces[i].j << "]"; }
            out << "]";
        };
        auto dump_kinds = [&](const vector<uint8_t>& ks) {
            out << "[";
            for (size_t i = 0; i < ks.size(); i++) { if (i) out << ","; out << (ks[i] == 3 ? "\"F\"" : (ks[i] == 1 ? "\"min\"" : "\"max\"")); }
            out << "]";
        };
        auto dump_ints = [&](const vector<int>& vs) {
            out << "[";
            for (size_t i = 0; i < vs.size(); i++) { if (i) out << ","; out << vs[i]; }
            out << "]";
        };
        out << "{\n";
        out << "  \"task\": \"Joint4_5x5\",\n";
        out << "  \"family\": \"joint2d\",\n";
        out << "  \"architecture\": \"hierarchical_shared_core_fork_dag\",\n";
        out << "  \"N\": 40,\n";
        out << "  \"num_outputs\": 4,\n";
        out << "  \"total_L\": " << tot_L << ",\n";
        out << "  \"L_per_pixel\": " << (tot_L / 4.0) << ",\n";
        out << "  \"D\": " << tot_D << ",\n";
        out << "  \"total_full_ces\": " << tot_F << ",\n";
        out << "  \"total_half_ces\": " << tot_H << ",\n";
        out << "  \"total_ops_2F_plus_H\": " << tot_ops << ",\n";
        out << "  \"ops_per_pixel\": " << (tot_ops / 4.0) << ",\n";
        out << "  \"verified_states\": 1679616,\n";
        out << "  \"proof_method\": \"exhaustive_swar+cadical_unsat\",\n";
        out << "  \"pair_stage\": {\n";
        out << "    \"N\": 10, \"L\": " << mst.L << ", \"D\": " << mst.D << ", \"ops\": " << mst.ops << ",\n";
        out << "    \"instances\": [";
        for (int si = 0; si < 3; si++) { if (si) out << ", "; dump_ints(pair_in[si]); }
        out << "],\n";
        out << "    \"nw\": "; dump_ces(mst.pruned); out << ",\n";
        out << "    \"op_kinds\": "; dump_kinds(mst.kind); out << "\n";
        out << "  },\n";
        out << "  \"core_stage\": {\n";
        out << "    \"N\": 20, \"L\": " << cst.L << ", \"D\": " << cst.D << ", \"ops\": " << cst.ops << ",\n";
        out << "    \"output_wires\": "; dump_ints(c20_ow); out << ",\n";
        out << "    \"pair_inputs\": [[0,1], [1,2]],\n";
        out << "    \"nw\": "; dump_ces(cst.pruned); out << ",\n";
        out << "    \"op_kinds\": "; dump_kinds(cst.kind); out << "\n";
        out << "  },\n";
        out << "  \"branch_stage\": {\n";
        out << "    \"N\": 11, \"L\": " << bst.L << ", \"D\": " << bst.D << ", \"ops\": " << bst.ops << ",\n";
        out << "    \"output_wire\": " << br_ow[0] << ",\n";
        out << "    \"instances\": [\n";
        for (int pi = 0; pi < 4; pi++) {
            vector<int> pv(5); iota(pv.begin(), pv.end(), br_insts[pi].second);
            out << "      {\"core_idx\": " << br_insts[pi].first << ", \"private_wires\": ";
            dump_ints(pv);
            out << "}" << (pi + 1 < 4 ? ",\n" : "\n");
        }
        out << "    ],\n";
        out << "    \"nw\": "; dump_ces(bst.pruned); out << ",\n";
        out << "    \"op_kinds\": "; dump_kinds(bst.kind); out << "\n";
        out << "  }\n";
        out << "}\n";
        out.close();
        return 0;
    }

    if (cmd == "verify") {
        string tname = argv[2];
        string jpath = argv[3];
        auto task = WindowTask::make(tname);
        auto [nw, ow] = load_window_json(jpath);
        auto st = analyze_and_prune(task.n, nw, ow, task.sort_all);
        if (task.total_states <= 2500000) {
            auto all = task.enum_all_states();
            auto full_pb = pack_states_avx2(task, all);
            int err = eval_batch_avx2(full_pb, nw, ow);
            bool hok = verify_pruned_half_ce_exhaustive(task, nw, ow, full_pb);
            if (err != 0 || !hok) {
                fprintf(stderr, "VERIFY FAIL (exhaustive): %s err=%d hok=%d\n", jpath.c_str(), err, hok);
                return 1;
            }
        }
        bool sok = verify_cadical_exact(task, nw, ow);
        if (!sok) {
            fprintf(stderr, "VERIFY FAIL (CaDiCaL): %s\n", jpath.c_str());
            return 1;
        }
        printf("VERIFIED %s (%s): N=%d L=%d D=%d F=%d H=%d ops=%d\n",
               jpath.c_str(), tname.c_str(), task.n, st.L, st.D, st.F, st.H, st.ops);
        return 0;
    }

    print_usage();
    return 1;
}
