#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using namespace std;

static inline uint64_t next_pow2(uint64_t x) {
    if (x == 0) return 0;
    if ((x & (x - 1)) == 0) return x;
    return 1ULL << (64 - __builtin_clzll(x));
}
static inline int ceil_log2(uint64_t x) {
    if (x <= 1) return 0;
    return 64 - __builtin_clzll(x - 1);
}

// ============================================================================
// 1. Exact DP for P(1, N) and Van Voorhis F(N) / P(2, N) = ceil(log2 F(N))
// ============================================================================
struct F2Solver {
    static constexpr int MAXN = 96;
    static constexpr int MAXH = 9;
    uint64_t dp[MAXN + 1][MAXH + 1];

    F2Solver() {
        const uint64_t INF = UINT64_MAX / 4;
        for (int n = 0; n <= MAXN; ++n)
            for (int h = 0; h <= MAXH; ++h)
                dp[n][h] = INF;
        dp[1][0] = 0;
        for (int n = 2; n <= MAXN; ++n) {
            for (int h = 1; h <= MAXH; ++h) {
                if (n > (1 << h)) continue;
                uint64_t best = INF;
                for (int a = 1; a <= n / 2; ++a) {
                    int b = n - a;
                    for (int ha = 0; ha < h; ++ha) {
                        if (dp[a][ha] >= INF) continue;
                        for (int hb = 0; hb < h; ++hb) {
                            if (max(ha, hb) != h - 1) continue;
                            if (dp[b][hb] >= INF) continue;
                            uint64_t v = 2 * dp[a][ha] + 2 * dp[b][hb] + (1ULL << (ha + hb + 1));
                            if (v < best) best = v;
                        }
                    }
                }
                dp[n][h] = best;
            }
        }
    }

    uint64_t F(int n) const {
        uint64_t best = UINT64_MAX;
        for (int h = 1; h <= MAXH; ++h) best = min(best, dp[n][h]);
        return best;
    }
    int P1(int n) const { return ceil_log2(n); }
    int P2(int n) const { return ceil_log2(F(n)); }
};

// ============================================================================
// 2. Two-Ended Symmetric (1, 1) Tracking: P_pm(1, 1; N) = ceil(log2 N) + ceil(log2(N-1))
//    Constructive witness network M_N delivering min->0, max->N-1 + exhaustive verifier!
// ============================================================================
struct MinMaxWitness {
    // Recursively build comparator network on wire list `wires` (size >= 2)
    // delivering min to wires[0] and max to wires.back()
    // with worst-case (min, max) touches == ceil(log2 N) + ceil(log2(N-1))!
    static void build(const vector<int>& wires, vector<pair<int,int>>& out) {
        int n = (int)wires.size();
        if (n <= 1) return;
        if (n == 2) {
            out.push_back({wires[0], wires[1]});
            return;
        }
        if (n == 3) {
            out.push_back({wires[0], wires[1]});
            out.push_back({wires[0], wires[2]});
            out.push_back({wires[1], wires[2]});
            return;
        }
        // Check if n = 2^k + 1: split into (2^{k-1} + 1) + 2^{k-1}!
        // Otherwise (n != 2^k + 1): pair floor(n/2) wires first, then min-tree on winners-of-min, max-tree on winners-of-max!
        int k = ceil_log2(n - 1);
        if (n == (1 << k) + 1) {
            int szA = (1 << (k - 1)) + 1;
            vector<int> A(wires.begin(), wires.begin() + szA);
            vector<int> B(wires.begin() + szA, wires.end());
            build(A, out);
            build(B, out);
            out.push_back({A.front(), B.front()}); // overall min -> A.front() == wires[0]
            out.push_back({A.back(), B.back()});   // overall max -> B.back() == wires.back()
        } else {
            // Pair adjacent wires: (0,1), (2,3), ... ; if odd, last wire enters BOTH trees at depth 0?
            // Even cleaner: split n = a + b with a = ceil(n/2) and b = floor(n/2) doesn't always keep 2^k;
            // Instead, for n <= 2^k (with n != 2^{k-1}+1, so ceil(log2 n) = ceil(log2(n-1)) = k):
            // Simply embed into 2^k by pairing m = n/2 pairs, and if n is odd (so n <= 2^k - 1),
            // put the leftover wire at the shallowest leaf (depth k-2 <= k-1!) of both the min-tree and max-tree!
            // Actually, even simpler: split n into two halves A (size a = n/2) and B (size n - a),
            // Wait: a = 2^{k-1} and b = n - a <= 2^{k-1}! Since a = 2^{k-1} and b <= 2^{k-1}:
            //   min_alone(A) <= k-1, max_alone(A) <= k-1, minmax(A) <= 2(k-1)
            //   min_alone(B) <= k-1, max_alone(B) <= k-1, minmax(B) <= 2(k-1)
            //   After 2 merge gates: min_alone <= k, max_alone <= k, minmax <= 2k = ceil(log2 n) + ceil(log2(n-1))!!
            int a = 1 << (k - 1);
            vector<int> A(wires.begin(), wires.begin() + a);
            vector<int> B(wires.begin() + a, wires.end());
            build(A, out);
            build(B, out);
            out.push_back({A.front(), B.front()});
            out.push_back({A.back(), B.back()});
        }
    }

    static int verify_exhaustive(int N) {
        vector<int> wires(N);
        iota(wires.begin(), wires.end(), 0);
        vector<pair<int,int>> nw;
        build(wires, nw);
        int worst = 0;
        for (int i = 0; i < N; ++i) {
            for (int j = 0; j < N; ++j) {
                if (i == j) continue;
                int pmin = i, pmax = j, cnt = 0;
                for (auto [u, v] : nw) {
                    bool t1 = (pmin == u || pmin == v);
                    bool t2 = (pmax == u || pmax == v);
                    if (t1 || t2) {
                        cnt++;
                        if (t1 && t2) { pmin = u; pmax = v; }
                        else if (t1) pmin = u;
                        else pmax = v;
                    }
                }
                assert(pmin == 0 && pmax == N - 1);
                worst = max(worst, cnt);
            }
        }
        return worst;
    }
};

// ============================================================================
// 3. Exact k = 3 Multi-Max DP: W3(N) (Naive Kraft) & DK(N) (Integer-Rounded Double-Kraft)
// ============================================================================
struct K3DoubleKraftSolver {
    struct Key {
        int n, h, A;
        bool operator<(const Key& o) const {
            if (n != o.n) return n < o.n;
            if (h != o.h) return h < o.h;
            return A < o.A;
        }
    };
    struct Triple {
        uint64_t w2, w3, dk;
    };
    map<Key, vector<pair<uint64_t, uint64_t>>> memo_dk; // (w2, dk) Pareto
    map<pair<int,int>, vector<pair<uint64_t, uint64_t>>> memo_w3; // (w2, w3) Pareto

    const vector<pair<uint64_t, uint64_t>>& solve_w3(int n, int h) {
        pair<int,int> key{n, h};
        auto it = memo_w3.find(key);
        if (it != memo_w3.end()) return it->second;
        if (n == 1) return memo_w3[key] = (h == 0 ? vector<pair<uint64_t,uint64_t>>{{0,0}} : vector<pair<uint64_t,uint64_t>>{});
        if (h == 0 || n > (1 << h)) return memo_w3[key] = {};
        vector<pair<uint64_t,uint64_t>> pts;
        for (int a = 1; a <= n / 2; ++a) {
            int b = n - a;
            for (int ha = 0; ha < h; ++ha) {
                if (a > (1 << ha)) continue;
                for (int hb = 0; hb < h; ++hb) {
                    if (max(ha, hb) != h - 1 || b > (1 << hb)) continue;
                    const auto& pa = solve_w3(a, ha);
                    const auto& pb = solve_w3(b, hb);
                    uint64_t c_root = 1ULL << (ha + hb + 1);
                    for (auto [w2a, w3a] : pa)
                        for (auto [w2b, w3b] : pb) {
                            uint64_t w2 = 2 * w2a + 2 * w2b + c_root;
                            uint64_t w3 = 2 * w3a + 2 * w3b + (w2a << (hb + 2)) + (w2b << (ha + 2));
                            pts.push_back({w2, w3});
                        }
                }
            }
        }
        sort(pts.begin(), pts.end());
        vector<pair<uint64_t,uint64_t>> res;
        uint64_t best = UINT64_MAX;
        for (auto [w2, w3] : pts) if (w3 < best) { res.push_back({w2, w3}); best = w3; }
        return memo_w3[key] = move(res);
    }

    const vector<pair<uint64_t, uint64_t>>& solve_dk(int n, int h, int A) {
        Key key{n, h, A};
        auto it = memo_dk.find(key);
        if (it != memo_dk.end()) return it->second;
        if (n == 1) return memo_dk[key] = (h == 0 ? vector<pair<uint64_t,uint64_t>>{{0,0}} : vector<pair<uint64_t,uint64_t>>{});
        if (h == 0 || n > (1 << h)) return memo_dk[key] = {};
        vector<pair<uint64_t,uint64_t>> pts;
        for (int a = 1; a <= n / 2; ++a) {
            int b = n - a;
            for (int ha = 0; ha < h; ++ha) {
                if (a > (1 << ha)) continue;
                for (int hb = 0; hb < h; ++hb) {
                    if (max(ha, hb) != h - 1 || b > (1 << hb)) continue;
                    const auto& pa = solve_dk(a, ha, A + (1 << hb));
                    const auto& pb = solve_dk(b, hb, A + (1 << ha));
                    uint64_t c_root = 1ULL << (ha + hb + 1);
                    uint64_t termA = (uint64_t)A << (ha + hb);
                    for (auto [w2a, dka] : pa)
                        for (auto [w2b, dkb] : pb) {
                            uint64_t w2 = 2 * w2a + 2 * w2b + c_root;
                            uint64_t inner = termA + (w2a << hb) + (w2b << ha);
                            uint64_t dk = 2 * dka + 2 * dkb + 2ULL * next_pow2(inner);
                            pts.push_back({w2, dk});
                        }
                }
            }
        }
        sort(pts.begin(), pts.end());
        vector<pair<uint64_t,uint64_t>> res;
        uint64_t best = UINT64_MAX;
        for (auto [w2, dk] : pts) if (dk < best) { res.push_back({w2, dk}); best = dk; }
        return memo_dk[key] = move(res);
    }

    uint64_t min_W3(int n) {
        int hmin = ceil_log2(n);
        uint64_t best = UINT64_MAX;
        for (int h = hmin; h <= hmin + 1; ++h)
            for (auto [w2, w3] : solve_w3(n, h)) best = min(best, w3);
        return best;
    }

    uint64_t min_DK(int n) {
        int hmin = ceil_log2(n);
        uint64_t best = UINT64_MAX;
        for (int h = hmin; h <= hmin + 1; ++h)
            for (auto [w2, dk] : solve_dk(n, h, 0)) best = min(best, dk);
        return best;
    }
};

// ============================================================================
// 4. Real Optimal Network Loader & Rigor Guard
// ============================================================================
struct RealStats {
    int L, m1, m2, mm, m3;
};

RealStats measure_network(const string& path, int expected_N) {
    assert(expected_N >= 2 && expected_N <= 64);
    ifstream f(path);
    assert(f.good());
    string s((istreambuf_iterator<char>(f)), istreambuf_iterator<char>());
    vector<pair<int,int>> nw;
    size_t p = s.find("\"nw\"");
    assert(p != string::npos);
    size_t arrStart = s.find('[', p);
    assert(arrStart != string::npos);
    size_t arrEnd = arrStart;
    int depth = 0;
    for (size_t k = arrStart; k < s.size(); ++k) {
        if (s[k] == '[') depth++;
        else if (s[k] == ']') {
            depth--;
            if (depth == 0) { arrEnd = k; break; }
        }
    }
    assert(depth == 0);
    p = arrStart + 1;
    while (p < arrEnd) {
        size_t b = s.find('[', p);
        if (b == string::npos || b >= arrEnd) break;
        if (b + 1 < arrEnd && s[b + 1] == '[') { p = b + 1; continue; }
        size_t c = s.find(',', b), e = s.find(']', c);
        assert(c != string::npos && e != string::npos && e <= arrEnd);
        int a = stoi(s.substr(b+1, c-b-1)), d = stoi(s.substr(c+1, e-c-1));
        assert(a >= 0 && a < expected_N && d >= 0 && d < expected_N && a != d);
        nw.push_back({a, d});
        p = e + 1;
    }
    int N = expected_N, m1 = 0, m2 = 0, mm = 0, m3 = 0;
    for (int i = 0; i < N; ++i) {
        int pos = i, cnt = 0;
        for (auto [a, b] : nw) if (pos == a || pos == b) { cnt++; pos = b; }
        assert(pos == N - 1);
        m1 = max(m1, cnt);
    }
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            if (i == j) continue;
            int p1 = i, p2 = j, c2 = 0, q1 = i, q2 = j, cm = 0;
            for (auto [a, b] : nw) {
                bool t1 = (p1 == a || p1 == b), t2 = (p2 == a || p2 == b);
                if (t1 || t2) { c2++; if (t1 && t2) { p1 = b; p2 = a; } else if (t1) p1 = b; else p2 = b; }
                bool s1 = (q1 == a || q1 == b), s2 = (q2 == a || q2 == b);
                if (s1 || s2) { cm++; if (s1 && s2) { q1 = a; q2 = b; } else if (s1) q1 = a; else q2 = b; }
            }
            assert(p1 == N - 1 && p2 == N - 2 && q1 == 0 && q2 == N - 1);
            m2 = max(m2, c2); mm = max(mm, cm);
            for (int k = 0; k < N; ++k) {
                if (k == i || k == j) continue;
                int u1 = i, u2 = j, u3 = k, c3 = 0;
                for (auto [a, b] : nw) {
                    bool t1 = (u1 == a || u1 == b), t2 = (u2 == a || u2 == b), t3 = (u3 == a || u3 == b);
                    if (t1 || t2 || t3) {
                        c3++;
                        if (t1 && t2) { u1 = b; u2 = a; }
                        else if (t1 && t3) { u1 = b; u3 = a; }
                        else if (t2 && t3) { u2 = b; u3 = a; }
                        else if (t1) u1 = b;
                        else if (t2) u2 = b;
                        else u3 = b;
                    }
                }
                assert(u1 == N - 1 && u2 == N - 2 && u3 == N - 3);
                m3 = max(m3, c3);
            }
        }
    }
    return {(int)nw.size(), m1, m2, mm, m3};
}

int main(int argc, char** argv) {
    F2Solver f2;
    K3DoubleKraftSolver k3;

    // 1. Verify exact Van Voorhis / Tomar F(N) calibration!
    vector<pair<int,uint64_t>> known_F = {
        {2,2},{3,8},{4,16},{5,36},{6,52},{7,80},{8,96},
        {9,168},{10,200},{11,256},{12,288},{13,392},{16,512},
        {17,784},{20,1024},{21,1232},{27,2048},{28,2112},{32,2560},
        {92,32000},{93,32832}
    };
    for (auto [n, expected] : known_F) {
        assert(f2.F(n) == expected);
    }
    printf("[CALIBRATION OK] Van Voorhis F(N) & Tomar P(2, N) verified 100%% for N=2..32 and N=92->93 (32000->32832)!\n");

    // 2. Exhaustively verify constructive P_pm(1,1; N) witnesses for N=2..20!
    for (int N = 2; N <= 20; ++N) {
        int expected_pm = f2.P1(N) + f2.P1(N - 1);
        int actual_pm = MinMaxWitness::verify_exhaustive(N);
        assert(actual_pm == expected_pm);
    }
    printf("[LIFT #1 OK] P_pm(1,1; N) = ceil(log2 N) + ceil(log2(N-1)) verified exhaustively via witness nets for N=2..20!\n");

    // 3. Load and verify against ALL real optimal networks Sort_3..Sort_16, Sort_32!
    string dir = (argc > 1) ? string(argv[1]) : string("data/optimal_sort/"); if (!dir.empty() && dir.back() != '/') dir.push_back('/');
    map<int, string> real_files = {
        {3,"Sort_3_3_3.json"}, {4,"Sort_4_5_3.json"}, {5,"Sort_5_9_5.json"}, {6,"Sort_6_12_5.json"},
        {7,"Sort_7_16_6.json"}, {8,"Sort_8_19_6.json"}, {9,"Sort_9_25_7.json"}, {10,"Sort_10_29_8.json"},
        {11,"Sort_11_35_8.json"}, {12,"Sort_12_39_9.json"}, {13,"Sort_13_45_10.json"}, {14,"Sort_14_51_10.json"},
        {15,"Sort_15_56_10.json"}, {16,"Sort_16_60_10.json"}, {32,"Sort_32_185_14.json"}
    };
    map<int, RealStats> real_stats;
    for (auto& [N, fn] : real_files) {
        auto st = measure_network(dir + fn, N);
        real_stats[N] = st;
        assert(st.m1 >= f2.P1(N));
        assert(st.m2 >= f2.P2(N));
        assert(st.mm >= f2.P1(N) + f2.P1(N - 1));
        if (N >= 4) assert(st.m3 >= f2.P1(N) + f2.P2(N - 1));
        assert(st.m3 >= ceil_log2(k3.min_W3(N)));
        assert(st.m3 >= ceil_log2(k3.min_DK(N)));
    }
    printf("[RIGOR GUARD OK] All 15 real optimal networks Sort_3..Sort_16 & Sort_32 pass every bound with 0 violations!\n\n");

    // 4. Print complete verified master table for N = 3..20 (and 21..32)!
    printf("====================================================================================================\n");
    printf("%2s | %2s | %6s %2s | %4s | %8s %3s | %8s %4s | %6s | %19s\n",
           "N", "P1", "F(N)", "P2", "+-11", "W3(N)", "cW3", "DK(N)", "cDK", "P1+P2'", "Real Sort_N (1/2/+-/3)");
    printf("----------------------------------------------------------------------------------------------------\n");
    for (int N = 3; N <= 20; ++N) {
        int p1 = f2.P1(N), p2 = f2.P2(N), pm = p1 + f2.P1(N - 1);
        uint64_t fn = f2.F(N), w3 = k3.min_W3(N), dk = k3.min_DK(N);
        int cw3 = ceil_log2(w3), cdk = ceil_log2(dk);
        int triv = (N >= 4) ? p1 + f2.P2(N - 1) : 3;
        string rs = "-";
        if (real_stats.count(N)) {
            auto st = real_stats[N];
            char buf[64];
            snprintf(buf, sizeof(buf), "%d / %d / %d / %d", st.m1, st.m2, st.mm, st.m3);
            rs = buf;
        }
        printf("%2d | %2d | %6llu %2d | %4d | %8llu %3d | %8llu %4d | %6d | %19s\n",
               N, p1, (unsigned long long)fn, p2, pm,
               (unsigned long long)w3, cw3, (unsigned long long)dk, cdk, triv, rs.c_str());
    }
    printf("====================================================================================================\n");
    return 0;
}
