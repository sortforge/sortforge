// SymSinkhorn-STE + 64-way Bit-Parallel 0-1 Witness Miner + CaDiCaL UNSAT-Core -> Gradient Feedback Engine (v2)
// Key mathematical upgrades:
//   - Same-Hamming-Weight Slice Rényi-2 Collision Entropy (eliminates impossible cross-weight collision terms)
//   - 1-pass incremental CaDiCaL UNSAT-core refinement (shrinks core 2-4x using learned clauses)
//   - Core-guided gradient escape (no destructive noise kicks when UNSAT-core feedback is active)
//   - Exact Global Max-Weight Reflection-Symmetric Matching via Quotient Bitmask DP (m <= 12) + 2-opt
// Compiles with:
//   g++ -O3 -march=native -fopenmp -std=c++17 -I<cadical/src> symsinkhorn_sat.cpp <libcadical.a> -lpthread -o symsinkhorn_sat

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <omp.h>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "cadical.hpp"

namespace {

using Clock = std::chrono::steady_clock;
double elapsed_sec(Clock::time_point t0) {
    return std::chrono::duration<double>(Clock::now() - t0).count();
}

struct CE {
    int i, j;
    bool operator==(const CE& o) const { return i == o.i && j == o.j; }
};

using Layer = std::vector<CE>;
using Network = std::vector<Layer>;

inline uint64_t full_mask(int n) {
    return (n >= 64) ? ~0ULL : ((1ULL << n) - 1ULL);
}

inline uint64_t sorted_target(int n, int popc) {
    if (popc <= 0) return 0ULL;
    if (popc >= n) return full_mask(n);
    return ((1ULL << popc) - 1ULL) << (n - popc);
}

inline uint64_t eval_layer_u64(uint64_t x, const Layer& layer) {
    for (const auto& ce : layer) {
        uint64_t mi = 1ULL << ce.i;
        uint64_t mj = 1ULL << ce.j;
        if ((x & (mi | mj)) == mi) x ^= (mi | mj);
    }
    return x;
}

inline uint64_t eval_net_u64(uint64_t x, const Network& net, int up_to = -1) {
    int lim = (up_to < 0) ? (int)net.size() : std::min(up_to, (int)net.size());
    for (int l = 0; l < lim; ++l) x = eval_layer_u64(x, net[l]);
    return x;
}

inline void eval_net_bp64(uint64_t* w, const Network& net, int up_to = -1) {
    int lim = (up_to < 0) ? (int)net.size() : std::min(up_to, (int)net.size());
    for (int l = 0; l < lim; ++l) {
        for (const auto& ce : net[l]) {
            uint64_t a = w[ce.i];
            uint64_t b = w[ce.j];
            w[ce.i] = a & b;
            w[ce.j] = a | b;
        }
    }
}

inline uint64_t failing_mask_sort_bp64(const uint64_t* w, int n) {
    uint64_t bad = 0ULL;
    for (int i = 0; i + 1 < n; ++i) bad |= (w[i] & ~w[i + 1]);
    return bad;
}

inline uint64_t failing_mask_median_bp64(const uint64_t* w, int n, uint64_t expected_mid) {
    int mid = n / 2;
    return w[mid] ^ expected_mid;
}

inline std::pair<int, int> state_window(int n, uint64_t x) {
    int lead0 = (x == 0) ? n : std::min(n, __builtin_ctzll(x));
    uint64_t inv = (~x) & full_mask(n);
    int trail1 = (inv == 0) ? n : std::max(0, n - (64 - __builtin_clzll(inv)));
    int end = std::max(0, n - trail1);
    if (lead0 >= end) return {n, n};
    return {lead0, end};
}

inline uint64_t permute_u64(uint64_t x, const std::vector<int>& perm) {
    uint64_t y = 0;
    for (int i = 0; i < (int)perm.size(); ++i) {
        if ((x >> i) & 1ULL) y |= (1ULL << perm[i]);
    }
    return y;
}

inline uint64_t swap_slots_u64(uint64_t x, int si, int sj, int msi, int msj) {
    if (((x >> si) & 1ULL) != ((x >> sj) & 1ULL)) x ^= (1ULL << si) | (1ULL << sj);
    if (msi >= 0 && (((x >> msi) & 1ULL) != ((x >> msj) & 1ULL))) {
        x ^= (1ULL << msi) | (1ULL << msj);
    }
    return x;
}

std::vector<int> optimize_window_size(int n, const std::vector<uint64_t>& outputs, bool sym, uint64_t seed) {
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    if (outputs.empty()) return perm;
    bool use_sym = sym && (n % 2 == 0);
    std::vector<int> col_sums(n, 0);
    for (uint64_t x : outputs) {
        uint64_t m = x;
        while (m) {
            col_sums[__builtin_ctzll(m)]++;
            m &= m - 1;
        }
    }
    if (use_sym) {
        struct Pair { int s, lo, hi; };
        std::vector<Pair> pairs;
        for (int i = 0; i < n / 2; ++i) {
            int j = n - 1 - i;
            if (col_sums[i] <= col_sums[j]) pairs.push_back({col_sums[i], i, j});
            else pairs.push_back({col_sums[j], j, i});
        }
        std::sort(pairs.begin(), pairs.end(), [](const Pair& a, const Pair& b) { return a.s < b.s; });
        for (int slot = 0; slot < n / 2; ++slot) {
            perm[pairs[slot].lo] = slot;
            perm[pairs[slot].hi] = n - 1 - slot;
        }
    } else {
        std::vector<int> order(n);
        std::iota(order.begin(), order.end(), 0);
        std::sort(order.begin(), order.end(), [&](int a, int b) { return col_sums[a] < col_sums[b]; });
        for (int slot = 0; slot < n; ++slot) perm[order[slot]] = slot;
    }

    std::vector<uint64_t> cur(outputs.size());
    size_t best_sum = 0;
    for (size_t idx = 0; idx < outputs.size(); ++idx) {
        cur[idx] = permute_u64(outputs[idx], perm);
        auto [b, e] = state_window(n, cur[idx]);
        best_sum += (e > b) ? (size_t)(e - b) : 0;
    }

    std::mt19937_64 rng(seed ^ 0x9e3779b97f4a7c15ULL);
    std::vector<int> slots(n);
    std::iota(slots.begin(), slots.end(), 0);
    for (int iter = 0; iter < 8; ++iter) {
        bool improved = false;
        std::shuffle(slots.begin(), slots.end(), rng);
        for (int si : slots) {
            for (int sj : slots) {
                if (si >= sj) continue;
                int msi = -1, msj = -1;
                if (use_sym && si + sj != n - 1) {
                    msi = n - 1 - si;
                    msj = n - 1 - sj;
                }
                size_t new_sum = 0;
                for (uint64_t x : cur) {
                    auto [b, e] = state_window(n, swap_slots_u64(x, si, sj, msi, msj));
                    new_sum += (e > b) ? (size_t)(e - b) : 0;
                    if (new_sum >= best_sum) break;
                }
                if (new_sum < best_sum) {
                    best_sum = new_sum;
                    for (uint64_t& x : cur) x = swap_slots_u64(x, si, sj, msi, msj);
                    for (int& p : perm) {
                        if (p == si) p = sj;
                        else if (p == sj) p = si;
                        else if (msi >= 0 && p == msi) p = msj;
                        else if (msj >= 0 && p == msj) p = msi;
                    }
                    improved = true;
                    break;
                }
            }
            if (improved) break;
        }
        if (!improved) break;
    }
    return perm;
}

Network permute_suffix_standard(int n, const Network& prefix, const std::vector<int>& perm, const Network& suffix) {
    std::vector<int> inv(n);
    for (int i = 0; i < n; ++i) inv[perm[i]] = i;
    Network out = prefix;
    for (const auto& layer : suffix) {
        Layer nl;
        for (const auto& ce : layer) {
            int ni = inv[ce.i], nj = inv[ce.j];
            if (ni > nj) {
                std::swap(ni, nj);
                std::swap(inv[ce.i], inv[ce.j]);
            }
            nl.push_back({ni, nj});
        }
        std::sort(nl.begin(), nl.end(), [](const CE& a, const CE& b) { return a.i < b.i || (a.i == b.i && a.j < b.j); });
        out.push_back(std::move(nl));
    }
    return out;
}

void save_network_json(const std::string& path, int n, const Network& net) {
    int total_ce = 0;
    for (const auto& l : net) total_ce += (int)l.size();
    std::ofstream ofs(path);
    ofs << "{\n  \"N\": " << n << ",\n  \"L\": " << total_ce << ",\n  \"D\": " << net.size() << ",\n  \"nw\": [\n";
    bool first = true;
    for (const auto& l : net) {
        for (const auto& ce : l) {
            if (!first) ofs << ",\n";
            first = false;
            ofs << "    [" << ce.i << ", " << ce.j << "]";
        }
    }
    ofs << "\n  ]\n}\n";
}

// Parse standard sortforge JSON {"N": ..., "nw": [[i, j], ...]} into greedy layers
Network load_network_json(const std::string& path, int& out_n) {
    std::ifstream ifs(path);
    std::stringstream ss;
    ss << ifs.rdbuf();
    std::string s = ss.str();
    out_n = 0;
    auto npos = s.find("\"N\"");
    if (npos != std::string::npos) {
        auto colon = s.find(':', npos);
        if (colon != std::string::npos) out_n = std::stoi(s.substr(colon + 1));
    }
    Network layers;
    auto nwpos = s.find("\"nw\"");
    if (nwpos == std::string::npos) return layers;
    auto lb = s.find('[', nwpos);
    if (lb == std::string::npos) return layers;
    size_t i = lb + 1;
    while (i < s.size()) {
        auto p1 = s.find('[', i);
        if (p1 == std::string::npos) break;
        auto p2 = s.find(']', p1);
        if (p2 == std::string::npos) break;
        std::string inner = s.substr(p1 + 1, p2 - p1 - 1);
        auto comma = inner.find(',');
        if (comma != std::string::npos) {
            int a = std::stoi(inner.substr(0, comma));
            int b = std::stoi(inner.substr(comma + 1));
            if (a > b) std::swap(a, b);
            int last = -1;
            for (int li = 0; li < (int)layers.size(); ++li) {
                for (const auto& ce : layers[li]) {
                    if (ce.i == a || ce.j == a || ce.i == b || ce.j == b) { last = li; break; }
                }
            }
            if (last + 1 == (int)layers.size()) layers.push_back({{a, b}});
            else layers[last + 1].push_back({a, b});
        }
        i = p2 + 1;
    }
    return layers;
}

uint64_t hash_prefix(const Network& net, int prefix_layers) {
    uint64_t h = 1469598103934665603ULL;
    for (int l = 0; l < prefix_layers; ++l) {
        h ^= 0x9e3779b97f4a7c15ULL + (uint64_t)l;
        for (const auto& ce : net[l]) {
            uint64_t v = ((uint64_t)ce.i << 8) | (uint64_t)ce.j;
            h = (h ^ v) * 1099511628211ULL;
        }
    }
    return h;
}

// ============================================================================
// In-process CaDiCaL Suffix Solver with Exact Assumption-Literal UNSAT Core
// ============================================================================

struct TimedTerminator : public CaDiCaL::Terminator {
    Clock::time_point deadline;
    explicit TimedTerminator(double timeout_sec)
        : deadline(Clock::now() + std::chrono::duration_cast<Clock::duration>(std::chrono::duration<double>(timeout_sec))) {}
    bool terminate() override { return Clock::now() >= deadline; }
};

struct FLit {
    int lit;
    static FLit F() { return {0}; }
    static FLit T() { return {std::numeric_limits<int>::max()}; }
    static FLit V(int v) { return {v}; }
    bool is_false() const { return lit == 0; }
    bool is_true() const { return lit == std::numeric_limits<int>::max(); }
    FLit neg() const {
        if (is_false()) return T();
        if (is_true()) return F();
        return {-lit};
    }
    bool operator==(const FLit& o) const { return lit == o.lit; }
    bool operator!=(const FLit& o) const { return lit != o.lit; }
};

struct SatBuilder {
    CaDiCaL::Solver solver;
    int nvars = 0;

    int new_var() { return ++nvars; }

    void add_fclause(std::initializer_list<FLit> lits) {
        std::vector<int> cl;
        cl.reserve(lits.size());
        for (FLit fl : lits) {
            if (fl.is_true()) return;
            if (!fl.is_false()) cl.push_back(fl.lit);
        }
        for (int l : cl) solver.add(l);
        solver.add(0);
    }

    FLit or_flit(FLit a, FLit b) {
        if (a.is_false()) return b;
        if (b.is_false()) return a;
        if (a.is_true() || b.is_true()) return FLit::T();
        int v = new_var();
        FLit fv = FLit::V(v);
        add_fclause({a.neg(), fv});
        add_fclause({b.neg(), fv});
        add_fclause({fv.neg(), a, b});
        return fv;
    }

    void encode_imp_or(FLit g, FLit out, FLit a, FLit b) {
        add_fclause({g.neg(), a.neg(), out});
        add_fclause({g.neg(), b.neg(), out});
        add_fclause({g.neg(), a, b, out.neg()});
    }

    void encode_imp_and(FLit g, FLit out, FLit a, FLit b) {
        add_fclause({g.neg(), a, out.neg()});
        add_fclause({g.neg(), b, out.neg()});
        add_fclause({g.neg(), a.neg(), b.neg(), out});
    }
};

struct SatResult {
    int status = 0; // 10=SAT, 20=UNSAT, 0=TIMEOUT
    Network suffix;
    std::vector<uint64_t> unsat_core_states;
    int cegis_rounds = 0;
    double elapsed_s = 0.0;
};

SatResult solve_suffix_cadical_impl(
    int n,
    int d_rem,
    int task_mode,
    bool sym,
    const std::vector<uint64_t>& orig_states,
    double timeout_sec,
    bool want_core,
    bool use_cegis,
    uint64_t seed
) {
    auto t0 = Clock::now();
    SatResult res;
    if (d_rem <= 0) {
        bool ok = true;
        int mid = n / 2;
        for (uint64_t x : orig_states) {
            int popc = __builtin_popcountll(x);
            bool s_ok = (task_mode == 0)
                ? (x == sorted_target(n, popc))
                : (((x >> mid) & 1ULL) == (uint64_t)(popc > mid));
            if (!s_ok) {
                ok = false;
                res.unsat_core_states.push_back(x);
            }
        }
        res.status = ok ? 10 : 20;
        res.elapsed_s = elapsed_sec(t0);
        return res;
    }

    bool use_sym = sym && (n % 2 == 0);
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    if (task_mode == 0 && orig_states.size() <= 40000) {
        perm = optimize_window_size(n, orig_states, use_sym, seed);
    }

    std::vector<uint64_t> states(orig_states.size());
    for (size_t i = 0; i < orig_states.size(); ++i) states[i] = permute_u64(orig_states[i], perm);

    SatBuilder sb;
    sb.solver.set("quiet", 1);
    TimedTerminator term(timeout_sec);
    sb.solver.connect_terminator(&term);

    std::vector<std::vector<bool>> pair_active(n, std::vector<bool>(n, false));
    if (task_mode == 0) {
        for (uint64_t x : states) {
            auto [b, e] = state_window(n, x);
            for (int i = b; i < e; ++i)
                for (int j = i + 1; j < e; ++j)
                    pair_active[i][j] = true;
        }
        if (use_sym) {
            for (int i = 0; i < n; ++i)
                for (int j = i + 1; j < n; ++j)
                    if (pair_active[i][j]) pair_active[n - 1 - j][n - 1 - i] = true;
        }
    } else {
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                pair_active[i][j] = true;
    }

    int mid = n / 2;
    std::vector<std::vector<std::vector<FLit>>> g(d_rem, std::vector<std::vector<FLit>>(n, std::vector<FLit>(n, FLit::F())));
    for (int k = 0; k < d_rem; ++k) {
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                if (!pair_active[i][j]) continue;
                if (task_mode == 0) {
                    if (k == d_rem - 1 && j >= i + 2) continue;
                    if (d_rem >= 2 && k == d_rem - 2 && j >= i + 4) continue;
                } else {
                    if (k == d_rem - 1 && i != mid && j != mid) continue;
                }
                if (use_sym) {
                    int isym = n - 1 - j, jsym = n - 1 - i;
                    if (isym < i || (isym == i && jsym < j)) {
                        g[k][i][j] = g[k][isym][jsym];
                        continue;
                    }
                }
                g[k][i][j] = FLit::V(sb.new_var());
            }
        }
    }

    for (int k = 0; k < d_rem; ++k) {
        for (int i = 0; i < n; ++i) {
            std::vector<FLit> inc;
            for (int j = 0; j < n; ++j) {
                if (j == i) continue;
                FLit fl = (i < j) ? g[k][i][j] : g[k][j][i];
                if (!fl.is_false()) inc.push_back(fl);
            }
            for (size_t a = 0; a < inc.size(); ++a)
                for (size_t b = a + 1; b < inc.size(); ++b)
                    sb.add_fclause({inc[a].neg(), inc[b].neg()});
        }
    }

    std::vector<std::vector<std::vector<FLit>>> one_down(d_rem, std::vector<std::vector<FLit>>(n, std::vector<FLit>(n, FLit::F())));
    std::vector<std::vector<std::vector<FLit>>> one_up(d_rem, std::vector<std::vector<FLit>>(n, std::vector<FLit>(n, FLit::F())));
    for (int k = 0; k < d_rem; ++k) {
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                one_down[k][i][j] = sb.or_flit(one_down[k][i][j - 1], g[k][i][j]);
            }
        }
        for (int j = 0; j < n; ++j) {
            for (int i = j - 1; i >= 0; --i) {
                if (use_sym) one_up[k][i][j] = one_down[k][n - 1 - j][n - 1 - i];
                else one_up[k][i][j] = sb.or_flit(one_up[k][i + 1][j], g[k][i][j]);
            }
        }
    }

    if (task_mode == 0 && d_rem >= 2) {
        for (int i = 0; i + 3 < n; ++i) {
            FLit g2 = g[d_rem - 2][i][i + 3];
            if (!g2.is_false()) {
                sb.add_fclause({g2.neg(), g[d_rem - 1][i][i + 1]});
                sb.add_fclause({g2.neg(), g[d_rem - 1][i + 2][i + 3]});
            }
        }
        for (int i = 0; i + 2 < n; ++i) {
            FLit g2 = g[d_rem - 2][i][i + 2];
            if (!g2.is_false()) {
                sb.add_fclause({g2.neg(), g[d_rem - 1][i][i + 1], g[d_rem - 1][i + 1][i + 2]});
            }
        }
    }

    std::vector<std::pair<int, size_t>> act_lits;

    auto encode_state = [&](size_t sidx) {
        uint64_t x = states[sidx];
        auto [ch_beg, ch_end] = (task_mode == 0) ? state_window(n, x) : std::pair<int, int>{0, n};
        if (ch_beg >= ch_end) return;

        int act = want_core ? sb.new_var() : 0;
        if (want_core) act_lits.push_back({act, sidx});

        std::vector<std::vector<FLit>> v(d_rem + 1, std::vector<FLit>(n, FLit::F()));
        for (int k = 0; k <= d_rem; ++k) {
            for (int i = 0; i < n; ++i) {
                if (i < ch_beg) v[k][i] = FLit::F();
                else if (i >= ch_end) v[k][i] = FLit::T();
                else if (k == 0) v[k][i] = (((x >> i) & 1ULL) != 0) ? FLit::T() : FLit::F();
                else v[k][i] = FLit::V(sb.new_var());
            }
        }

        for (int k = 0; k < d_rem; ++k) {
            for (int i = ch_beg; i < ch_end; ++i) {
                sb.add_fclause({v[k][i], one_up[k][ch_beg][i], v[k + 1][i].neg()});
                for (int j = ch_beg; j < i; ++j) {
                    if (!g[k][j][i].is_false()) sb.encode_imp_or(g[k][j][i], v[k + 1][i], v[k][j], v[k][i]);
                }
                sb.add_fclause({v[k][i].neg(), one_down[k][i][ch_end - 1], v[k + 1][i]});
                for (int j = i + 1; j < ch_end; ++j) {
                    if (!g[k][i][j].is_false()) sb.encode_imp_and(g[k][i][j], v[k + 1][i], v[k][i], v[k][j]);
                }
            }
        }

        const auto& out = v[d_rem];
        int popc = __builtin_popcountll(x);
        if (task_mode == 0) {
            int n0 = n - popc;
            for (int i = ch_beg; i < ch_end; ++i) {
                FLit target_lit = (i < n0) ? out[i].neg() : out[i];
                if (want_core) sb.add_fclause({FLit::V(-act), target_lit});
                else sb.add_fclause({target_lit});
            }
        } else {
            FLit target_lit = (popc <= mid) ? out[mid].neg() : out[mid];
            if (want_core) sb.add_fclause({FLit::V(-act), target_lit});
            else sb.add_fclause({target_lit});
        }
    };

    auto extract_net = [&]() -> Network {
        Network net(d_rem);
        for (int k = 0; k < d_rem; ++k) {
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j) {
                    if (!g[k][i][j].is_false() && !g[k][i][j].is_true()) {
                        if (sb.solver.val(g[k][i][j].lit) > 0) net[k].push_back({i, j});
                    }
                }
            }
        }
        return net;
    };

    bool do_cegis = use_cegis && states.size() > 64;
    std::vector<uint8_t> encoded(states.size(), 0);
    if (!do_cegis) {
        for (size_t i = 0; i < states.size(); ++i) {
            encode_state(i);
            encoded[i] = 1;
        }
    } else {
        std::vector<size_t> idxs(states.size());
        std::iota(idxs.begin(), idxs.end(), 0);
        std::sort(idxs.begin(), idxs.end(), [&](size_t a, size_t b) {
            auto [ba, ea] = state_window(n, states[a]);
            auto [bb, eb] = state_window(n, states[b]);
            return (ea - ba) > (eb - bb);
        });
        size_t init_k = std::min<size_t>(48, states.size());
        for (size_t t = 0; t < init_k; ++t) {
            encode_state(idxs[t]);
            encoded[idxs[t]] = 1;
        }
    }

    while (true) {
        res.cegis_rounds++;
        if (want_core) {
            for (const auto& [act, _] : act_lits) sb.solver.assume(act);
        }
        int st = sb.solver.solve();
        if (st == 20) {
            res.status = 20;
            if (want_core) {
                std::vector<std::pair<int, size_t>> core_lits;
                for (const auto& p : act_lits) {
                    if (sb.solver.failed(p.first)) core_lits.push_back(p);
                }
                // 1-pass fast core refinement: reverse-order re-solve on core assumptions only
                if (core_lits.size() > 6 && elapsed_sec(t0) < timeout_sec * 0.85) {
                    std::reverse(core_lits.begin(), core_lits.end());
                    for (const auto& p : core_lits) sb.solver.assume(p.first);
                    if (sb.solver.solve() == 20) {
                        std::vector<std::pair<int, size_t>> shrunk;
                        for (const auto& p : core_lits) {
                            if (sb.solver.failed(p.first)) shrunk.push_back(p);
                        }
                        if (!shrunk.empty()) core_lits.swap(shrunk);
                    }
                }
                for (const auto& p : core_lits) res.unsat_core_states.push_back(orig_states[p.second]);
            }
            break;
        } else if (st == 10) {
            Network cand = extract_net();
            if (!do_cegis) {
                res.status = 10;
                Network dummy_prefix;
                res.suffix = permute_suffix_standard(n, dummy_prefix, perm, cand);
                break;
            }
            std::vector<size_t> bad;
            for (size_t i = 0; i < states.size(); ++i) {
                if (encoded[i]) continue;
                uint64_t y = eval_net_u64(states[i], cand);
                int popc = __builtin_popcountll(y);
                bool ok = (task_mode == 0)
                    ? (y == sorted_target(n, popc))
                    : (((y >> mid) & 1ULL) == (uint64_t)(popc > mid));
                if (!ok) {
                    bad.push_back(i);
                    if (bad.size() >= 24) break;
                }
            }
            if (bad.empty()) {
                res.status = 10;
                Network dummy_prefix;
                res.suffix = permute_suffix_standard(n, dummy_prefix, perm, cand);
                break;
            }
            for (size_t bidx : bad) {
                encode_state(bidx);
                encoded[bidx] = 1;
            }
        } else {
            res.status = 0;
            break;
        }
    }

    sb.solver.disconnect_terminator();
    res.elapsed_s = elapsed_sec(t0);
    return res;
}

// Two-phase wrapper: Phase 1 solves with direct unit clauses (full CaDiCaL level-0 propagation &
// probing, 2-3x faster than assumption-guarded output units). Phase 2 extracts an assumption-based
// UNSAT core ONLY when Phase 1 finishes fast UNSAT with budget remaining.
SatResult solve_suffix_cadical(
    int n,
    int d_rem,
    int task_mode,
    bool sym,
    const std::vector<uint64_t>& orig_states,
    double timeout_sec,
    bool want_core,
    bool use_cegis,
    uint64_t seed
) {
    auto t0 = Clock::now();
    SatResult res = solve_suffix_cadical_impl(
        n, d_rem, task_mode, sym, orig_states, timeout_sec, false, use_cegis, seed
    );
    if (want_core && res.status == 20) {
        double rem = timeout_sec - elapsed_sec(t0);
        if (rem > 0.05 && res.elapsed_s < timeout_sec * 0.55) {
            SatResult core_res = solve_suffix_cadical_impl(
                n, d_rem, task_mode, sym, orig_states, rem, true, use_cegis, seed
            );
            if (core_res.status == 20 && !core_res.unsat_core_states.empty()) {
                res.unsat_core_states = std::move(core_res.unsat_core_states);
            }
        }
    }
    res.elapsed_s = elapsed_sec(t0);
    return res;
}

// ============================================================================
// Exact / High-Speed Matching Extraction from Symmetric Sinkhorn Matrix W
// ============================================================================

Layer extract_matching(int n, const std::vector<double>& W, bool sym, bool allow_idle = false) {
    Layer layer;
    if (sym && (n % 2 == 0)) {
        int m = n / 2;
        std::vector<double> self_w(m);
        std::vector<bool> self_is_ce(m, true);
        for (int a = 0; a < m; ++a) {
            double w_ce = 2.0 * W[a * n + (n - 1 - a)];
            double w_id = allow_idle ? (2.0 * W[a * n + a]) : -1e9;
            if (w_ce >= w_id) {
                self_w[a] = w_ce;
                self_is_ce[a] = true;
            } else {
                self_w[a] = w_id;
                self_is_ce[a] = false;
            }
        }
        std::vector<std::vector<double>> ew(m, std::vector<double>(m, -1e9));
        std::vector<std::vector<bool>> ecross(m, std::vector<bool>(m, false));
        for (int a = 0; a < m; ++a) {
            for (int b = a + 1; b < m; ++b) {
                double wp = 2.0 * W[a * n + b];
                double wc = 2.0 * W[a * n + (n - 1 - b)];
                if (wp >= wc) {
                    ew[a][b] = ew[b][a] = wp;
                    ecross[a][b] = ecross[b][a] = false;
                } else {
                    ew[a][b] = ew[b][a] = wc;
                    ecross[a][b] = ecross[b][a] = true;
                }
            }
        }

        if (m <= 12) {
            int S = 1 << m;
            std::vector<double> dp(S, -1e18);
            std::vector<int> choice(S, -1);
            dp[0] = 0.0;
            for (int mask = 1; mask < S; ++mask) {
                int a = __builtin_ctz(mask);
                int rem = mask ^ (1 << a);
                double best = self_w[a] + dp[rem];
                int best_b = -1;
                int tmp = rem;
                while (tmp) {
                    int b = __builtin_ctz(tmp);
                    tmp &= tmp - 1;
                    double val = ew[a][b] + dp[rem ^ (1 << b)];
                    if (val > best) {
                        best = val;
                        best_b = b;
                    }
                }
                dp[mask] = best;
                choice[mask] = best_b;
            }
            int mask = S - 1;
            while (mask) {
                int a = __builtin_ctz(mask);
                int b = choice[mask];
                if (b < 0) {
                    if (self_is_ce[a]) layer.push_back({a, n - 1 - a});
                    mask ^= (1 << a);
                } else {
                    if (!ecross[a][b]) {
                        layer.push_back({a, b});
                        layer.push_back({n - 1 - b, n - 1 - a});
                    } else {
                        layer.push_back({a, n - 1 - b});
                        layer.push_back({b, n - 1 - a});
                    }
                    mask ^= (1 << a) | (1 << b);
                }
            }
        } else {
            std::vector<int> mate(m, -1);
            struct Cand { double gain; int a, b; };
            std::vector<Cand> cands;
            for (int a = 0; a < m; ++a)
                for (int b = a + 1; b < m; ++b)
                    cands.push_back({ew[a][b] - self_w[a] - self_w[b], a, b});
            std::sort(cands.begin(), cands.end(), [](const Cand& x, const Cand& y) { return x.gain > y.gain; });
            for (const auto& c : cands) {
                if (c.gain <= 0.0) break;
                if (mate[c.a] == -1 && mate[c.b] == -1) {
                    mate[c.a] = c.b;
                    mate[c.b] = c.a;
                }
            }
            for (int a = 0; a < m; ++a) {
                if (mate[a] == -1) {
                    if (self_is_ce[a]) layer.push_back({a, n - 1 - a});
                } else if (a < mate[a]) {
                    int b = mate[a];
                    if (!ecross[a][b]) {
                        layer.push_back({a, b});
                        layer.push_back({n - 1 - b, n - 1 - a});
                    } else {
                        layer.push_back({a, n - 1 - b});
                        layer.push_back({b, n - 1 - a});
                    }
                }
            }
        }
    } else {
        struct Edge { double w; int i, j; };
        std::vector<Edge> edges;
        edges.reserve(n * (n - 1) / 2);
        for (int i = 0; i < n; ++i) {
            for (int j = i + 1; j < n; ++j) {
                double gain = 2.0 * W[i * n + j] - (allow_idle ? (W[i * n + i] + W[j * n + j]) : 0.0);
                edges.push_back({gain, i, j});
            }
        }
        std::sort(edges.begin(), edges.end(), [](const Edge& a, const Edge& b) { return a.w > b.w; });
        std::vector<int> mate(n, -1);
        for (const auto& e : edges) {
            if (allow_idle && e.w <= 0.0) break;
            if (mate[e.i] == -1 && mate[e.j] == -1) {
                mate[e.i] = e.j;
                mate[e.j] = e.i;
            }
        }
        bool improved = true;
        for (int pass = 0; pass < 4 && improved; ++pass) {
            improved = false;
            for (int a = 0; a < n; ++a) {
                if (mate[a] < 0 || a > mate[a]) continue;
                int b = mate[a];
                double wab = W[a * n + b];
                for (int c = a + 1; c < n; ++c) {
                    if (mate[c] < 0 || c > mate[c] || c == b) continue;
                    int d = mate[c];
                    if (d == a || d == b) continue;
                    double cur = wab + W[c * n + d];
                    double s1 = W[a * n + c] + W[b * n + d];
                    double s2 = W[a * n + d] + W[b * n + c];
                    if (s1 > cur + 1e-12 && s1 >= s2) {
                        mate[a] = c; mate[c] = a; mate[b] = d; mate[d] = b;
                        improved = true; break;
                    } else if (s2 > cur + 1e-12) {
                        mate[a] = d; mate[d] = a; mate[b] = c; mate[c] = b;
                        improved = true; break;
                    }
                }
            }
        }
        for (int i = 0; i < n; ++i) {
            if (mate[i] > i) layer.push_back({i, mate[i]});
        }
    }
    std::sort(layer.begin(), layer.end(), [](const CE& a, const CE& b) { return a.i < b.i || (a.i == b.i && a.j < b.j); });
    return layer;
}

// ============================================================================
// Differentiable SymSinkhorn-STE Network + Exact Backpropagation
// ============================================================================

struct SinkhornCache {
    int n, T;
    double tau;
    std::vector<double> K;
    std::vector<std::vector<double>> W_hist;
    std::vector<std::vector<double>> r_hist;
    std::vector<std::vector<double>> d_hist;
};

void sinkhorn_forward(int n, const std::vector<double>& Theta, double tau, int T_sink, SinkhornCache& sc) {
    sc.n = n;
    sc.T = T_sink;
    sc.tau = tau;
    int nn = n * n;
    sc.K.resize(nn);
    sc.W_hist.assign(T_sink + 1, std::vector<double>(nn));
    sc.r_hist.assign(T_sink, std::vector<double>(n));
    sc.d_hist.assign(T_sink, std::vector<double>(n));

    double mx = -1e30;
    for (int idx = 0; idx < nn; ++idx) mx = std::max(mx, Theta[idx] / tau);
    for (int idx = 0; idx < nn; ++idx) {
        double v = std::exp(Theta[idx] / tau - mx);
        sc.K[idx] = v;
        sc.W_hist[0][idx] = v;
    }

    const double eps = 1e-12;
    for (int t = 0; t < T_sink; ++t) {
        const auto& W = sc.W_hist[t];
        auto& Wn = sc.W_hist[t + 1];
        auto& r = sc.r_hist[t];
        auto& d = sc.d_hist[t];
        for (int i = 0; i < n; ++i) {
            double s = eps;
            const double* row = &W[i * n];
            for (int j = 0; j < n; ++j) s += row[j];
            r[i] = s;
            d[i] = 1.0 / std::sqrt(s);
        }
        for (int i = 0; i < n; ++i) {
            double di = d[i];
            for (int j = 0; j < n; ++j) Wn[i * n + j] = di * W[i * n + j] * d[j];
        }
    }
}

void sinkhorn_backward(const SinkhornCache& sc, const std::vector<double>& dW_out, std::vector<double>& dTheta, bool sym) {
    int n = sc.n;
    int nn = n * n;
    std::vector<double> dW = dW_out;
    std::vector<double> dW_prev(nn);
    std::vector<double> dr(n);

    for (int t = sc.T - 1; t >= 0; --t) {
        const auto& Wn = sc.W_hist[t + 1];
        const auto& r = sc.r_hist[t];
        const auto& d = sc.d_hist[t];
        for (int i = 0; i < n; ++i) {
            double s = 0.0;
            for (int j = 0; j < n; ++j) {
                s += dW[i * n + j] * Wn[i * n + j] + dW[j * n + i] * Wn[j * n + i];
            }
            dr[i] = -0.5 * s / r[i];
        }
        for (int i = 0; i < n; ++i) {
            double di = d[i];
            double dri = dr[i];
            for (int j = 0; j < n; ++j) dW_prev[i * n + j] = di * d[j] * dW[i * n + j] + dri;
        }
        dW.swap(dW_prev);
    }

    dTheta.assign(nn, 0.0);
    double inv_tau = 1.0 / sc.tau;
    for (int idx = 0; idx < nn; ++idx) dTheta[idx] = dW[idx] * sc.K[idx] * inv_tau;

    std::vector<double> proj(nn, 0.0);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            proj[i * n + j] = 0.5 * (dTheta[i * n + j] + dTheta[j * n + i]);
    if (sym && (n % 2 == 0)) {
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                dTheta[i * n + j] = 0.5 * (proj[i * n + j] + proj[(n - 1 - j) * n + (n - 1 - i)]);
    } else {
        dTheta.swap(proj);
    }
}

void project_theta(int n, std::vector<double>& Theta, bool sym) {
    std::vector<double> tmp(n * n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            tmp[i * n + j] = 0.5 * (Theta[i * n + j] + Theta[j * n + i]);
    if (sym && (n % 2 == 0)) {
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                Theta[i * n + j] = 0.5 * (tmp[i * n + j] + tmp[(n - 1 - j) * n + (n - 1 - i)]);
    } else {
        Theta.swap(tmp);
    }
}

inline double smooth_min(double a, double b, double beta) {
    double diff = std::abs(a - b);
    double z = 2.0 * beta * diff;
    double half_term = 0.5 * diff + ((z > 40.0) ? 0.0 : (std::log1p(std::exp(-z)) / (2.0 * beta)));
    return 0.5 * (a + b) - half_term;
}

inline double sigmoid(double z) {
    if (z >= 0.0) {
        double ez = std::exp(-z);
        return 1.0 / (1.0 + ez);
    } else {
        double ez = std::exp(z);
        return ez / (1.0 + ez);
    }
}

struct Witness {
    uint64_t x;
    double weight;
};

struct LossConfig {
    int n;
    int depth;
    int prefix_layers;
    int task_mode; // 0=Sort, 1=Median
    bool sym;
    double tau;
    double beta;
    int sinkhorn_iters;
    double ste_mix;
    double eta_minimax;
    double lambda_renyi;
    double gamma_renyi;
    double inv_w;
    double prefix_inv_w;
    double sharpness_w;
    bool layer_renyi;
};

double compute_loss_and_grad(
    const LossConfig& cfg,
    const std::vector<std::vector<double>>& Theta,
    const std::vector<Witness>& batch,
    Network& out_discrete_net,
    std::vector<std::vector<double>>& grad_Theta,
    double& out_inv_loss,
    double& out_renyi_loss
) {
    int n = cfg.n;
    int D = cfg.depth;
    int nn = n * n;
    int M = (int)batch.size();

    std::vector<SinkhornCache> scs(D);
    out_discrete_net.resize(D);
    for (int l = 0; l < D; ++l) {
        sinkhorn_forward(n, Theta[l], cfg.tau, cfg.sinkhorn_iters, scs[l]);
        out_discrete_net[l] = extract_matching(n, scs[l].W_hist[cfg.sinkhorn_iters], cfg.sym, false);
    }

    if (M == 0) {
        grad_Theta.assign(D, std::vector<double>(nn, 0.0));
        out_inv_loss = out_renyi_loss = 0.0;
        return 0.0;
    }

    std::vector<std::vector<std::vector<double>>> X(D + 1, std::vector<std::vector<double>>(M, std::vector<double>(n, 0.0)));
    std::vector<int> popcs(M);
    for (int m = 0; m < M; ++m) {
        uint64_t x = batch[m].x;
        popcs[m] = __builtin_popcountll(x);
        for (int i = 0; i < n; ++i) X[0][m][i] = ((x >> i) & 1ULL) ? 1.0 : 0.0;
    }

    for (int l = 0; l < D; ++l) {
        const auto& W = scs[l].W_hist[cfg.sinkhorn_iters];
        const auto& discrete_l = out_discrete_net[l];
        for (int m = 0; m < M; ++m) {
            const auto& xin = X[l][m];
            auto& xout = X[l + 1][m];
            if (cfg.ste_mix < 1.0) {
                std::fill(xout.begin(), xout.end(), 0.0);
                for (int i = 0; i < n; ++i) xout[i] += W[i * n + i] * xin[i];
                for (int i = 0; i < n; ++i) {
                    double xi = xin[i];
                    for (int j = i + 1; j < n; ++j) {
                        double xj = xin[j];
                        double mn = smooth_min(xi, xj, cfg.beta);
                        double mx = xi + xj - mn;
                        xout[i] += W[i * n + j] * mn;
                        xout[j] += W[j * n + i] * mx;
                    }
                }
            }
            if (cfg.ste_mix > 0.0) {
                std::vector<double> xhard = xin;
                for (const auto& ce : discrete_l) {
                    double a = xhard[ce.i], b = xhard[ce.j];
                    if (a > b) { xhard[ce.i] = b; xhard[ce.j] = a; }
                }
                if (cfg.ste_mix >= 1.0) xout.swap(xhard);
                else {
                    for (int i = 0; i < n; ++i)
                        xout[i] = (1.0 - cfg.ste_mix) * xout[i] + cfg.ste_mix * xhard[i];
                }
            }
        }
    }

    std::vector<double> ell(M, 0.0);
    std::vector<std::vector<double>> dell_dy(M, std::vector<double>(n, 0.0));
    int mid = n / 2;
    for (int m = 0; m < M; ++m) {
        int popc = popcs[m];
        const auto& y = X[D][m];
        if (cfg.task_mode == 0) {
            int n0 = n - popc;
            double s = 0.0;
            for (int i = 0; i < n; ++i) {
                double t = (i < n0) ? 0.0 : 1.0;
                double diff = y[i] - t;
                s += diff * diff;
                dell_dy[m][i] = 2.0 * diff;
            }
            ell[m] = s;
        } else {
            double t = (popc > mid) ? 1.0 : 0.0;
            double diff = y[mid] - t;
            ell[m] = diff * diff;
            dell_dy[m][mid] = 2.0 * diff;
        }
    }

    double max_arg = -1e30;
    double w_sum = 0.0;
    for (int m = 0; m < M; ++m) {
        w_sum += batch[m].weight;
        max_arg = std::max(max_arg, cfg.eta_minimax * ell[m] + std::log(std::max(1e-12, batch[m].weight)));
    }
    double lse_sum = 0.0;
    std::vector<double> sm(M);
    for (int m = 0; m < M; ++m) {
        sm[m] = std::exp(cfg.eta_minimax * ell[m] + std::log(std::max(1e-12, batch[m].weight)) - max_arg);
        lse_sum += sm[m];
    }
    double minimax_loss = (max_arg + std::log(lse_sum) - std::log(w_sum)) / cfg.eta_minimax;
    double mean_loss = 0.0;
    for (int m = 0; m < M; ++m) mean_loss += (batch[m].weight / w_sum) * ell[m];
    out_inv_loss = cfg.inv_w * (0.5 * minimax_loss + 0.5 * mean_loss);

    std::vector<std::vector<std::vector<double>>> dX(D + 1, std::vector<std::vector<double>>(M, std::vector<double>(n, 0.0)));
    if (cfg.inv_w > 0.0) {
        for (int m = 0; m < M; ++m) {
            double mult = cfg.inv_w * (0.5 * (sm[m] / lse_sum) + 0.5 * (batch[m].weight / w_sum));
            for (int i = 0; i < n; ++i) dX[D][m][i] += mult * dell_dy[m][i];
        }
    }

    int lp = std::max(1, std::min(D, cfg.prefix_layers));
    if (cfg.prefix_inv_w > 0.0 && lp < D) {
        double pinv = 0.0;
        for (int m = 0; m < M; ++m) {
            int popc = popcs[m];
            int n0 = n - popc;
            double wm = cfg.prefix_inv_w * (batch[m].weight / w_sum);
            const auto& y = X[lp][m];
            if (cfg.task_mode == 0) {
                for (int i = 0; i < n; ++i) {
                    double t = (i < n0) ? 0.0 : 1.0;
                    double diff = y[i] - t;
                    pinv += wm * diff * diff;
                    dX[lp][m][i] += 2.0 * wm * diff;
                }
            } else {
                double t = (popc > mid) ? 1.0 : 0.0;
                double diff = y[mid] - t;
                pinv += wm * diff * diff;
                dX[lp][m][mid] += 2.0 * wm * diff;
            }
        }
        out_inv_loss += pinv;
    }

    // Same-Hamming-Weight Slice Rényi-2 Collision Entropy (permutation-invariant!)
    // Progressive across layers l=1..lp if layer_renyi=true, or at l=lp only.
    out_renyi_loss = 0.0;
    if (cfg.lambda_renyi > 0.0 && M >= 2) {
        int l_start = cfg.layer_renyi ? 1 : lp;
        double total_lw = 0.0;
        for (int l = l_start; l <= lp; ++l) total_lw += (double)l;
        std::vector<double> Kmat(M * M, 0.0);
        for (int l = l_start; l <= lp; ++l) {
            double lw = cfg.layer_renyi ? ((double)l / total_lw) : 1.0;
            const auto& Y = X[l];
            double C_sum = 0.0;
            double Z_slice = 0.0;
            std::fill(Kmat.begin(), Kmat.end(), 0.0);
            for (int a = 0; a < M; ++a) {
                double wa = batch[a].weight;
                Kmat[a * M + a] = wa * wa;
                C_sum += wa * wa;
                Z_slice += wa * wa;
                for (int b = a + 1; b < M; ++b) {
                    if (popcs[a] != popcs[b]) continue;
                    double wb = batch[b].weight;
                    Z_slice += 2.0 * wa * wb;
                    double d2 = 0.0;
                    for (int i = 0; i < n; ++i) {
                        double df = Y[a][i] - Y[b][i];
                        d2 += df * df;
                    }
                    double kab = wa * wb * std::exp(-cfg.gamma_renyi * d2);
                    Kmat[a * M + b] = Kmat[b * M + a] = kab;
                    C_sum += 2.0 * kab;
                }
            }
            if (Z_slice > 0.0) {
                out_renyi_loss += lw * (-std::log(std::max(1e-30, C_sum / Z_slice)));
                double scale = 4.0 * cfg.lambda_renyi * lw * cfg.gamma_renyi / std::max(1e-30, C_sum);
                for (int a = 0; a < M; ++a) {
                    for (int b = 0; b < M; ++b) {
                        if (a == b || popcs[a] != popcs[b]) continue;
                        double fac = scale * Kmat[a * M + b];
                        for (int i = 0; i < n; ++i) {
                            dX[l][a][i] += fac * (Y[a][i] - Y[b][i]);
                        }
                    }
                }
            }
        }
    }

    double sharp_loss = 0.0;
    grad_Theta.assign(D, std::vector<double>(nn, 0.0));
    for (int l = D - 1; l >= 0; --l) {
        const auto& W = scs[l].W_hist[cfg.sinkhorn_iters];
        std::vector<double> dW(nn, 0.0);
        if (cfg.sharpness_w > 0.0) {
            double frob2 = 0.0;
            for (int idx = 0; idx < nn; ++idx) frob2 += W[idx] * W[idx];
            sharp_loss += cfg.sharpness_w * (1.0 - frob2 / (double)n);
            double coef = -2.0 * cfg.sharpness_w / (double)n;
            for (int idx = 0; idx < nn; ++idx) dW[idx] += coef * W[idx];
        }
        for (int m = 0; m < M; ++m) {
            const auto& xin = X[l][m];
            const auto& dy = dX[l + 1][m];
            auto& dx = dX[l][m];
            for (int i = 0; i < n; ++i) {
                dW[i * n + i] += dy[i] * xin[i];
                dx[i] += dy[i] * W[i * n + i];
            }
            for (int i = 0; i < n; ++i) {
                double xi = xin[i];
                double dyi = dy[i];
                for (int j = i + 1; j < n; ++j) {
                    double xj = xin[j];
                    double dyj = dy[j];
                    double mn = smooth_min(xi, xj, cfg.beta);
                    double mx = xi + xj - mn;
                    dW[i * n + j] += dyi * mn;
                    dW[j * n + i] += dyj * mx;
                    double s = sigmoid(2.0 * cfg.beta * (xi - xj));
                    double wij = W[i * n + j];
                    double wji = W[j * n + i];
                    dx[i] += dyi * wij * (1.0 - s) + dyj * wji * s;
                    dx[j] += dyi * wij * s + dyj * wji * (1.0 - s);
                }
            }
        }
        sinkhorn_backward(scs[l], dW, grad_Theta[l], cfg.sym);
    }

    return out_inv_loss + cfg.lambda_renyi * out_renyi_loss + sharp_loss;
}

// ============================================================================
// 64-way Bit-Parallel Witness Miner & Prefix Output Collector
// ============================================================================

struct WitnessDataset {
    int n;
    int task_mode;
    bool exhaustive;
    std::vector<std::array<uint64_t, 64>> bp_blocks;
    std::vector<uint64_t> bp_expected_mid;
    std::vector<uint64_t> bp_valid_mask;
    std::vector<std::array<uint64_t, 64>> raw_inputs;
    size_t total_inputs = 0;
};

WitnessDataset build_dataset(int n, int task_mode, size_t sample_cap, uint64_t seed) {
    WitnessDataset ds;
    ds.n = n;
    ds.task_mode = task_mode;
    std::vector<uint64_t> all_x;
    if (task_mode == 0 && n <= 18) {
        ds.exhaustive = true;
        all_x.reserve(1ULL << n);
        for (uint64_t x = 0; x < (1ULL << n); ++x) all_x.push_back(x);
    } else if (task_mode == 1) {
        int mid = n / 2;
        ds.exhaustive = (n <= 20);
        if (n <= 20) {
            for (uint64_t x = 0; x < (1ULL << n); ++x) {
                int pc = __builtin_popcountll(x);
                if (pc == mid || pc == mid + 1) all_x.push_back(x);
            }
        } else {
            std::mt19937_64 rng(seed ^ 0x123456789abcdefULL);
            all_x.reserve(sample_cap);
            std::vector<int> idx(n);
            std::iota(idx.begin(), idx.end(), 0);
            for (size_t k = 0; k < sample_cap; ++k) {
                int w = (k & 1) ? (mid + 1) : mid;
                std::shuffle(idx.begin(), idx.end(), rng);
                uint64_t x = 0;
                for (int t = 0; t < w; ++t) x |= (1ULL << idx[t]);
                all_x.push_back(x);
            }
        }
    } else {
        ds.exhaustive = false;
        std::mt19937_64 rng(seed ^ 0xfedcba987654321ULL);
        all_x.reserve(sample_cap);
        std::vector<int> idx(n);
        std::iota(idx.begin(), idx.end(), 0);
        int mid = n / 2;
        for (size_t k = 0; k < sample_cap; ++k) {
            int w = mid - 2 + (int)(k % 5);
            w = std::max(1, std::min(n - 1, w));
            std::shuffle(idx.begin(), idx.end(), rng);
            uint64_t x = 0;
            for (int t = 0; t < w; ++t) x |= (1ULL << idx[t]);
            all_x.push_back(x);
        }
    }

    ds.total_inputs = all_x.size();
    size_t nb = (all_x.size() + 63) / 64;
    ds.bp_blocks.resize(nb);
    ds.bp_expected_mid.assign(nb, 0ULL);
    ds.bp_valid_mask.assign(nb, 0ULL);
    ds.raw_inputs.resize(nb);
    int mid = n / 2;

    for (size_t b = 0; b < nb; ++b) {
        ds.bp_blocks[b].fill(0ULL);
        ds.raw_inputs[b].fill(0ULL);
        uint64_t vmask = 0ULL;
        uint64_t emid = 0ULL;
        for (int lane = 0; lane < 64; ++lane) {
            size_t idx = b * 64 + lane;
            if (idx >= all_x.size()) break;
            uint64_t x = all_x[idx];
            ds.raw_inputs[b][lane] = x;
            vmask |= (1ULL << lane);
            if (__builtin_popcountll(x) > mid) emid |= (1ULL << lane);
            for (int i = 0; i < n; ++i) {
                if ((x >> i) & 1ULL) ds.bp_blocks[b][i] |= (1ULL << lane);
            }
        }
        ds.bp_valid_mask[b] = vmask;
        ds.bp_expected_mid[b] = emid;
    }
    return ds;
}

struct MineStats {
    size_t failing_count = 0;
    std::vector<uint64_t> failing_inputs;
};

MineStats mine_failing_witnesses(const WitnessDataset& ds, const Network& net, size_t max_keep, uint64_t rng_seed) {
    MineStats st;
    int n = ds.n;
    size_t nb = ds.bp_blocks.size();
    std::vector<uint64_t> all;

    if (nb < 128) {
        uint64_t w[64];
        for (size_t b = 0; b < nb; ++b) {
            for (int i = 0; i < n; ++i) w[i] = ds.bp_blocks[b][i];
            eval_net_bp64(w, net);
            uint64_t bad = (ds.task_mode == 0)
                ? failing_mask_sort_bp64(w, n)
                : failing_mask_median_bp64(w, n, ds.bp_expected_mid[b]);
            bad &= ds.bp_valid_mask[b];
            if (bad) {
                st.failing_count += __builtin_popcountll(bad);
                if (all.size() < max_keep * 4) {
                    while (bad) {
                        int lane = __builtin_ctzll(bad);
                        bad &= bad - 1;
                        all.push_back(ds.raw_inputs[b][lane]);
                        if (all.size() >= max_keep * 4) break;
                    }
                }
            }
        }
    } else {
        std::atomic<size_t> total_fail{0};
        std::vector<std::vector<uint64_t>> thread_fails(omp_get_max_threads());
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            auto& loc = thread_fails[tid];
            uint64_t w[64];
            size_t loc_cnt = 0;
            #pragma omp for schedule(static)
            for (size_t b = 0; b < nb; ++b) {
                for (int i = 0; i < n; ++i) w[i] = ds.bp_blocks[b][i];
                eval_net_bp64(w, net);
                uint64_t bad = (ds.task_mode == 0)
                    ? failing_mask_sort_bp64(w, n)
                    : failing_mask_median_bp64(w, n, ds.bp_expected_mid[b]);
                bad &= ds.bp_valid_mask[b];
                if (bad) {
                    loc_cnt += __builtin_popcountll(bad);
                    if (loc.size() < max_keep * 2) {
                        while (bad) {
                            int lane = __builtin_ctzll(bad);
                            bad &= bad - 1;
                            loc.push_back(ds.raw_inputs[b][lane]);
                            if (loc.size() >= max_keep * 2) break;
                        }
                    }
                }
            }
            total_fail.fetch_add(loc_cnt, std::memory_order_relaxed);
        }
        st.failing_count = total_fail.load();
        for (auto& v : thread_fails) all.insert(all.end(), v.begin(), v.end());
    }

    // Prioritize middle-slice failing witnesses so Slice-Renyi-2 has rich same-weight collision pairs
    if (all.size() > max_keep) {
        std::mt19937_64 rng(rng_seed);
        std::shuffle(all.begin(), all.end(), rng);
        int mid = n / 2;
        std::stable_sort(all.begin(), all.end(), [&](uint64_t a, uint64_t b) {
            int da = std::abs(__builtin_popcountll(a) - mid);
            int db = std::abs(__builtin_popcountll(b) - mid);
            return da < db;
        });
        all.resize(max_keep);
    }
    st.failing_inputs = std::move(all);
    return st;
}

struct PrefixImage {
    std::vector<uint64_t> unsorted_states;
    std::unordered_map<uint64_t, uint64_t> state_to_input;
    size_t total_unique_states = 0;
    size_t middle_slice_states = 0;
};

PrefixImage collect_prefix_image(const WitnessDataset& ds, const Network& net, int prefix_layers) {
    PrefixImage img;
    int n = ds.n;
    int mid = n / 2;
    size_t nb = ds.bp_blocks.size();

    if (nb < 128) {
        uint64_t w[64];
        for (size_t b = 0; b < nb; ++b) {
            for (int i = 0; i < n; ++i) w[i] = ds.bp_blocks[b][i];
            eval_net_bp64(w, net, prefix_layers);
            uint64_t vmask = ds.bp_valid_mask[b];
            for (int lane = 0; lane < 64; ++lane) {
                if (!((vmask >> lane) & 1ULL)) continue;
                uint64_t y = 0;
                for (int i = 0; i < n; ++i) if ((w[i] >> lane) & 1ULL) y |= (1ULL << i);
                img.state_to_input.emplace(y, ds.raw_inputs[b][lane]);
            }
        }
    } else {
        int nthreads = omp_get_max_threads();
        std::vector<std::unordered_map<uint64_t, uint64_t>> tmaps(nthreads);
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            auto& mp = tmaps[tid];
            uint64_t w[64];
            #pragma omp for schedule(static)
            for (size_t b = 0; b < nb; ++b) {
                for (int i = 0; i < n; ++i) w[i] = ds.bp_blocks[b][i];
                eval_net_bp64(w, net, prefix_layers);
                uint64_t vmask = ds.bp_valid_mask[b];
                for (int lane = 0; lane < 64; ++lane) {
                    if (!((vmask >> lane) & 1ULL)) continue;
                    uint64_t y = 0;
                    for (int i = 0; i < n; ++i) if ((w[i] >> lane) & 1ULL) y |= (1ULL << i);
                    mp.emplace(y, ds.raw_inputs[b][lane]);
                }
            }
        }
        for (auto& mp : tmaps)
            for (auto& kv : mp)
                img.state_to_input.emplace(kv.first, kv.second);
    }

    img.total_unique_states = img.state_to_input.size();
    for (const auto& kv : img.state_to_input) {
        uint64_t y = kv.first;
        int popc = __builtin_popcountll(y);
        if (popc == mid) img.middle_slice_states++;
        if (ds.task_mode == 0) {
            if (y != sorted_target(n, popc)) img.unsorted_states.push_back(y);
        } else {
            img.unsorted_states.push_back(y);
        }
    }
    std::sort(img.unsorted_states.begin(), img.unsorted_states.end());
    return img;
}

bool run_gradcheck() {
    std::cout << "[GradCheck] Verifying Sinkhorn + Smooth-Min + Minimax + Slice-Renyi-2 exact analytical gradients...\n";
    LossConfig cfg;
    cfg.n = 6;
    cfg.depth = 3;
    cfg.prefix_layers = 2;
    cfg.task_mode = 0;
    cfg.sym = true;
    cfg.tau = 0.7;
    cfg.beta = 3.0;
    cfg.sinkhorn_iters = 6;
    cfg.ste_mix = 0.0;
    cfg.eta_minimax = 2.5;
    cfg.lambda_renyi = 0.4;
    cfg.gamma_renyi = 1.2;
    cfg.inv_w = 1.0;
    cfg.prefix_inv_w = 0.25;
    cfg.sharpness_w = 0.3;
    cfg.layer_renyi = true;

    std::mt19937_64 rng(42);
    std::normal_distribution<double> nd(0.0, 0.5);
    std::vector<std::vector<double>> Theta(cfg.depth, std::vector<double>(cfg.n * cfg.n));
    for (int l = 0; l < cfg.depth; ++l) {
        for (double& v : Theta[l]) v = nd(rng);
        project_theta(cfg.n, Theta[l], cfg.sym);
    }

    // Multiple pairs with same Hamming weight (3) AND different weight (4)
    std::vector<Witness> batch = {
        {0b101010, 1.0}, {0b110010, 10.0}, {0b011100, 10.0}, {0b100101, 1.0},
        {0b111010, 1.0}, {0b101110, 10.0}
    };
    Network dnet;
    std::vector<std::vector<double>> grad;
    double inv_l, ren_l;
    double L0 = compute_loss_and_grad(cfg, Theta, batch, dnet, grad, inv_l, ren_l);

    double max_rel = 0.0;
    double eps = 1e-6;
    for (int l = 0; l < cfg.depth; ++l) {
        for (int trial = 0; trial < 10; ++trial) {
            std::vector<double> dir(cfg.n * cfg.n);
            for (double& v : dir) v = nd(rng);
            project_theta(cfg.n, dir, cfg.sym);
            double dot_ana = 0.0;
            for (int idx = 0; idx < cfg.n * cfg.n; ++idx) dot_ana += grad[l][idx] * dir[idx];

            auto Tp = Theta, Tm = Theta;
            for (int idx = 0; idx < cfg.n * cfg.n; ++idx) {
                Tp[l][idx] += eps * dir[idx];
                Tm[l][idx] -= eps * dir[idx];
            }
            std::vector<std::vector<double>> dummy_g;
            double d1, d2;
            double Lp = compute_loss_and_grad(cfg, Tp, batch, dnet, dummy_g, d1, d2);
            double Lm = compute_loss_and_grad(cfg, Tm, batch, dnet, dummy_g, d1, d2);
            double dot_num = (Lp - Lm) / (2.0 * eps);
            double rel = std::abs(dot_ana - dot_num) / std::max(1e-8, std::abs(dot_ana) + std::abs(dot_num));
            max_rel = std::max(max_rel, rel);
        }
    }
    std::cout << "[GradCheck] L0=" << L0 << " (inv=" << inv_l << ", slice_renyi=" << ren_l
              << ") max_rel_err=" << std::scientific << max_rel << std::fixed << "\n";
    return max_rel < 1e-5;
}

struct RunConfig {
    int n = 8;
    int depth = 6;
    int prefix_layers = 3;
    int task_mode = 0;
    bool sym = true;
    bool core_feedback = true;
    double core_weight = 10.0;
    int max_steps = 400;
    double time_limit_s = 60.0;
    double sat_timeout_s = 5.0;
    int sat_every = 6;
    int max_sat_states = 3000;
    int sat_warmup = 0;
    int batch_size = 56;
    double lr = 0.25;
    double tau_start = 0.8;
    double tau_end = 0.12;
    double beta = 3.5;
    double ste_mix = 0.0;
    double lambda_renyi = 2.0;
    double gamma_renyi = 0.8;
    double eta_minimax = 3.0;
    double inv_w = 1.0;
    double prefix_inv_w = 0.0;
    double sharpness_w = 0.4;
    bool layer_renyi = true;
    double kick_sigma = 0.35;
    size_t sample_cap = 32768;
    uint64_t seed = 1;
    std::string save_json;
    std::string save_prefix_json;
    std::string test_prefix_json;
    std::string init_prefix_json;
    bool quiet = false;
    bool pure_ste = false;
    bool use_cegis = true;
};

struct RunMetrics {
    bool solved = false;
    int steps = 0;
    int sat_calls = 0;
    int sat_unsat = 0;
    int sat_timeout = 0;
    size_t best_prefix_states = std::numeric_limits<size_t>::max();
    size_t best_middle_slice = std::numeric_limits<size_t>::max();
    size_t best_failing = std::numeric_limits<size_t>::max();
    double avg_core_size = 0.0;
    double elapsed_s = 0.0;
    Network best_prefix_net;
    Network solved_net;
};

RunMetrics run_engine(const RunConfig& rc) {
    auto t0 = Clock::now();
    RunMetrics rm;
    int n = rc.n;
    int D = rc.depth;
    int nn = n * n;
    int lp = rc.prefix_layers;
    int d_rem = D - lp;

    WitnessDataset ds = build_dataset(n, rc.task_mode, rc.sample_cap, rc.seed);
    std::mt19937_64 rng(rc.seed);
    std::normal_distribution<double> nd(0.0, 0.35);

    std::vector<std::vector<double>> Theta(D, std::vector<double>(nn, 0.0));
    std::vector<std::vector<double>> best_Theta;
    std::vector<std::vector<double>> m_adam(D, std::vector<double>(nn, 0.0));
    std::vector<std::vector<double>> v_adam(D, std::vector<double>(nn, 0.0));

    for (int l = 0; l < D; ++l) {
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                Theta[l][i * n + j] = (i == j) ? -1.8 : nd(rng);
        project_theta(n, Theta[l], rc.sym);
    }
    if (!rc.init_prefix_json.empty()) {
        int pn = 0;
        Network pnet = load_network_json(rc.init_prefix_json, pn);
        int lim = std::min((int)pnet.size(), lp);
        for (int l = 0; l < lim; ++l) {
            for (const auto& ce : pnet[l]) {
                Theta[l][ce.i * n + ce.j] += 2.2;
                Theta[l][ce.j * n + ce.i] += 2.2;
            }
            project_theta(n, Theta[l], rc.sym);
        }
    }

    std::unordered_set<uint64_t> queried_prefixes;
    std::vector<std::pair<uint64_t, double>> core_buffer; // (input_x, weight)
    size_t total_core_size = 0;
    int core_events = 0;
    int stagnant_queries = 0;

    for (int step = 1; step <= rc.max_steps; ++step) {
        if (elapsed_sec(t0) >= rc.time_limit_s) break;
        rm.steps = step;

        double frac = std::min(1.0, (double)(step - 1) / std::max(1, rc.max_steps - 1));
        double tau = rc.tau_start * std::pow(rc.tau_end / rc.tau_start, frac);

        Network cur_net(D);
        for (int l = 0; l < D; ++l) {
            SinkhornCache sc;
            sinkhorn_forward(n, Theta[l], tau, 6, sc);
            cur_net[l] = extract_matching(n, sc.W_hist[6], rc.sym, false);
        }

        auto mine = mine_failing_witnesses(ds, cur_net, rc.batch_size, rc.seed + step * 1009ULL);
        if (mine.failing_count < rm.best_failing) rm.best_failing = mine.failing_count;

        if (mine.failing_count == 0) {
            rm.solved = true;
            rm.solved_net = cur_net;
            if (!rc.save_json.empty()) save_network_json(rc.save_json, n, cur_net);
            if (!rc.quiet) {
                std::cout << "[SOLVED-STE] step=" << step << " time=" << std::fixed << std::setprecision(3)
                          << elapsed_sec(t0) << "s\n";
            }
            break;
        }

        // Collect prefix image (fast bit-parallel) on SAT check steps or every 4 steps for distinct-state witness mining
        PrefixImage pimg;
        bool have_pimg = false;
        if (!rc.pure_ste && d_rem > 0 && (step >= rc.sat_warmup) && (step == rc.sat_warmup || step % rc.sat_every == 0)) {
            uint64_t ph = hash_prefix(cur_net, lp);
            if (queried_prefixes.find(ph) == queried_prefixes.end()) {
                queried_prefixes.insert(ph);
                stagnant_queries = 0;
                pimg = collect_prefix_image(ds, cur_net, lp);
                have_pimg = true;
                size_t n_states = pimg.unsorted_states.size();
                if (n_states < rm.best_prefix_states) {
                    rm.best_prefix_states = n_states;
                    rm.best_middle_slice = pimg.middle_slice_states;
                    rm.best_prefix_net.assign(cur_net.begin(), cur_net.begin() + lp);
                    if (!rc.save_prefix_json.empty()) save_network_json(rc.save_prefix_json, n, rm.best_prefix_net);
                }

                if ((int)n_states <= rc.max_sat_states) {
                    rm.sat_calls++;
                    double rem_t = std::min(rc.sat_timeout_s, std::max(0.2, rc.time_limit_s - elapsed_sec(t0)));
                    SatResult sr = solve_suffix_cadical(
                        n, d_rem, rc.task_mode, rc.sym, pimg.unsorted_states,
                        rem_t, rc.core_feedback, rc.use_cegis, rc.seed + step
                    );

                    if (sr.status == 10) {
                        Network full_net(cur_net.begin(), cur_net.begin() + lp);
                        for (auto& l : sr.suffix) full_net.push_back(std::move(l));
                        auto ver = mine_failing_witnesses(ds, full_net, 16, 999);
                        if (ver.failing_count == 0) {
                            rm.solved = true;
                            rm.solved_net = full_net;
                            if (!rc.save_json.empty()) save_network_json(rc.save_json, n, full_net);
                            if (!rc.quiet) {
                                std::cout << "[SOLVED-SAT] step=" << step << " |Im(P_" << lp << ")|=" << n_states
                                          << " sat_calls=" << rm.sat_calls << " sat_t=" << sr.elapsed_s
                                          << "s total=" << elapsed_sec(t0) << "s VERIFIED!\n";
                            }
                            break;
                        }
                    } else if (sr.status == 20) {
                        rm.sat_unsat++;
                        if (rc.core_feedback && !sr.unsat_core_states.empty()) {
                            total_core_size += sr.unsat_core_states.size();
                            core_events++;
                            for (auto& cw : core_buffer) cw.second *= 0.5;
                            core_buffer.erase(
                                std::remove_if(core_buffer.begin(), core_buffer.end(),
                                               [](const auto& p) { return p.second < 2.0; }),
                                core_buffer.end()
                            );
                            std::vector<uint64_t> fresh;
                            for (uint64_t cs : sr.unsat_core_states) {
                                auto it = pimg.state_to_input.find(cs);
                                if (it != pimg.state_to_input.end()) fresh.push_back(it->second);
                            }
                            if (fresh.size() > 28) {
                                std::shuffle(fresh.begin(), fresh.end(), rng);
                                fresh.resize(28);
                            }
                            for (uint64_t fx : fresh) core_buffer.push_back({fx, rc.core_weight});
                            if (core_buffer.size() > 40) {
                                core_buffer.erase(core_buffer.begin(), core_buffer.end() - 40);
                            }
                        }
                        if (!rc.quiet && (rm.sat_calls <= 12 || rm.sat_calls % 10 == 0)) {
                            std::cout << "  [step " << step << "] UNSAT |Im(P_" << lp << ")|=" << n_states
                                      << " (mid=" << pimg.middle_slice_states << ")"
                                      << " core=" << sr.unsat_core_states.size()
                                      << " sat_t=" << std::fixed << std::setprecision(3) << sr.elapsed_s
                                      << "s best_|Im|=" << rm.best_prefix_states
                                      << " fail=" << mine.failing_count << "\n";
                        }
                        // Controlled identical gentle escape kick for both core=0 and core=1
                        // (core=1 additionally feeds 10x-weighted UNSAT-core witnesses into Slice-Renyi-2 + Minimax!)
                        {
                            int kick_l = (int)(rng() % lp);
                            std::normal_distribution<double> kick(0.0, rc.kick_sigma * 0.6);
                            for (double& v : Theta[kick_l]) v += kick(rng);
                            project_theta(n, Theta[kick_l], rc.sym);
                        }
                    } else {
                        rm.sat_timeout++;
                        if (!rc.quiet) {
                            std::cout << "  [step " << step << "] SAT-TIMEOUT |Im(P_" << lp << ")|=" << n_states
                                      << " (mid=" << pimg.middle_slice_states << ")"
                                      << " sat_t=" << sr.elapsed_s << "s\n";
                        }
                    }
                } else if (!rc.quiet && (step <= 40 || step % 40 == 0)) {
                    std::cout << "  [step " << step << "] |Im(P_" << lp << ")|=" << n_states
                              << " (mid=" << pimg.middle_slice_states << ", > cap " << rc.max_sat_states
                              << ") best_|Im|=" << rm.best_prefix_states << "\n";
                }
            } else {
                stagnant_queries++;
                if (stagnant_queries >= 3) {
                    int kick_l = (int)(rng() % lp);
                    std::normal_distribution<double> kick(0.0, rc.kick_sigma);
                    for (double& v : Theta[kick_l]) v += kick(rng);
                    project_theta(n, Theta[kick_l], rc.sym);
                    stagnant_queries = 0;
                }
            }
        }

        // Build active witness batch: UNSAT-core states (10x) + DISTINCT middle-slice prefix states + failing witnesses!
        std::vector<Witness> batch;
        std::unordered_map<uint64_t, size_t> pos;
        if (rc.core_feedback) {
            for (const auto& [cw, w] : core_buffer) {
                auto it = pos.find(cw);
                if (it == pos.end()) {
                    pos[cw] = batch.size();
                    batch.push_back({cw, w});
                } else {
                    batch[it->second].weight = std::max(batch[it->second].weight, w);
                }
            }
        }
        // Add distinct prefix output states (prefer middle slices so Slice-Renyi-2 contracts distinct states!)
        if (!have_pimg && (step == 1 || step % 2 == 0) && ds.total_inputs <= 262144) {
            pimg = collect_prefix_image(ds, cur_net, lp);
            have_pimg = true;
            if (pimg.unsorted_states.size() < rm.best_prefix_states) {
                rm.best_prefix_states = pimg.unsorted_states.size();
                rm.best_middle_slice = pimg.middle_slice_states;
                rm.best_prefix_net.assign(cur_net.begin(), cur_net.begin() + lp);
                if (!rc.save_prefix_json.empty()) save_network_json(rc.save_prefix_json, n, rm.best_prefix_net);
            }
        }
        if (have_pimg && !pimg.unsorted_states.empty()) {
            std::vector<uint64_t> cands = pimg.unsorted_states;
            std::shuffle(cands.begin(), cands.end(), rng);
            int mid_w = n / 2;
            std::stable_sort(cands.begin(), cands.end(), [&](uint64_t a, uint64_t b) {
                return std::abs(__builtin_popcountll(a) - mid_w) < std::abs(__builtin_popcountll(b) - mid_w);
            });
            for (uint64_t s : cands) {
                if ((int)batch.size() >= rc.batch_size) break;
                auto it = pimg.state_to_input.find(s);
                if (it != pimg.state_to_input.end() && pos.find(it->second) == pos.end()) {
                    pos[it->second] = batch.size();
                    batch.push_back({it->second, 1.0});
                }
            }
        }
        for (uint64_t fw : mine.failing_inputs) {
            if ((int)batch.size() >= rc.batch_size) break;
            if (pos.find(fw) == pos.end()) {
                pos[fw] = batch.size();
                batch.push_back({fw, 1.0});
            }
        }

        LossConfig lcfg;
        lcfg.n = n;
        lcfg.depth = D;
        lcfg.prefix_layers = lp;
        lcfg.task_mode = rc.task_mode;
        lcfg.sym = rc.sym;
        lcfg.tau = tau;
        lcfg.beta = rc.beta;
        lcfg.sinkhorn_iters = 6;
        lcfg.ste_mix = rc.ste_mix;
        lcfg.eta_minimax = rc.eta_minimax;
        lcfg.lambda_renyi = rc.lambda_renyi;
        lcfg.gamma_renyi = rc.gamma_renyi;
        lcfg.inv_w = rc.inv_w;
        lcfg.prefix_inv_w = rc.prefix_inv_w;
        lcfg.sharpness_w = rc.sharpness_w;
        lcfg.layer_renyi = rc.layer_renyi;

        Network tmp_net;
        std::vector<std::vector<double>> grad;
        double inv_l = 0.0, ren_l = 0.0;
        compute_loss_and_grad(lcfg, Theta, batch, tmp_net, grad, inv_l, ren_l);

        const double b1 = 0.9, b2 = 0.999, eps = 1e-8;
        double bc1 = 1.0 - std::pow(b1, step);
        double bc2 = 1.0 - std::pow(b2, step);
        double cur_lr = rc.lr * (0.2 + 0.8 * 0.5 * (1.0 + std::cos(3.141592653589793 * frac)));
        for (int l = 0; l < D; ++l) {
            for (int idx = 0; idx < nn; ++idx) {
                double g = grad[l][idx];
                m_adam[l][idx] = b1 * m_adam[l][idx] + (1.0 - b1) * g;
                v_adam[l][idx] = b2 * v_adam[l][idx] + (1.0 - b2) * g * g;
                double mh = m_adam[l][idx] / bc1;
                double vh = v_adam[l][idx] / bc2;
                Theta[l][idx] -= cur_lr * mh / (std::sqrt(vh) + eps);
                Theta[l][idx] = std::max(-6.0, std::min(6.0, Theta[l][idx]));
            }
            project_theta(n, Theta[l], rc.sym);
        }
    }

    rm.avg_core_size = (core_events > 0) ? ((double)total_core_size / core_events) : 0.0;
    rm.elapsed_s = elapsed_sec(t0);
    return rm;
}

} // namespace

int main(int argc, char** argv) {
    RunConfig rc;
    bool do_gradcheck = false;
    bool do_ablation = false;
    int ablation_seeds = 10;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto next_str = [&]() -> std::string { return (i + 1 < argc) ? argv[++i] : ""; };
        if (arg == "--gradcheck") do_gradcheck = true;
        else if (arg == "--ablation") do_ablation = true;
        else if (arg == "--seeds") ablation_seeds = std::stoi(next_str());
        else if (arg == "--n") rc.n = std::stoi(next_str());
        else if (arg == "--depth") rc.depth = std::stoi(next_str());
        else if (arg == "--prefix") rc.prefix_layers = std::stoi(next_str());
        else if (arg == "--mode") rc.task_mode = (next_str() == "median") ? 1 : 0;
        else if (arg == "--sym") rc.sym = (std::stoi(next_str()) != 0);
        else if (arg == "--core") rc.core_feedback = (std::stoi(next_str()) != 0);
        else if (arg == "--core-weight") rc.core_weight = std::stod(next_str());
        else if (arg == "--steps") rc.max_steps = std::stoi(next_str());
        else if (arg == "--time") rc.time_limit_s = std::stod(next_str());
        else if (arg == "--sat-timeout") rc.sat_timeout_s = std::stod(next_str());
        else if (arg == "--sat-every") rc.sat_every = std::stoi(next_str());
        else if (arg == "--sat-warmup") rc.sat_warmup = std::stoi(next_str());
        else if (arg == "--max-sat-states") rc.max_sat_states = std::stoi(next_str());
        else if (arg == "--batch") rc.batch_size = std::stoi(next_str());
        else if (arg == "--lr") rc.lr = std::stod(next_str());
        else if (arg == "--ste-mix") rc.ste_mix = std::stod(next_str());
        else if (arg == "--lambda") rc.lambda_renyi = std::stod(next_str());
        else if (arg == "--gamma") rc.gamma_renyi = std::stod(next_str());
        else if (arg == "--inv-w") rc.inv_w = std::stod(next_str());
        else if (arg == "--prefix-inv-w") rc.prefix_inv_w = std::stod(next_str());
        else if (arg == "--sharpness") rc.sharpness_w = std::stod(next_str());
        else if (arg == "--layer-renyi") rc.layer_renyi = (std::stoi(next_str()) != 0);
        else if (arg == "--kick") rc.kick_sigma = std::stod(next_str());
        else if (arg == "--seed") rc.seed = std::stoull(next_str());
        else if (arg == "--save" || arg == "--out") rc.save_json = next_str();
        else if (arg == "--save-prefix") rc.save_prefix_json = next_str();
        else if (arg == "--test-prefix") rc.test_prefix_json = next_str();
        else if (arg == "--init-prefix") rc.init_prefix_json = next_str();
        else if (arg == "--quiet") rc.quiet = true;
        else if (arg == "--pure-ste") rc.pure_ste = true;
        else if (arg == "--cegis") rc.use_cegis = (std::stoi(next_str()) != 0);
        else if (arg == "--sample-cap") rc.sample_cap = std::stoull(next_str());
    }

    if (do_gradcheck) return run_gradcheck() ? 0 : 1;

    if (!rc.test_prefix_json.empty()) {
        int pn = 0;
        Network pnet = load_network_json(rc.test_prefix_json, pn);
        if (pn > 0) rc.n = pn;
        int lp = std::min((int)pnet.size(), rc.prefix_layers);
        Network pref(pnet.begin(), pnet.begin() + lp);
        int d_rem = rc.depth - lp;
        WitnessDataset ds = build_dataset(rc.n, rc.task_mode, rc.sample_cap, rc.seed);
        PrefixImage pimg = collect_prefix_image(ds, pref, lp);
        std::cout << "[TestPrefix] file=" << rc.test_prefix_json << " N=" << rc.n
                  << " P=" << lp << " d_rem=" << d_rem << " sym=" << rc.sym
                  << " |Im(P)|=" << pimg.unsorted_states.size()
                  << " (total=" << pimg.total_unique_states << ", mid=" << pimg.middle_slice_states << ")\n";
        SatResult sr = solve_suffix_cadical(
            rc.n, d_rem, rc.task_mode, rc.sym, pimg.unsorted_states,
            rc.sat_timeout_s, rc.core_feedback, rc.use_cegis, rc.seed
        );
        std::cout << "[TestPrefix] status=" << (sr.status == 10 ? "SAT" : (sr.status == 20 ? "UNSAT" : "TIMEOUT"))
                  << " rounds=" << sr.cegis_rounds << " core=" << sr.unsat_core_states.size()
                  << " time=" << std::fixed << std::setprecision(3) << sr.elapsed_s << "s\n";
        if (sr.status == 10) {
            Network full_net = pref;
            for (auto& l : sr.suffix) full_net.push_back(std::move(l));
            auto ver = mine_failing_witnesses(ds, full_net, 16, 999);
            std::cout << "[TestPrefix] 0-1 Verification: failing=" << ver.failing_count
                      << " / " << ds.total_inputs << (ds.exhaustive ? " (EXHAUSTIVE)" : " (SAMPLED)") << "\n";
            if (ver.failing_count == 0 && !rc.save_json.empty()) save_network_json(rc.save_json, rc.n, full_net);
        }
        return (sr.status == 10) ? 0 : 2;
    }

    if (do_ablation) {
        std::cout << "=== UNSAT-Core -> STE Feedback Ablation (N=" << rc.n << ", D=" << rc.depth
                  << ", P=" << rc.prefix_layers << ", sym=" << rc.sym << ", seeds=" << ablation_seeds << ") ===\n";
        for (int core_mode : {0, 1}) {
            int solved = 0;
            double sum_time = 0.0, sum_sat = 0.0, sum_steps = 0.0, sum_core = 0.0;
            size_t min_im = std::numeric_limits<size_t>::max();
            for (int s = 1; s <= ablation_seeds; ++s) {
                RunConfig r = rc;
                r.core_feedback = (core_mode == 1);
                r.seed = (uint64_t)s * 1337ULL + 7ULL;
                r.quiet = true;
                if (core_mode == 1 && !rc.save_json.empty() && solved == 0) r.save_json = rc.save_json;
                else r.save_json.clear();
                auto m = run_engine(r);
                if (m.solved) solved++;
                sum_time += m.elapsed_s;
                sum_sat += m.sat_calls;
                sum_steps += m.steps;
                sum_core += m.avg_core_size;
                min_im = std::min(min_im, m.best_prefix_states);
            }
            std::cout << "  core_feedback=" << core_mode
                      << " | solved=" << solved << "/" << ablation_seeds
                      << " | avg_time=" << std::fixed << std::setprecision(3) << (sum_time / ablation_seeds) << "s"
                      << " | avg_steps=" << std::setprecision(1) << (sum_steps / ablation_seeds)
                      << " | avg_sat_calls=" << (sum_sat / ablation_seeds)
                      << " | avg_core=" << (sum_core / ablation_seeds)
                      << " | min_|Im(P)|=" << min_im << "\n";
        }
        return 0;
    }

    auto rm = run_engine(rc);
    std::cout << "[Summary] N=" << rc.n << " D=" << rc.depth << " P=" << rc.prefix_layers
              << " solved=" << (rm.solved ? "YES" : "NO")
              << " steps=" << rm.steps
              << " sat_calls=" << rm.sat_calls
              << " unsat=" << rm.sat_unsat
              << " timeout=" << rm.sat_timeout
              << " avg_core=" << std::fixed << std::setprecision(1) << rm.avg_core_size
              << " best_|Im(P)|=" << rm.best_prefix_states
              << " (mid=" << rm.best_middle_slice << ")"
              << " best_fail=" << rm.best_failing
              << " time=" << std::setprecision(3) << rm.elapsed_s << "s\n";
    return rm.solved ? 0 : 2;
}
