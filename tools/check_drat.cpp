// Clean-room independent RUP/DRAT proof checker for DIMACS CNF + ASCII DRAT proofs.
// Verifies every added clause via Reverse Unit Propagation (RUP) with 2-watched literals,
// falling back to full Resolution Asymmetric Tautology (RAT) on the pivot literal,
// and succeeds ONLY when the empty clause (0) is derived and verified.

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>

struct Clause {
    std::vector<int> lits;
    bool deleted = false;
    uint64_t hash = 0;
};

static inline uint64_t hash_clause(const std::vector<int>& sorted_lits) {
    uint64_t h = 14695981039346656037ULL;
    for (int l : sorted_lits) {
        h ^= (uint64_t)(uint32_t)l;
        h *= 1099511628211ULL;
    }
    return h;
}

class DratChecker {
public:
    int max_var = 0;
    std::vector<Clause> clauses;
    // watch[lit_idx] -> list of clause indices
    std::vector<std::vector<int>> watches;
    std::vector<int8_t> assign; // 0 = unassigned, 1 = true, -1 = false
    std::vector<int> trail;
    // Hash -> list of clause indices (for O(1) deletion lookup)
    std::unordered_map<uint64_t, std::vector<int>> by_hash;
    // Unit clauses active in DB
    std::vector<int> unit_clauses;
    bool has_empty = false;

    inline int lit_idx(int l) const { return (std::abs(l) << 1) | (l < 0 ? 1 : 0); }

    void ensure_var(int v) {
        if (v > max_var) {
            max_var = v;
            watches.resize((max_var + 1) * 2);
            assign.resize(max_var + 1, 0);
        }
    }

    inline int8_t val(int l) const {
        int v = std::abs(l);
        if (v > max_var) return 0;
        int8_t a = assign[v];
        return l > 0 ? a : (int8_t)(-a);
    }

    inline bool enqueue(int l) {
        int8_t cur = val(l);
        if (cur == 1) return true;
        if (cur == -1) return false;
        int v = std::abs(l);
        assign[v] = l > 0 ? 1 : -1;
        trail.push_back(l);
        return true;
    }

    void backtrack(size_t mark) {
        while (trail.size() > mark) {
            int l = trail.back();
            trail.pop_back();
            assign[std::abs(l)] = 0;
        }
    }

    bool propagate(size_t qhead) {
        while (qhead < trail.size()) {
            int p = trail[qhead++];
            int neg_p = -p;
            auto& wl = watches[lit_idx(neg_p)];
            size_t j = 0;
            bool conflict = false;
            for (size_t i = 0; i < wl.size(); ++i) {
                int cid = wl[i];
                Clause& cl = clauses[cid];
                if (cl.deleted) continue;
                if (conflict) {
                    wl[j++] = cid;
                    continue;
                }
                if (cl.lits[0] == neg_p) std::swap(cl.lits[0], cl.lits[1]);
                if (val(cl.lits[0]) == 1) {
                    wl[j++] = cid;
                    continue;
                }
                bool found = false;
                for (size_t k = 2; k < cl.lits.size(); ++k) {
                    if (val(cl.lits[k]) != -1) {
                        std::swap(cl.lits[1], cl.lits[k]);
                        watches[lit_idx(cl.lits[1])].push_back(cid);
                        found = true;
                        break;
                    }
                }
                if (found) continue;
                wl[j++] = cid;
                if (!enqueue(cl.lits[0])) {
                    conflict = true;
                }
            }
            wl.resize(j);
            if (conflict) return false;
        }
        return true;
    }

    // Check if assuming all literals in `neg_assump` false leads to a conflict via BCP
    bool check_rup_with_assumptions(const std::vector<int>& cl_lits) {
        if (has_empty) return true;
        size_t mark = trail.size();
        // First enqueue active unit clauses
        for (int cid : unit_clauses) {
            if (clauses[cid].deleted) continue;
            if (!enqueue(clauses[cid].lits[0])) {
                backtrack(mark);
                return true;
            }
        }
        for (int l : cl_lits) {
            if (!enqueue(-l)) {
                backtrack(mark);
                return true;
            }
        }
        bool ok = propagate(mark);
        backtrack(mark);
        return !ok;
    }

    bool check_rat(const std::vector<int>& cl_lits) {
        if (cl_lits.empty()) return false;
        int pivot = cl_lits[0];
        int neg_pivot = -pivot;
        for (size_t cid = 0; cid < clauses.size(); ++cid) {
            const Clause& d = clauses[cid];
            if (d.deleted) continue;
            bool has_neg = false;
            for (int l : d.lits) {
                if (l == neg_pivot) {
                    has_neg = true;
                    break;
                }
            }
            if (!has_neg) continue;
            // Build resolvent C U (D \ {neg_pivot})
            std::vector<int> res = cl_lits;
            bool taut = false;
            for (int l : d.lits) {
                if (l == neg_pivot) continue;
                bool dup = false;
                for (int x : res) {
                    if (x == l) { dup = true; break; }
                    if (x == -l) { taut = true; break; }
                }
                if (taut) break;
                if (!dup) res.push_back(l);
            }
            if (taut) continue;
            if (!check_rup_with_assumptions(res)) return false;
        }
        return true;
    }

    void add_clause_raw(std::vector<int> lits) {
        for (int l : lits) ensure_var(std::abs(l));
        // Deduplicate & check tautology
        std::vector<int> sorted = lits;
        std::sort(sorted.begin(), sorted.end());
        sorted.erase(std::unique(sorted.begin(), sorted.end()), sorted.end());
        for (size_t i = 0; i + 1 < sorted.size(); ++i) {
            if (sorted[i] == -sorted[i + 1]) return; // tautology
        }
        // Preserve original first literal (pivot) at index 0 for RAT consistency,
        // store sorted hash for deletion lookup.
        std::vector<int> clean;
        clean.reserve(sorted.size());
        for (int l : lits) {
            if (std::find(clean.begin(), clean.end(), l) == clean.end()) clean.push_back(l);
        }
        int cid = (int)clauses.size();
        uint64_t h = hash_clause(sorted);
        Clause cl;
        cl.lits = std::move(clean);
        cl.deleted = false;
        cl.hash = h;
        if (cl.lits.empty()) {
            has_empty = true;
        } else if (cl.lits.size() == 1) {
            unit_clauses.push_back(cid);
        } else {
            watches[lit_idx(cl.lits[0])].push_back(cid);
            watches[lit_idx(cl.lits[1])].push_back(cid);
        }
        clauses.push_back(std::move(cl));
        by_hash[h].push_back(cid);
    }

    void delete_clause(const std::vector<int>& lits) {
        std::vector<int> sorted = lits;
        std::sort(sorted.begin(), sorted.end());
        sorted.erase(std::unique(sorted.begin(), sorted.end()), sorted.end());
        uint64_t h = hash_clause(sorted);
        auto it = by_hash.find(h);
        if (it == by_hash.end()) return;
        for (int cid : it->second) {
            if (clauses[cid].deleted || clauses[cid].lits.size() != sorted.size()) continue;
            std::vector<int> s2 = clauses[cid].lits;
            std::sort(s2.begin(), s2.end());
            if (s2 == sorted) {
                clauses[cid].deleted = true;
                return;
            }
        }
    }
};

static bool load_cnf(const char* path, DratChecker& chk) {
    FILE* f = std::fopen(path, "r");
    if (!f) return false;
    char buf[4096];
    std::vector<int> cur;
    while (std::fgets(buf, sizeof(buf), f)) {
        char* p = buf;
        while (*p == ' ' || *p == '\t') ++p;
        if (*p == 'c' || *p == 'p' || *p == '\0' || *p == '\n' || *p == '\r') continue;
        while (*p) {
            char* end = nullptr;
            long v = std::strtol(p, &end, 10);
            if (end == p) break;
            p = end;
            if (v == 0) {
                chk.add_clause_raw(cur);
                cur.clear();
            } else {
                cur.push_back((int)v);
            }
        }
    }
    std::fclose(f);
    return true;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        std::fprintf(stderr, "Usage: %s <file.cnf> <file.drat>\n", argv[0]);
        return 2;
    }
    DratChecker chk;
    if (!load_cnf(argv[1], chk)) {
        std::fprintf(stderr, "ERROR: cannot open CNF %s\n", argv[1]);
        return 2;
    }
    FILE* f = std::fopen(argv[2], "r");
    if (!f) {
        std::fprintf(stderr, "ERROR: cannot open DRAT %s\n", argv[2]);
        return 2;
    }
    std::string line;
    char chunk[8192];
    uint64_t step = 0, rup_ok = 0, rat_ok = 0, del_ok = 0;
    bool derived_empty = chk.has_empty;

    auto process_line = [&](const std::string& ln) -> bool {
        const char* p = ln.c_str();
        while (*p == ' ' || *p == '\t') ++p;
        if (*p == '\0' || *p == '\n' || *p == '\r' || *p == 'c') return true;
        bool is_del = false;
        if (*p == 'd' && (p[1] == ' ' || p[1] == '\t')) {
            is_del = true;
            p += 2;
        }
        std::vector<int> lits;
        bool saw_zero = false;
        while (*p) {
            char* end = nullptr;
            long v = std::strtol(p, &end, 10);
            if (end == p) break;
            p = end;
            if (v == 0) { saw_zero = true; break; }
            lits.push_back((int)v);
        }
        if (!saw_zero) return true;
        if (is_del) {
            chk.delete_clause(lits);
            ++del_ok;
            return true;
        }
        ++step;
        for (int l : lits) chk.ensure_var(std::abs(l));
        if (chk.check_rup_with_assumptions(lits)) {
            ++rup_ok;
        } else if (chk.check_rat(lits)) {
            ++rat_ok;
        } else {
            std::fprintf(stderr, "FAIL: step %llu failed RUP and RAT in %s\n",
                         (unsigned long long)step, argv[2]);
            return false;
        }
        if (lits.empty()) {
            derived_empty = true;
        }
        chk.add_clause_raw(std::move(lits));
        return true;
    };

    while (std::fgets(chunk, sizeof(chunk), f)) {
        line += chunk;
        if (!line.empty() && line.back() == '\n') {
            if (!process_line(line)) {
                std::fclose(f);
                return 1;
            }
            line.clear();
            if (derived_empty) break;
        }
    }
    if (!line.empty() && !derived_empty) {
        if (!process_line(line)) {
            std::fclose(f);
            return 1;
        }
    }
    std::fclose(f);

    if (!derived_empty) {
        std::fprintf(stderr, "FAIL: empty clause never derived in %s\n", argv[2]);
        return 1;
    }
    std::printf("VERIFIED %s (steps=%llu, rup=%llu, rat=%llu, del=%llu)\n",
                argv[2], (unsigned long long)step, (unsigned long long)rup_ok,
                (unsigned long long)rat_ok, (unsigned long long)del_ok);
    return 0;
}
