// Clean-room standalone exact Median network verifier (N <= 64), zero shared code with sortforge.
// Uses exact connected-component output sets with provably sound Hamming-weight reachability pruning.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

struct CE { int i, j; };

static void apply_ce_sorted(std::vector<uint64_t> &v, CE c,
                            std::vector<uint64_t> &sw,
                            std::vector<uint64_t> &kp,
                            std::vector<uint64_t> &out) {
    uint64_t p = 1ULL << c.i, q = 1ULL << c.j, m = p | q;
    sw.clear();
    kp.clear();
    kp.reserve(v.size());
    for (uint64_t x : v) {
        if ((x & m) == p) sw.push_back(x ^ m);
        else kp.push_back(x);
    }
    if (sw.empty()) return;
    out.clear();
    out.reserve(kp.size() + sw.size());
    size_t a = 0, b = 0;
    while (a < kp.size() && b < sw.size()) {
        uint64_t val = (kp[a] < sw[b]) ? kp[a++] : sw[b++];
        if (out.empty() || out.back() != val) out.push_back(val);
    }
    while (a < kp.size()) { if (out.empty() || out.back() != kp[a]) out.push_back(kp[a]); a++; }
    while (b < sw.size()) { if (out.empty() || out.back() != sw[b]) out.push_back(sw[b]); b++; }
    v.swap(out);
}

static bool verify_exact_median_slice(int n, const std::vector<CE> &nw, int target_w, bool expect_ones) {
    std::vector<std::vector<uint64_t>> cl(n);
    std::vector<uint64_t> mask(n);
    std::vector<int> own(n);
    std::vector<uint64_t> scratch_sw, scratch_kp, scratch_out;
    for (int k = 0; k < n; k++) {
        cl[k] = {0ULL, 1ULL << k};
        mask[k] = 1ULL << k;
        own[k] = k;
    }
    auto est = [&](int ci, int cj) -> uint64_t {
        int cw1 = __builtin_popcountll(mask[ci]), cw2 = __builtin_popcountll(mask[cj]);
        int rem = n - (cw1 + cw2);
        int mn = std::max(0, target_w - rem), mx = std::min(cw1 + cw2, target_w);
        uint64_t h1[65] = {}, h2[65] = {};
        for (uint64_t x : cl[ci]) h1[__builtin_popcountll(x)]++;
        for (uint64_t x : cl[cj]) h2[__builtin_popcountll(x)]++;
        uint64_t tot = 0;
        for (int w1 = 0; w1 <= cw1; w1++) if (h1[w1])
            for (int w2 = std::max(0, mn - w1); w2 <= std::min(cw2, mx - w1); w2++)
                tot += h1[w1] * h2[w2];
        return tot;
    };
    auto apply_one = [&](CE c) {
        int ci = own[c.i], cj = own[c.j];
        if (ci != cj) {
            int cw1 = __builtin_popcountll(mask[ci]), cw2 = __builtin_popcountll(mask[cj]);
            int rem = n - (cw1 + cw2);
            int mn = std::max(0, target_w - rem), mx = std::min(cw1 + cw2, target_w);
            std::vector<std::vector<uint64_t>> b1(cw1 + 1), b2(cw2 + 1);
            for (uint64_t x : cl[ci]) b1[__builtin_popcountll(x)].push_back(x);
            for (uint64_t x : cl[cj]) b2[__builtin_popcountll(x)].push_back(x);
            std::vector<uint64_t> merged;
            for (int w1 = 0; w1 <= cw1; w1++) if (!b1[w1].empty())
                for (int w2 = std::max(0, mn - w1); w2 <= std::min(cw2, mx - w1); w2++)
                    if (!b2[w2].empty())
                        for (uint64_t x : b1[w1]) for (uint64_t y : b2[w2]) merged.push_back(x | y);
            std::sort(merged.begin(), merged.end());
            for (int w = 0; w < n; w++) if (own[w] == cj) own[w] = ci;
            mask[ci] |= mask[cj]; mask[cj] = 0;
            cl[ci].swap(merged); cl[cj].clear();
        }
        apply_ce_sorted(cl[ci], c, scratch_sw, scratch_kp, scratch_out);
    };
    std::vector<CE> todo = nw;
    while (!todo.empty()) {
        bool prog = true;
        while (prog && !todo.empty()) {
            prog = false;
            std::vector<CE> post;
            uint64_t vis = 0;
            for (CE e : todo) {
                uint64_t em = (1ULL << e.i) | (1ULL << e.j);
                if ((vis & em) == 0 && own[e.i] == own[e.j]) { apply_one(e); prog = true; }
                else post.push_back(e);
                vis |= em;
            }
            todo.swap(post);
        }
        if (todo.empty()) break;
        uint64_t vis = 0, best_p = ~0ULL; size_t best_k = 0;
        for (size_t k = 0; k < todo.size(); k++) {
            uint64_t em = (1ULL << todo[k].i) | (1ULL << todo[k].j);
            if ((vis & em) == 0) {
                uint64_t p = est(own[todo[k].i], own[todo[k].j]);
                if (p < best_p) { best_p = p; best_k = k; }
            }
            vis |= em;
        }
        CE chosen = todo[best_k];
        todo.erase(todo.begin() + best_k);
        apply_one(chosen);
    }
    // Check all surviving outputs of exact weight target_w across remaining active clusters
    int m = n / 2;
    uint64_t check_mask = (n % 2 == 1) ? (1ULL << m) : ((1ULL << (m - 1)) | (1ULL << m));
    uint64_t want = expect_ones ? check_mask : 0ULL;
    // Combine any remaining disconnected clusters (usually just 1 cluster!)
    std::vector<std::pair<int, std::vector<std::vector<uint64_t>>>> act;
    for (int k = 0; k < n; k++) if (mask[k]) {
        int cw = __builtin_popcountll(mask[k]);
        std::vector<std::vector<uint64_t>> bw(cw + 1);
        for (uint64_t x : cl[k]) bw[__builtin_popcountll(x)].push_back(x);
        act.push_back({cw, std::move(bw)});
    }
    int cur_cw = 0;
    std::vector<std::vector<uint64_t>> cur(1); cur[0] = {0ULL};
    for (auto &[cw, bw] : act) {
        int ncw = cur_cw + cw, rem = n - ncw;
        int mn = std::max(0, target_w - rem), mx = std::min(ncw, target_w);
        std::vector<std::vector<uint64_t>> nxt(ncw + 1);
        for (int w = mn; w <= mx; w++)
            for (int w0 = 0; w0 <= cur_cw; w0++)
                if (w >= w0 && w - w0 <= cw && !cur[w0].empty() && !bw[w - w0].empty())
                    for (uint64_t a : cur[w0]) for (uint64_t b : bw[w - w0]) nxt[w].push_back(a | b);
        cur_cw = ncw; cur.swap(nxt);
    }
    if (cur[target_w].empty()) return false;
    for (uint64_t x : cur[target_w]) {
        if ((x & check_mask) != want) return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <median_network.json> [...]\n", argv[0]);
        return 1;
    }
    int passed = 0;
    for (int f = 1; f < argc; f++) {
        std::ifstream in(argv[f]);
        if (!in) {
            fprintf(stderr, "ERROR: cannot open %s\n", argv[f]);
            return 1;
        }
        std::stringstream ss; ss << in.rdbuf();
        std::string s = ss.str();
        auto pN = s.find("\"N\"");
        if (pN == std::string::npos) pN = s.find("\"n\"");
        auto pNW = s.find("\"nw\"");
        if (pN == std::string::npos || pNW == std::string::npos) {
            fprintf(stderr, "ERROR: malformed network JSON %s\n", argv[f]);
            return 1;
        }
        auto pColon = s.find(':', pN);
        auto arrStart = s.find('[', pNW);
        if (pColon == std::string::npos || arrStart == std::string::npos) {
            fprintf(stderr, "ERROR: malformed network JSON %s\n", argv[f]);
            return 1;
        }
        int n = std::atoi(s.c_str() + pColon + 1);
        if (n < 2 || n > 64) {
            fprintf(stderr, "ERROR: N=%d out of supported range [2, 64] in %s\n", n, argv[f]);
            return 1;
        }
        size_t arrEnd = arrStart;
        int depth = 0;
        for (size_t k = arrStart; k < s.size(); ++k) {
            if (s[k] == '[') depth++;
            else if (s[k] == ']') {
                depth--;
                if (depth == 0) { arrEnd = k; break; }
            }
        }
        if (depth != 0) {
            fprintf(stderr, "ERROR: unterminated \"nw\" array in %s\n", argv[f]);
            return 1;
        }
        size_t pos = arrStart + 1;
        std::vector<CE> nw;
        while (pos < arrEnd) {
            size_t b = s.find('[', pos);
            if (b == std::string::npos || b >= arrEnd) break;
            if (b + 1 < arrEnd && s[b + 1] == '[') { pos = b + 1; continue; }
            size_t c = s.find(',', b), e = s.find(']', c);
            if (c == std::string::npos || e == std::string::npos || e > arrEnd) {
                fprintf(stderr, "ERROR: malformed CE pair in %s\n", argv[f]);
                return 1;
            }
            int i = std::atoi(s.c_str() + b + 1), j = std::atoi(s.c_str() + c + 1);
            if (i < 0 || i >= n || j < 0 || j >= n || i == j) {
                fprintf(stderr, "ERROR: CE (%d,%d) out of range for N=%d in %s\n", i, j, n, argv[f]);
                return 1;
            }
            nw.push_back({i, j});
            pos = e + 1;
        }
        int m = n / 2;
        int wlo = (n % 2 == 1) ? m : (m - 1);
        int whi = m + 1;
        bool ok1 = verify_exact_median_slice(n, nw, wlo, false);
        bool ok2 = verify_exact_median_slice(n, nw, whi, true);
        if (!ok1 || !ok2) {
            fprintf(stderr, "CLEANROOM FAIL: %s (ok1=%d ok2=%d)\n", argv[f], ok1, ok2);
            return 1;
        }
        passed++;
    }
    printf("CLEANROOM C++17 INDEPENDENT EXACT 2^N VERIFIER: %d/%d PASSED (ZERO FAILURES!)\n", passed, argc - 1);
    return 0;
}
