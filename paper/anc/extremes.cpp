// g++ -O3 -std=c++20 extremes.cpp -o /tmp/extremes
// Generate all middle instances from the two-sided (4,9,14) constraints.
// See Tomar, doi:10.5281/zenodo.24803196 section 23.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using List = vector<int>;
using Net = vector<pair<int, int>>;
void check(bool b) {
  if (!b)
    throw runtime_error("failed consistency check");
}
vector<Net> matchings(List v) {
  if (v.empty())
    return {Net()};
  vector<Net> ans;
  int x = v.back();
  v.pop_back();
  for (int y : v) {
    List r = v;
    erase(r, y);
    for (Net m : matchings(r)) {
      m.push_back(minmax(x, y));
      ans.push_back(m);
    }
  }
  return ans;
}
List winners(const Net &m, int hi) {
  List v;
  for (auto [i, j] : m)
    v.push_back(hi ? j : i);
  return v;
}
Net join(Net a, const Net &b) {
  a.insert(a.end(), b.begin(), b.end());
  return a;
}
// Perfect trees on pairs 0..7, modulo automorphisms of the fixed tree.
// Encode a hierarchy as the sorted list of descendant bitmasks.
List hierarchy(const List &order, int flip) {
  List h;
  for (int k : {2, 4, 8})
    for (int i = 0; i < 8; i += k) {
      int mask = 0;
      for (int j = i; j < i + k; j++) {
        int x = order[j];
        for (int level = 0; level < 3; level++)
          if (flip >> ((8 >> (level + 1)) - 1 + (x >> (level + 1))) & 1)
            x ^= 1 << level;
        mask |= 1 << x;
      }
      h.push_back(mask);
    }
  sort(h.begin(), h.end());
  return h;
}
vector<List> representatives() {
  List v = {0, 1, 2, 3, 4, 5, 6, 7};
  set<List> seen;
  vector<List> reps;
  do {
    if (seen.count(hierarchy(v, 0)))
      continue;
    reps.push_back(v);
    for (int f = 0; f < 128; f++)
      seen.insert(hierarchy(v, f));
  } while (next_permutation(v.begin(), v.end()));
  check(seen.size() == 315 && reps.size() == 16);
  return reps;
}
using State = pair<int, int>; // mask of extremal keys, cost already incurred
using States = vector<State>;
States advance_set(const States &in, const Net &net, bool hi) {
  static int best[65536] = {};
  List found;
  for (auto [m, c] : in) {
    for (auto [i, j] : net) {
      int a = 1 << i, b = 1 << j, both = a | b, z = m & both;
      c += z != 0;
      if (z == (hi ? a : b))
        m ^= both;
    }
    if (!best[m])
      found.push_back(m);
    best[m] = max(best[m], c + 1);
  }
  States out;
  for (int m : found) {
    out.emplace_back(m, best[m] - 1);
    best[m] = 0;
  }
  return out;
}
vector<Net> completions(List v, int extra, bool hi) {
  vector<Net> out;
  for (auto a : matchings(v)) {
    auto w = winners(a, hi);
    w.push_back(extra);
    for (auto b : matchings(w))
      out.push_back(join(join(a, b), matchings(winners(b, hi)).at(0)));
  }
  check(out.size() == 45);
  return out;
}
// Compute third-value Kraft sum. On equality build the unique tree,
// checking that exactly two deepest remaining leaves are available.
bool third(const States &in, const Net &net, bool hi, Net &tree, int &mask) {
  auto out = advance_set(in, net, hi);
  int total = 0;
  int end = hi ? 0xc000 : 3;
  for (auto [m, c] : out) {
    check((m & end) == end && popcount(unsigned(m)) == 3 && c < 24);
    total += 1 << c;
  }
  if (total > (1 << 14))
    return false;
  check(total == (1 << 14));
  mask = 0;
  vector<pair<int, int>> q;
  for (auto [m, c] : out) {
    mask |= m ^ end;
    q.emplace_back(c, countr_zero(unsigned(m ^ end)));
  }
  while (q.size() > 1) {
    sort(q.begin(), q.end());
    check(q[0].first == q[1].first &&
          (q.size() == 2 || q[2].first > q[0].first));
    auto [a, b] = minmax(q[0].second, q[1].second);
    tree.emplace_back(a, b);
    int win = hi ? b : a, c = q[0].first + 1;
    q.erase(q.begin(), q.begin() + 2);
    q.emplace_back(c, win);
  }
  check(q[0] == make_pair(14, hi ? 13 : 2));
  return true;
}
int main(int argc, char **argv) {
  ofstream listing;
  if (argc == 2) {
    listing.open(argv[1]);
    check(bool(listing));
  }
  States triples, all;
  for (int x = 0; x < 65536; x++) {
    if (popcount(unsigned(x)) == 3)
      triples.emplace_back(x, 0);
    all.emplace_back(x, 0);
  }
  map<List, map<int, int>> histogram;
  int tried = 0, survived = 0;
  for (auto rep : representatives()) {
    Net g0;
    for (int i = 0; i < 16; i += 2)
      g0.emplace_back(i, i + 1);
    List both;
    array<List, 2> six;
    int extra[2] = {};
    for (int side : {0, 1}) {
      List v;
      for (int i = 0; i < 8; i++)
        v.push_back(side ? 2 * i + 1 : 2 * rep[i]);
      while (v.size() > 1) {
        Net m;
        for (int i = 0; i < int(v.size()); i += 2)
          m.push_back(minmax(v[i], v[i + 1]));
        g0 = join(g0, m);
        for (int x : winners(m, !side)) {
          if (v.size() == 8)
            both.push_back(x);
          else if (v.size() == 4)
            six[side].push_back(x);
          else
            extra[side] = x;
        }
        v = winners(m, side);
      }
    }
    auto base = advance_set(all, g0, true);
    auto high = advance_set(triples, g0, true),
         low = advance_set(triples, g0, false);
    for (auto s : matchings(both)) {
      array<vector<Net>, 2> options;
      for (int side : {0, 1}) {
        List v = six[side];
        for (int i : winners(s, side))
          v.push_back(i);
        options[side] = completions(v, extra[side], side);
      }
      auto h = advance_set(high, s, true), l = advance_set(low, s, false);
      auto base1 = advance_set(base, s, true);
      for (auto &a : options[0])
        for (auto &b : options[1]) {
          tried++;
          Net r = join(a, b), g2;
          int x, y;
          if (!third(h, r, true, g2, x) || !third(l, r, false, g2, y))
            continue;
          check(!(x & y));
          survived++;
          int k = int(g0.size() + s.size() + r.size() + g2.size());
          auto mid = advance_set(base1, join(r, g2), true);
          List key;
          for (auto [m, c] : mid)
            key.push_back((m >> 3) & 1023);
          sort(key.begin(), key.end());
          key.erase(unique(key.begin(), key.end()), key.end());
          histogram[key][k]++;
          if (listing.is_open()) {
            for (auto [i, j] : join(join(g0, s), join(r, g2)))
              listing << 16 * i + j << " ";
            listing << -1;
            for (int m : key)
              listing << " " << m;
            listing << "\n";
          }
        }
    }
  }
  cerr << tried << " prefixes, " << survived << " survivors, "
       << histogram.size() << " supports\n";
  check(tried == 3402000 && survived == 17334 && histogram.size() == 648);
  for (auto &[key, counts] : histogram) {
    for (int k : {42, 43, 44})
      cout << counts[k] << " ";
    for (int m : key)
      cout << m << " ";
    cout << "\n";
  }
}
