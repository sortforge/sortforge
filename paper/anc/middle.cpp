// g++ -O3 -std=c++20 middle.cpp -o /tmp/middle
// stdin: rows from extremes.cpp. Each mask is one binary input.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Set = u16string;
array<unordered_map<Set, int>, 11> bounds;
unordered_map<Set, int> upper;
void check(bool b) {
  if (!b)
    throw runtime_error("failed consistency check");
}
// Any coordinate permutation gives an equivalent problem. No need for
// canonical labeling: a missed identification just costs extra work.
Set relabel(int n, const Set &X) {
  int count[10] = {}, p[10], dst[10];
  for (unsigned x : X)
    while (x) {
      count[countr_zero(x)]++;
      x &= x - 1;
    }
  for (int j = 0; j < n; j++)
    p[j] = j;
  sort(p, p + n, [&](int a, int b) {
    return count[a] != count[b] ? count[a] < count[b] : a < b;
  });
  for (int j = 0; j < n; j++)
    dst[p[j]] = 1 << j;
  Set r;
  r.reserve(X.size());
  for (unsigned x : X) {
    int y = 0;
    while (x) {
      y |= dst[countr_zero(x)];
      x &= x - 1;
    }
    r.push_back(y);
  }
  sort(r.begin(), r.end());
  return r;
}
int huffman(vector<int> v) {
  if (v.empty())
    return 0;
  while (v.size() > 1) {
    sort(v.rbegin(), v.rend());
    v.pop_back();
    v.back()++;
  }
  return v[0];
}
bool done(int n, const Set &X) {
  if (int(X.size()) > n + 1)
    return false;
  unsigned seen = 0;
  for (unsigned x : X) {
    unsigned s = 1u << popcount(x);
    if (seen & s)
      return false;
    seen |= s;
  }
  return true;
}
int bound(int n, const Set &X) {
  if (done(n, X))
    return 0;
  auto &memo = bounds[n];
  auto it = memo.find(X);
  if (it != memo.end())
    return it->second;
  int b = 0;
  for (int flip : {0, (1 << n) - 1}) {
    vector<int> cost;
    for (int bit = 1; bit < 1 << n; bit *= 2)
      if (binary_search(X.begin(), X.end(), flip ^ bit)) {
        Set core;
        for (int x : X)
          if ((x ^ flip) & bit)
            core.push_back((x & (bit - 1)) | ((x >> 1) & -bit));
        cost.push_back(bound(n - 1, relabel(n - 1, core)));
      }
    b = max(b, huffman(cost));
  }
  return memo[X] = b;
}
Set step(const Set &X, int a, int b) {
  int mask = a | b;
  bool lo = false, hi = false;
  for (int x : X) {
    lo |= (x & mask) == a;
    hi |= (x & mask) == b;
  }
  if (!lo || !hi)
    return {};
  Set r;
  r.reserve(X.size());
  for (int x : X)
    r.push_back((x & mask) == a ? x ^ mask : x);
  sort(r.begin(), r.end());
  r.erase(unique(r.begin(), r.end()), r.end());
  return r;
}
bool exclude(int n, const Set &X, int budget) {
  if (bound(n, X) > budget)
    return true;
  if (done(n, X))
    return false;
  auto it = upper.find(X);
  if (it != upper.end() && it->second <= budget)
    return false;
  for (int a = 1; a < 1 << n; a *= 2)
    for (int b = a * 2; b < 1 << n; b *= 2) {
      Set r = step(X, a, b);
      if (!r.empty() && !exclude(n, relabel(n, r), budget - 1)) {
        upper[X] = budget;
        return false;
      }
    }
  bounds[n][X] = budget + 1;
  return true;
}
// Enumerate completions modulo adjacent swaps of disjoint gates.
// Each postponed alternative sleeps until a gate touches one of its wires.
void enumerate(const Set &X, int budget, vector<int> &path, uint64_t asleep,
               int row) {
  if (done(10, X)) {
    check(budget == 0);
    cout << row;
    for (int gate : path)
      cout << " " << gate;
    cout << "\n";
    return;
  }
  int index = 0;
  for (int i = 0; i < 10; i++)
    for (int j = i + 1; j < 10; j++) {
      uint64_t bit = uint64_t(1) << index++;
      if (asleep & bit)
        continue;
      Set r = step(X, 1 << i, 1 << j);
      if (r.empty() || exclude(10, relabel(10, r), budget - 1))
        continue;
      uint64_t kept = asleep;
      int l = 0;
      for (int a = 0; a < 10; a++)
        for (int b = a + 1; b < 10; b++) {
          if (i == a || i == b || j == a || j == b)
            kept &= ~(uint64_t(1) << l);
          l++;
        }
      path.push_back(16 * (i + 3) + j + 3);
      enumerate(r, budget - 1, path, kept, row);
      path.pop_back();
      asleep |= bit;
    }
}
int main(int argc, char **argv) {
  bool classify = argc == 2 && string(argv[1]) == "--classify";
  string row;
  map<Set, int> tasks;
  vector<pair<Set, int>> original;
  int total = 0;
  while (getline(cin, row)) {
    istringstream in(row);
    int a, b, c, x;
    check(bool(in >> a >> b >> c));
    Set X;
    while (in >> x)
      X.push_back(x);
    total += a + b + c;
    check((a > 0) + (b > 0) + (c > 0) == 1);
    original.emplace_back(X, a ? 18 : b ? 17 : 16);
    X = relabel(10, X);
    tasks[X] = max(tasks[X], a ? 17 : b ? 16 : 15);
  }
  check(original.size() == 648 && total == 17334);
  int i = 0;
  for (auto &[X, k] : tasks) {
    if (bound(10, X) > k)
      continue;
    check(exclude(10, X, k));
    i++;
  }
  cerr << tasks.size() << " verified, " << i << " needed branching\n";
  if (!classify)
    return 0;
  int good = 0;
  for (int id = 0; id < int(original.size()); id++) {
    auto &[X, k] = original[id];
    if (exclude(10, relabel(10, X), k))
      continue;
    vector<int> path;
    enumerate(X, k, path, 0, id);
    good++;
    cout.flush();
  }
  cerr << good << " completable supports\n";
}
