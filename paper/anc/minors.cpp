// Read one circuit per line from classes.py. Exhaust all deletions of one
// or two maxima and all straight and crossed bypasses of one surviving gate.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <vector>
using namespace std;
using Net = vector<pair<int, int>>;
using Word = uint64_t;
using Batch = array<Word, 16>;
void check(bool b) {
  if (!b)
    throw runtime_error("invalid circuit or input");
}
inline void gate(Batch &x, pair<int, int> g) {
  auto [i, j] = g;
  Word a = x[i], b = x[j];
  x[i] = a & b;
  x[j] = a | b;
}
// Delete k paths. Track the physical labels of the surviving wires even
// when their ordering changes. The first output of every surviving gate is low.
Net minor_net(const Net &src, int pins) {
  Net small;
  int live[16], n = 0;
  for (int i = 0; i < 16; i++)
    live[i] = pins >> i & 1 ? -1 : n++;
  for (auto [i, j] : src) {
    if (live[i] < 0)
      swap(live[i], live[j]);
    else if (live[j] >= 0)
      small.emplace_back(live[i], live[j]);
  }
  check(int(small.size()) == (n == 14 ? 51 : 56));
  return small;
}
struct Checker {
  int n;
  vector<Batch> inputs, expected;
  Batch chain{};
  explicit Checker(int n) : n(n) {
    int rows = 1 << n;
    inputs.resize(rows / 64);
    expected.resize(rows / 64);
    for (int i = 0; i < rows; i++) {
      unsigned x = (i * 40503u) & (rows - 1);
      Word col = Word(1) << (i % 64);
      for (int j = 0; j < n; j++) {
        if (x >> j & 1)
          inputs[i / 64][j] |= col;
        if (popcount(x) > j)
          expected[i / 64][j] |= col;
      }
    }
    for (int j = 0; j < n; j++)
      chain[j] = ~Word(0) << (j + 1);
  }
  bool works(const Net &net, int skip, bool cross) const {
    auto run = [&](Batch x) {
      for (int t = 0; t < skip; t++)
        gate(x, net[t]);
      if (cross) {
        auto [a, b] = net[skip];
        swap(x[a], x[b]);
      }
      for (int t = skip + 1; t < int(net.size()); t++)
        gate(x, net[t]);
      return x;
    };
    Batch result = run(chain);
    int rank[16];
    for (int j = 0; j < n; j++) {
      rank[j] = countr_zero(result[j]) - 1;
      check(0 <= rank[j] && rank[j] < n);
    }
    for (size_t t = 0; t < inputs.size(); t++) {
      Batch x = run(inputs[t]);
      for (int j = 0; j < n; j++)
        if (x[j] != expected[t][rank[j]])
          return false;
    }
    return true;
  }
};
// It suffices to check high paths. classes.py verifies closure under duality.
int costs(const Net &net, const vector<int> &masks) {
  int heavy = 0;
  for (int m : masks) {
    int k = popcount(unsigned(m)), c = 0;
    for (auto [i, j] : net) {
      int a = 1 << i, b = 1 << j, z = m & (a | b);
      c += z != 0;
      if (z == a)
        m ^= a | b;
    }
    check(m == (65536 - (1 << (16 - k))));
    if (k == 4) {
      check(c == 19 || c == 20);
      heavy += c == 20;
    } else
      check(c == array{0, 4, 9, 14, 0, 24}[k]);
  }
  return heavy;
}
int main() {
  vector<Net> nets;
  string row;
  while (getline(cin, row)) {
    istringstream in(row);
    int g;
    Net net;
    while (in >> g) {
      check(g >= 0 && g < 256 && g / 16 < g % 16);
      net.emplace_back(g / 16, g % 16);
    }
    check(net.size() == 60);
    nets.push_back(net);
  }
  check(nets.size() == 7000);
  Checker one(15), two(14);
  vector<int> masks, heavy(nets.size());
  for (unsigned i = 1; i < 65536; i++)
    if (popcount(i) <= 5)
      masks.push_back(i);
  long long tried = 0, passed = 0;
#pragma omp parallel for schedule(dynamic) reduction(+ : tried, passed)
  for (int id = 0; id < int(nets.size()); id++) {
    heavy[id] = costs(nets[id], masks);
    // Members of the same initial pair give identical minors up to relabeling.
    for (int j = 0; j < 16; j += 2)
      check(nets[id][j / 2] == make_pair(j, j + 1));
    for (int a = 0; a < 16; a += 2)
      for (int b = a; b < 16; b++) {
        if (b % 2 && b != a + 1)
          continue;
        int pins = (1 << a) | (1 << b);
        Net m = minor_net(nets[id], pins);
        auto &test = a == b ? one : two;
        // Positive control: retain every gate before testing bypasses.
        check(test.works(m, -1, false));
        for (int i = 0; i < int(m.size()); i++)
          for (bool swap : {false, true}) {
            tried++;
            if (test.works(m, i, swap)) {
              passed++;
#pragma omp critical
              cout << id << " " << a << " " << b << " " << i << " " << swap
                   << endl;
            }
          }
      }
  }
  cerr << tried << " bypasses checked, " << passed << " sort\n";
  check(tried == 31976000 && passed == 0);
  map<int, int> hist;
  for (int x : heavy)
    hist[x]++;
  for (auto [x, c] : hist)
    cerr << x << " four-key placements of cost 20 in " << c << " classes\n";
}
