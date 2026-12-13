"""Certificate for Polarization with a moving reserve. Python 3, no dependencies.

Run python3 -O paper/anc/polar_sweep.py to replay the checks and compare JSON.
With --emit, print the recomputed certificate without reading the saved copy.
"""
import json
import sys
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path


def check(condition, *details):
    if not condition:
        raise ArithmeticError(details)


def ceil(q):
    return -(-q.numerator // q.denominator)


def upward(q):
    scale = 10**12
    integer, fraction = divmod(ceil(q * scale), scale)
    return f"{integer}.{fraction:012}"


def prices():
    # ln 2 = 2 atanh(1/3), all discarded series terms are positive.
    ln2 = sum(Q(2, (2*i + 1)*3**(2*i+1)) for i in range(20))
    check(ln2 > Q(2, 3), "affine entropy gap")
    gamma = 1 - 1/(2*ln2)
    m = 64
    b = 1 << m
    h = b + 2*m
    d = 8*b*(h+1)
    check(b < h < 2*b, "score cap")
    delta, max_mass = Q(1, 256), Q(31, 32)
    child = (1 - delta**2 - max_mass**2)/2 - delta
    check(child >= Q(1, 64) and 1-delta >= Q(1, 2), "center movement")
    var = min(delta**2, Q(1, 2)**2 * Q(1, 64)**2)
    square_budget = 2/var
    medium = 4*square_budget
    check(square_budget == 2**17 and medium == 2**19, "two time classes")
    check(max_mass**2 > Q(1, 2) and Q(5, 4)**3 < 2, "tail potential")
    gain = Q(1, 2) - Q(1, 3)
    near = 2*(m+1)*(1+medium)/gain
    p = ((h+3*square_budget)/gamma + near)/2
    check(2*p < 4*b and d//(8*b) > h, "depth tail")

    g, J = b, 1 << (m//2)
    block = 4096*g
    A = block*J
    check(A == 2**108 and block//J >= 5, "window and reserve dimensions")
    rounds = m+2
    check(2*rounds*J <= g and J >= 8, "frozen sets and disjoint windows")
    check(block >= 4*g and 8*g <= block//2, "groups and collision drift")
    check(1-(1 << rounds) <= -b-3, "last collision cap")
    # Work in exponents to avoid forming E, K, W, or a full tree.
    ae = A.bit_length()-1
    check(2+ae-h <= -b-6, "four n/K")
    check(d >= 2*b+ae+12, "square root n")
    check(2*3 <= 8 and 2*Q(1, 64)**2 == Q(1, 2048), "local tail")
    check(d-2*b-ae-11 >= (m+32).bit_length(), "step exponent")
    check(2*(m+3) < 2**(m+16), "step family sum")
    t = ceil(Q(b+3, 4))
    check(4*t >= b+3 and 2*Q(1, 8)+Q(1, 8) < 1, "transport error")
    P = 2*rounds + Q(2*(1+132*t), J) + (1+Q(8, J))*p
    bound = Q(179434975, 10**8)
    check(P/b < bound < 2 and 4*A*P < 2**111*b, "main price")
    trials = 2**14
    check(8*Q(1, 8) == 1 and Q(1, 4)-Q(1, 8) == Q(1, 8),
          "lane progress")
    check(16+14*7 < Q(trials-7, 64), "last family sum using ln 2 < 1")
    R = 2**208
    rate = Q(179435, 100000)
    cost = bound*(R+1) + 2*trials*d + 2**111*b
    check(cost < rate*R, "padding and short phases")
    check(Q(10687130376, 2220073068) < 8, "comparison budget")

    # Equation (3) of What survives a zoom, invoked at R+1.
    log3 = Q(15849, 10000)
    check(3**log3.denominator > 2**log3.numerator, "lower log2(3)")
    r = R+1
    L = (r+1).bit_length()
    check(2**(L-1) < r+2 <= 2**L, "collector log ceiling")
    depth = 6*L+10
    a = 8*depth+20
    turns = min(r+1, ceil((r+1+2*a*(L+2))/log3))
    C = (2*(1+132*ceil(Q(a, 2))) + Q(63*turns, 16)
         + Q(1+132*ceil(Q(r+1, 4)), 2**(L-1)))
    collector = Q(2484384, 10**6)
    check(C/R < collector, "collector coefficient")
    check(4096*2**5 == 2**17 and 2*10 <= 2**5, "local handoff")
    check(2**17 <= 8*2**14 and 2*2**17 <= 2**18, "cover product")
    check(2*(1+Q(1, 2))*10 <= 2**5, "cover relabeling")
    check(224-14 == 210 and 224-18 == 206, "single gadget")
    transfer = {}
    for compressor, goal in [(370, 798947), (570, 999338)]:
        total = (1+Q(8, 4096))*(Q(compressor, 100)+rate*(1+Q(17, R)))
        check(total+collector < Q(goal, 100000), "conditional", goal)
        transfer[str(Q(compressor, 100))] = upward(total+C/R)
    return {
        "b": b, "depth": d, "sufficient_R_for_rate": R,
        "inverse_information_upper": upward(1/(2*gamma)),
        "tree_per_bit_upper": upward(p/b),
        "long_step_per_bit_upper": upward(P/b),
        "including_padding_and_finish_upper": upward(cost/R),
        "family_rate": str(rate), "collector_per_bit_upper": upward(C/R),
        "conditional_leading_rates_by_compressor": transfer,
    }


def error(x):
    return sum(x[:len(x)-sum(x)])


def gate(x, i, j):
    if x[i] > x[j]:
        x[i], x[j] = x[j], x[i]


def tree_checks():
    # Eight inputs, with one branch stopped after its second comparison.
    # An entry is (list of wire names, branch history).
    n = 8
    todo = [(list(range(n)), ())]
    leaves = []
    gates = []
    while todo:
        wires, history = todo.pop()
        if history == (1, 0) or len(wires) == 1:
            leaves.extend((i, history) for i in wires)
            continue
        gates.extend(zip(wires[::2], wires[1::2]))
        for side in range(2):
            todo.append((wires[side::2], history+(side,)))
    check(2*len(gates) == sum(len(path) for _, path in leaves), "tree work")
    words = list(product(range(2), repeat=n))
    table = []
    for word in words:
        out = list(word)
        for edge in gates:
            gate(out, *edge)
        table.append(out)
    for j in range(n+1):
        weights = [j**(n-sum(x))*(n-j)**sum(x) for x in words]
        for i, path in leaves:
            v = Q(j, n)
            for side in path:
                v = v*v if side else 2*v-v*v
            actual = sum(w for w, y in zip(weights, table) if y[i] == 0)
            check(actual == v*n**n, "tree law", i, path, j)
    return (n+1)*len(leaves)


def orientation_checks():
    # All orderings and words, including scrambled comparator ports.
    n = 6
    edges = [(4, 0), (1, 5), (3, 2), (0, 5), (4, 1), (5, 3), (2, 0)]
    count = 0
    for order in permutations(range(n)):
        names = list(order)
        physical = []
        for i, j in edges:
            physical.append(tuple(sorted((names[i], names[j]))))
            gate(names, i, j)
        for x in product(range(2), repeat=n):
            y = [x[i] for i in order]
            for pair in edges:
                gate(y, *pair)
            z = list(x)
            for pair in physical:
                gate(z, *pair)
            check(y == [z[i] for i in names], "port tracking", order, x)
            ideal = sorted(x)
            check(error(z) <= error(y)+error([ideal[i] for i in names]),
                  "permutation removal", order, x)
            count += 1
    return count


def group_checks():
    count = 0
    for sizes in [(2, 3, 4), (3, 4, 5), (4, 7)]:
        n = sum(sizes)
        for k in range(n+1):
            defects = {}
            for marked in combinations(range(n), k):
                row = [int(i in marked) for i in range(n)]
                start = occupied = pairs = remaining = 0
                for size in sizes:
                    group = row[start:start+size]
                    start += size
                    u = sum(group)
                    occupied += int(u > 0)
                    pairs += u*(u-1)//2
                    for i in range(size-1):
                        gate(group, i, i+1)
                    for i in range(size-2, 0, -1):
                        gate(group, i-1, i)
                    check(group[0] == int(u == size) and group[-1] == int(u > 0),
                          "two extrema")
                    remaining += sum(group[1:-1])
                check(remaining <= k-occupied <= pairs, "collision domination")
                defects[frozenset(marked)] = k-occupied
            for marked, value in defects.items():
                for i in marked:
                    for j in set(range(n))-marked:
                        check(abs(value-defects[marked-{i} | {j}]) <= 1, "swap range")
                count += 1
            check(sum(defects.values())*n <= len(defects)*4*min(sizes)*k*k,
                  "mean defect")
    return count


def window_checks():
    count = 0
    for J, W, windows in product((8, 16), (1, 2, 7), range(1, 6)):
        length = J*W
        n = windows*length
        spans = [(i, i+length) for i in range(0, n, length)]
        spans += [(i-4*W, i+4*W) for i in range(length, n, length)]
        for z in range(n+1):
            check(any((l == 0 or l+W <= z) and (r == n or r-W >= z)
                      for l, r in spans), "window coverage", J, W, n, z)
            count += 1
    for n in range(1, 10):
        for x in product(range(2), repeat=n):
            z = n-sum(x)
            for l, r in product(range(z+1), range(z, n+1)):
                y = x[:l]+tuple(sorted(x[l:r]))+x[r:]
                exterior = max(sum(x[:l]), n-r-sum(x[r:]))
                check(error(y) == exterior and error(x) <= exterior+error(x[l:r]),
                      "shifted cut", x, l, r)
                count += 1
    return count


def lane_checks():
    count = 0
    for n in range(1, 13):
        for x in product(range(2), repeat=n):
            y = list(x)
            for i in range(n-1):
                gate(y, i, i+1)
            for i in reversed(range(n-1)):
                gate(y, i, i+1)
            for cut in range(n+1):
                hit = int(1 in x[:cut] and 0 in x[cut:])
                check(sum(x[:cut])-sum(y[:cut]) == hit, "lane correction", x, cut)
                count += 1
    return count


def cover_checks():
    def directed(x, y):
        return sum(a > b for a, b in zip(x, y))

    count = 0
    for n in range(2, 8):
        words = list(product(range(2), repeat=n))
        outputs = {}
        for x in words:
            y = list(x)
            for i in range(n-1):
                gate(y, i, i+1)
            outputs[x] = y
        for x, y in product(words, repeat=2):
            check(directed(outputs[x], outputs[y]) <= directed(x, y),
                  "directed conservation", x, y)
            check(abs(error(x)-error(y)) <= max(directed(x, y), directed(y, x)),
                  "cover stability", x, y)
            count += 1
    return count


def certificate():
    return {"prices": prices(), "small_checks": {
        "stopped_tree_marginals": tree_checks(),
        "physical_orientations": orientation_checks(),
        "group_inputs": group_checks(),
        "window_and_shift_tests": window_checks(),
        "lane_cuts": lane_checks(),
        "cover_pairs": cover_checks(),
    }}


if __name__ == "__main__":
    check(sys.argv[1:] in ([], ["--emit"]), "usage: polar_sweep.py [--emit]")
    result = json.dumps(certificate(), indent=2, sort_keys=True) + "\n"
    if not sys.argv[1:]:
        check(result == Path(__file__).with_suffix(".json").read_text(),
              "saved certificate differs")
    sys.stdout.write(result)
