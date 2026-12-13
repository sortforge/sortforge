"""Standalone exact checks for crossing.tex. Python 3.10+.
The run, tree, lane and finite seed checks are adapted from splitruns.py."""
import json
from hashlib import sha256
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
from struct import iter_unpack

D, Q, R, U = 2**50, 4096, 2**20, 2**22
q, rho, Z, theta = F(3,128), F(23,2560), F(46,100), F(33,100)
main = [16,16,20,25,37,60,107,200,384]
buffer = [16,21,28,45,80,150,292]
G, K = 16384, 6144
payload = Path(__file__).with_suffix('.json').read_bytes()
data = json.loads(payload)


def check(cond, *detail):
    if not cond:
        raise RuntimeError(detail)


S = 2**80
LOG2 = sum(2 * S // (i * 3**i) for i in range(1, 61, 2))
ERR = 2**16


@lru_cache(maxsize=65536)
def logint(x):
    """Lower approximation to S ln x, absolute error below ERR."""
    check(0 < x < 2**256)
    j = x.bit_length() - 1
    z = ((x - 2**j) * S) // (x + 2**j)
    v, ans = z, j * LOG2
    for i in range(1, 61, 2):
        ans += (2 * v) // i
        v = (v * z * z) >> 160
    return ans


def ln(x, up=True):
    x = F(x)
    return F(logint(x.numerator) - logint(x.denominator) + (ERR if up else -ERR), S)


@lru_cache(maxsize=65536)
def exp_upper(t):
    """Upper bound for S exp(t/S), using a short Taylor sum then squaring."""
    check(0 < t <= 32 * S)
    v = total = S
    for i in range(1, 26):
        v = (v * t) // (32 * S * i) + 1
        total += v
    total += 1
    for _ in range(5):
        total = (total * total >> 80) + 1
    return total


def tilt(w, b, d):
    # Search only. Approximate exp(t) by repeated squaring.
    lo, hi = b * S // w, 2 * b * S // w
    for _ in range(21):
        t = (lo + hi) // 2
        a = S + (t >> 22)
        for _ in range(22):
            a = a * a >> 80
        if t * a * ((w - d) * (a - S) + d * (2 * a - S)) < b * S * (a - S) * (2 * a - S):
            lo = t
        else:
            hi = t
    return (lo + hi) // 2


def line(w, b, d):
    # A lower bound at d and an interval for the slope in d.
    check(0 < d < w)
    t = tilt(w, b, d)
    check(9999*S*b <= 10000*t*w <= 20000*S*b)
    a = exp_upper(t)
    num, den = d*(2*a-S)*S, (w-d)*(a-S)**2
    check(0 < num < den)
    slope = logint(num) - logint(den)
    val = 2 * b * (S + logint(t * w) - logint(S * b))
    val += d * logint(d) + (w - d) * logint(w - d) - w * logint(w)
    val += (w + d) * logint(S) - (w - d) * logint(2 * a - S) - 2 * d * logint(a - S)
    return val - (4 * b + 8 * w) * ERR, slope


def transitions(widths, rows, T, H, m, unit):
    old = [T]*m
    check(len(widths) == len(rows))
    cost = S*H.numerator
    scale = m*H.denominator
    for n,(w,row) in enumerate(zip(widths,rows)):
        check(type(w) is int and 0 < w < unit and len(row) == m)
        check(all(type(x) is int for x in row) and unit >= row[0] >= row[-1] > 0)
        check(row == sorted(row, reverse=True))
        for i,b in enumerate(row,1):
            # One tilt can prove many transitions. Retry uncovered indices
            # with another tilt, ultimately their own if necessary.
            pending = [j for j in range(i) if old[j] < b]
            while pending:
                k = pending[len(pending)//2]
                val, slope = line(w,b,b-old[k])
                check(scale*val >= cost*(i-k), n,i,k,w,b,old[k])
                pending = [j for j in pending
                           if scale*(val+slope*(old[k]-old[j])-ERR*abs(old[k]-old[j]))
                           < cost*(i-j)]
        old = row
    return old


def h(x):
    return ln(1+x)+x*ln(1+1/x)


@lru_cache(None)
def merge(n):
    if n <= 1:
        return n
    return merge((n+1)//2)+merge(n//2)+n-1


def cube(data):
    gates, order = data['extra_gates'], data['base_ord']
    check(len(gates) == 24 and sorted(order) == list(range(64)))
    check(all(i+j == 63 for i,j in zip(order, reversed(order))))
    k = 0
    while k < 24:
        a,b = gates[k]
        check(0 <= a < 64 and 0 <= b < 64 and a != b)
        k += 1
        if a+b != 63:
            c,d = gates[k]
            check([c,d] == [63-b,63-a] and len({a,b,c,d}) == 4)
            k += 1
    dist = {0:1, 1:1}
    for bit in range(5):
        out = Counter()
        for u,p in dist.items():
            for v,q in dist.items():
                out[(u&v) | ((u|v) << (1<<bit))] += p*q
        dist = out
    check(len(dist) == 7581 and sum(dist.values()) == 1<<32)
    # Parallel second halves, one bit in each 32-bit field.
    states = sorted(dist, key=int.bit_count)
    n = len(states)
    full = ((1 << (32*n))-1)//(2**32-1)
    cols = [sum(1 << (32*i) for i,v in enumerate(states) if v>>b & 1)
            for b in range(32)]
    weights = [(v.bit_count(), dist[v]) for v in states]
    hist = [Counter() for _ in range(34)]
    hist[0].update({(a,0):comb(64,a) for a in range(65)})
    for a in range(33):
        # For a fixed left weight a each field sums to at most binom(32,a).
        change = [Counter() for _ in range(34)]
        for u,p in dist.items():
            if u.bit_count() != a:
                continue
            bits = [x if u>>i & 1 else 0 for i,x in enumerate(cols)]
            bits += [full if u>>i & 1 else x for i,x in enumerate(cols)]
            for i,j in gates:
                bits[i],bits[j] = bits[i]&bits[j], bits[i]|bits[j]
            masks = [full]
            for h,i in enumerate(order[:33],1):
                x = bits[i]
                if not x:
                    continue
                masks.append(0)
                for f in range(len(masks)-2,-1,-1):
                    moved = masks[f] & x
                    if moved:
                        masks[f] ^= moved
                        masks[f+1] |= moved
                        change[h][f] += p*moved
                if not masks[-1]:
                    masks.pop()
        for h,row in enumerate(change):
            for f,packed in row.items():
                sums = [0]*33
                for (c,),(b,q) in zip(iter_unpack("<I",packed.to_bytes(4*n,"little")),weights):
                    if c:
                        sums[b] += c*q
                for b,s in enumerate(sums):
                    if s:
                        hist[h][a+b,f] -= s
                        hist[h][a+b,f+1] += s
    for h,row in enumerate(hist):
        if h:
            row.update(hist[h-1])
        check(sorted([a,f,c] for (a,f),c in row.items() if c) == sorted(data['counts'][h]),h)
    print("verified all 64-wire prefix histograms", flush=True)


LN2_UP = ln(2, True)
LN2_DN = ln(2, False)

def ln_int(n, up=True):
    """Exact upper/lower bound on ln(n) for arbitrarily large positive integer n."""
    check(isinstance(n, int) and n > 0)
    if n < (1 << 200):
        return ln(n, up)
    shift = n.bit_length() - 128
    if up:
        return ln((n >> shift) + 1, True) + shift * LN2_UP
    else:
        return ln(n >> shift, False) + shift * LN2_DN

def ln_frac(x, up=True):
    """Exact upper/lower bound on ln(x) for arbitrarily large positive Fraction x."""
    x = F(x)
    check(x > 0)
    if up:
        return ln_int(x.numerator, True) - ln_int(x.denominator, False)
    else:
        return ln_int(x.numerator, False) - ln_int(x.denominator, True)


def verify_opening_envelope(data):
    grid = data["grid"]
    i_min = data["i_min"]
    counts = data["counts"]
    env = data["envelope"]
    check(grid == 512 and i_min == 18 and len(env) == 12)

    ln_z_up = {}
    for i in range(i_min, grid // 2 + 1):
        z = F(i, grid)
        p = 1 - z
        ln_z_up[i] = p * ln_frac(p, True) + z * ln_frac(z, True)

    for r, entry in enumerate(env):
        U, UD = entry["u"]
        check(U > UD > 0)
        CN, CD = entry["C"]
        C_bound = F(CN, CD)
        vs = entry["v"]
        check(len(vs) == grid // 2 - i_min)
        ln_UD_dn = ln_int(UD, False)

        P = []
        for h in range(34):
            arr = [0] * 65
            U_pow = [U ** f for f in range(h + 1)]
            UD_pow = [UD ** (h - f) for f in range(h + 1)]
            for a, f, c in counts[h]:
                arr[a] += c * U_pow[f] * UD_pow[f]
            P.append(arr)

        for idx, i in enumerate(range(i_min, grid // 2)):
            V, VD = vs[idx]
            check(V > 0 and VD > 0)
            j = (64 * i) // grid
            V_pow = [1] * 65
            VD_pow = [1] * 65
            for a in range(1, 65):
                V_pow[a] = V_pow[a - 1] * V
                VD_pow[a] = VD_pow[a - 1] * VD
            num_j = sum(P[j][a] * V_pow[a] * VD_pow[64 - a] for a in range(65))
            num_j1 = sum(P[j + 1][a] * V_pow[a] * VD_pow[64 - a] for a in range(65))
            ln_VD_dn = ln_int(VD, False)
            ln_Sj_up = ln_int(num_j, True) - j * ln_UD_dn - 64 * ln_VD_dn
            ln_Sj1_up = ln_int(num_j1, True) - (j + 1) * ln_UD_dn - 64 * ln_VD_dn
            ln_v_dn = ln_frac(F(V, VD), False)

            for ep in (i, i + 1):
                z = F(ep, grid)
                p = 1 - z
                t = 64 * z - j
                check(0 <= t <= 1)
                c_up = ((1 - t) * ln_Sj_up + t * ln_Sj1_up) / 64 + ln_z_up[ep] - p * ln_v_dn
                check(c_up <= C_bound, "envelope failed", r, i, ep)

    print("verified rational envelope", flush=True)

def opening():
    o = data['opening']
    check((o['unit'],o['target'],o['bins'],o['budget_ratio'],o['n_extra'])
          == (2**20,4096,480,[6347,2000],24))
    n,m,T = 2**20,480,4096
    H = F(6347,2000)*T
    widths = [r[0] for r in o['rows']]
    rows = [r[1:] for r in o['rows']]
    check(len(rows) == 9 and all(1600 <= w and 24*(w+1) <= n for w in widths))
    check(F(2,3)*(F(10001,10000)+F(2,1599)) < F(67,100))
    check(F(2,3)+F(1,9*1600) < F(67,100))
    verify_opening_envelope(o)
    top = transitions(widths,rows,T,H,m,n)
    loss = ln(n+1)+10*ln(m+1)+sum(ln(8*r[0])+F(67*r[0],100*w)
                                    for w,r in zip(widths,rows))
    check(H-2048*ln(513)-loss > 14 > ln(10**6))
    check(ln(10**10)<24)
    check(F(top[-1],n)>F(18,512))
    slopes = [(ln(F(*e['u']),False),F(*e['C'])) for e in o['envelope']]
    for j,b in enumerate(top):
        check(max(b*t-n*C for t,C in slopes) >= H*(m-j)/m)
    saving = sum(F(3*(w-1),n)-F(1,10**9) for w in widths)
    rate = (18-saving)/(1-F(1,10**6))
    total = 2048*9327+16384*216+int(n*rate)+256*133581+510*merge(4096)
    check(total == 100481763 < 96*n-1 == 100663295)
    print("opening lane budget",int(n*rate),"total",total,flush=True)
    return F(9327,512)+F(216,64)+rate


def tree(n, run, z, p, a, L0, caps, signs, f):
    unit, w = z*run, 1-(3 if signs == 2 else 1)*z
    root = L0 << (len(caps)-1)
    check(n % run == n % root == unit % 1 == 0)
    check(n*f % 1 == n*z % 1 == 0 and root*z % 1 == 0)
    check(signs*caps[0] <= L0 and caps[-1] == int(root*f))
    check(all(x <= y <= 2*x for x,y in zip(caps,caps[1:])))
    if signs == 2:
        x = F(664,1000)
        check(unit == K and n % (G*R) == 0 and G % 64 == 0 and K <= G)
        check(64*f == F(3,2) and 64*z == F(3,8) and root*f == caps[-1])
        C = x*x/(1-x)/G - sum(ln(1-x**i,False)/64 for i in range(2,4))
        C -= sum(ln(1-x**i,False)/16 for i in range(4,9))
        C += x**9/(1-x) + cover(x)
        entropy = -ln(x,False)+z/p*C
        beta, small, factor, goal = F(1,2), 8, 32768, F(11,4)
        tail = 1/(goal*(goal-1))
    else:
        entropy = h(z/p)
        beta, small, factor, goal = F(1), 4, 1024, F(4)
        tail = 1/(goal-1)
    check(4096*unit*factor <= p*n)
    for c,g,target in [(1,1,F(1003,1000)),(small,factor,goal)]:
        u = a*c
        gap = beta*ln(u,False)-entropy
        for i,b in enumerate(caps):
            L = L0 << i
            t = b+(-z*L//1)
            check(1-t+L*p/w < 0 and b >= int(f*L))
            gap -= unit*g/(L*p)*(1+(u-1/F(g))*p/w)**L/(u*g)**int(t)
        check(gap > ln(target),signs,c)
    check(signs*(tail+F(1000,3)*F(1000,1003)**4096) < F(1,2))
    return beta*Q/unit


def dense(exempt, rate):
    def mad(j,r):
        return F(sum(abs(k-r)*comb(64,k)*j**k*(1024-j)**(64-k)
                     for k in range(65)),1024**64)
    for r in range(65):
        for j in range(max(0,16*r-36),min(1024,16*r+36)+1):
            check(mad(j,r) <= F(3189,1000)+F(1,8)*(F(j,16)-r)**2)
    check(F(3189,1000)+F(1,8*4*256) < F(319,100))
    z = F(K,R)
    check(1+64*rho+F(5,8)/(1-2*z) < F(9,4))
    check(F(3*5,64)/(1-2*z)**2 < F(1,4))
    d = F(12,10000)
    check((8*d*d-rate)*D > exempt+5*ln(D+1)+ln(8))
    check(max((F(319,100)+(1+(64*rho)**2)/8)/128+d,
              q+rho/2) < F(28,1000))
    check(rho/(20*Q) < F(1,10**6))
    print("dense cuts verified",flush=True)


def graphs():
    n, grid = 2**15, 2**13
    small = F(3,100)
    check(ln(30*n+1)+ln(100) < F(n,1000))
    check(ln(30*n+1)+ln(n)+ln(100) < F(6,100)*small*n)
    def H(x,up):
        check(0 < x < 1)
        return -x*ln(x,not up)-(1-x)*ln(1-x,not up)
    def value(k,d,x,y):
        check((k*d).denominator == 1 and k*d <= 30)
        return (1-d)*k*H(x/k,False)+H(y,True)+d*k*y*H(x/(k*y),True)
    def rect(k,d,x,y):
        x,y = F(int(x*grid),grid), F(int(y*grid)+1,grid)
        check(value(k,d,x,y) < -F(1,1000),k,d)
    r = theta/5
    check(rho*256/5 == Z)
    rect(F(1,10),20,r/2,Z-r/2)
    rect(F(1),3,Z-r,Z)
    a,b = F(265,1000),F(278,1000)
    for d,load,p in [(8,2*theta,a),(6,theta,b)]:
        x,y = p*load,(1-p)*load
        B = y/x
        check(x > small and y < F(1,2) and d > 1+B)
        check(ln(1-y,False) > (d-1)*ln(1-x))
        check(value(F(1),d,x,y) < -F(6,100)*x)
        check(1+ln(1/small)+B+(d-B)*ln(B*small) < -ln(4))
        rect(F(1),d,x,y)
    check(a+(1-a)*(b+(1-b)/2)/2 <= F(1,2))
    check(D//256 == 2**42 and (2**17)//4 == n)
    c = [F(3*(j+3)*(j+4),2) for j in range(17)]
    for j in range(17,44):
        c.append((8+20+5*3+c[-1])/2+(6+5*3+c[-2])/4)
    check(max(c[42:]) <= 109 and F(43+109,2)+F(21+109,4) <= 109)
    print("graphs and core verified",flush=True)


HALF, STRIDE, CAP = R//2, 2048, 49*2048


def passes():
    cuts = data['cuts']
    check(len(cuts) == 36 and cuts == sorted(cuts))
    for j,c in enumerate(cuts):
        k, h, limit = 2 << (j//9), 1 << (j%9), 128*c
        check(type(c) is int and 9*K <= limit < HALF//2)
        check(limit % k == 0)
        shapes = min(comb(512+k-1,k-1),
                     comb(512+k//2-1,k//2-1)*(h+1)**(k//2))
        edge = limit//k+256
        check(2*edge+h <= HALF//k)
        yield limit, shapes, edge*k, k*(256+h)


def cover(x):
    check(2*CAP <= HALF and CAP == 49*STRIDE and 9*K % STRIDE == 0)
    check(STRIDE == 2**11 and 9*K+STRIDE <= 2*CAP)
    profiles = [(0,0)] + [(limit+1,drift) for limit,_,_,drift in passes()]
    pairs = [(l+r,u+v) for l,u in profiles for r,v in profiles]
    for m,d in pairs:
        if m <= 2*CAP:
            check(16*(d+STRIDE) <= max(m,9*K))
    extra = 0
    table = []
    for j in range(9,17*R//(16*K)+1):
        top = (j+1)*K-1
        w = (16*(top+1)-1)//17
        A = w+max(d for m,d in pairs if m<=w)
        step = top-A+1
        check(step>0,j)
        count = (max(0,A-CAP)+step-1)//step
        extra += 2*count*x**j
        if j<=33:
            table.append(1+2*count)
    print("cover counts",table,flush=True)
    return extra


def image(J):
    # x=1-1/J. All scaled products are rounded upward.
    check(J == 2050)
    P = 2**384
    def mul(a,b):
        return (a*b+P-1)//P
    def power(k):
        a,b = P,P-P//J
        while k:
            if k&1:
                a = mul(a,b)
            b = mul(b,b)
            k //= 2
        return a
    def band(start, size):
        z = power(start)
        total = term = P
        for i in range(1,size+1):
            den = P-power(i)
            check(den>0)
            term = (term*z+den-1)//den
            total += term
        return (ln_int(total)-ln_int(P,False))/size
    tail = J*sum(count*power(limit+1) for limit,count,_,_ in passes())
    heavy = J*(9*K+1+J)*power(9*K)+2*J*tail+mul(tail,tail)
    packet = F(33*J,20*G)+band(2*K-1,64)+band(4*K-1,16)+ln_frac(1+F(heavy,P))
    return packet/R


def period():
    check(sum(F(1,k*k) for k in range(1,21))+F(1,20)<F(33,20))
    check(D % (256*U) == 0 and D*q == 6*(D//256) and 2*K == 3*Q)
    leak = F(17,16)*tree(D,R,F(3,512),F(17,16)*rho,F(286,100),64,main,2,q)
    leak += 2*tree(7*D//256,U,F(5,128),theta/7,F(4),32,buffer,1,F(1,7))
    check(leak == F(97,240))
    graphs()
    J = 2050
    base = image(J)
    slope = rho*ln(F(J,J-1))
    exempt = 2*G*ln((HALF+1)*comb(527,15))
    dense(exempt,base+2*slope)
    widths = data['widths']
    check(len(widths) == 25 and len(data['cases']) == 11)
    check(all(type(w) is int and 1600 <= w < D for w in widths))
    a = 0
    for b,j,T,H,rows in data['cases']:
        check(j == J and 0 <= a < b <= 200)
        check(0 < F(T,D) <= rho/Q*(1-leak*min(1,F(b,100))))
        rate = base+(2-F(a,100))*slope+F(28,256)*ln(U+1)/U
        overhead = 25*(ln(8*D)+ln(315))+ln(528*D)+exempt
        check(H-D*rate > overhead,a,b)
        top = transitions(widths,rows,T,H,314,D)
        check(F(top[-1],D) > F(28,1000)+F(b,200)*rho+F(1,10**6))
        print("verified shared widths",a,b,flush=True)
        a = b
    check(a == 200)


def finite():
    seeds = data['seeds']
    def read(name,n,size):
        net = seeds[name]
        check(len(net) == size and all(0 <= a < b < n for a,b in net))
        return net

    def exhaust(n, gates, words):
        wires = [0] * n
        for j, x in enumerate(words):
            for i in range(n):
                wires[i] |= ((x >> i) & 1) << j
        for a, b in gates:
            wires[a], wires[b] = wires[a] & wires[b], wires[a] | wires[b]
        check(all((a & b) == a for a, b in zip(wires, wires[1:])))

    exhaust(8,read("eight",8,19),range(256))
    green = read("sixteen", 16, 60)
    exhaust(16, green, range(65536))
    young = read("square", 64, 221)
    exhaust(64, young, (
        sum(((1 << (x - i)) - 1) << (8 * i + 8 - x + i) for i, x in enumerate(xs))
        for xs in combinations(range(16), 8)
    ))
    patterns = [(2, 2), (3, 2), (1, 1), (3, 1)]
    fold = [(i, i + w) for u, w in patterns for i in range(u, 8 - w, 4)]
    exhaust(8, fold, (
        sum(1 << j for j in range(8) if j // 4 >= z[j % 4])
        for xs in combinations(range(6), 4)
        for z in [tuple(x - i for i, x in enumerate(xs))[::-1]]
    ))
    check(sum((u + w) // 4 for u, w in patterns) == 3)
    seed = read("join", 256, 835)
    layers, dep = [[] for _ in range(10)], [0] * 256
    for a, b in seed:
        k = max(dep[a], dep[b])
        layers[k].append((a, b))
        dep[a] = dep[b] = k + 1
    f = len(young)
    for r in range(4, 9):
        s = 2**(r - 4)
        L = 64 * s
        net = list(seed)
        if s > 1:
            net = []
            for layer in layers:
                net.extend((a, b) for a, b in layer if a < 64)
                net.extend((a + 4*i, b + 4*i) for i in range(-4, L - 40)
                           for a, b in layer if 80 <= a < 84)
                net.extend((a + 4*L - 256, b + 4*L - 256) for a, b in layer if a >= 176)
            net.extend([(5, 6), (4*L - 7, 4*L - 6)])
            check(len(net) == 14 * L - 59)
        check(all(0 <= a < b < 4*L for a, b in net))
        for b in range(9):
            for c in range(9):
                for a in range(max(b, c), min(b, c) + 9):
                    h = abs(a - b - c)
                    t = h*(h-1)//2
                    lo = 0 if s > 1 and a - b - c == -2 else t
                    hi = L - a - (0 if s > 1 and a - b - c == 2 else t)
                    check(lo <= hi)
                    w = [j + 1 - v for j in range(L) for v in (a, b, c, 0)]
                    for u, v in net:
                        if w[u] > w[v]:
                            w[u], w[v] = w[v], w[u]
                    for x, y in zip(w, w[1:]):
                        check(min(hi + 1, x) <= max(lo, y), r, a, b, c, x, y)
        f = 4 * f + s * len(net) + (r-4) * 4 * L * s - 3 * (s-1)
        if r == 6:
            check(f == 67735)
        if r == 4:
            base = 32 * len(green) + f
            check(base == 3639)
    check(f == 1998303)
    pattern = [(2, 6), (3, 6), (1, 3), (3, 3), (3, 5), (2, 2), (3, 2), (3, 1)]
    check(sum((a+b)//4 for a, b in pattern) == 11)
    for counts in combinations_with_replacement(range(5), 4):
        word = [int(i//4 >= counts[3-i%4]) for i in range(16)]
        for a, b in pattern:
            for i in range(a, 16-b, 4):
                if word[i] > word[i+b]:
                    word[i], word[i+b] = word[i+b], word[i]
        check(word == sorted(word), counts)
    merge16 = 3639-16*60
    for r in (16, 64):
        merge16 = 4*merge16+256*r-55
    check(16*3639+merge16 == 133581)
    print("verified finite sorters", flush=True)


def replay():
    # Concrete adversarial check on a small wiring. No small-width
    # halver guarantee is used. Record a program and run it twice.
    W = 4096
    program = []
    def exchange(a,b):
        program.append((a,b))
    def pair(lo,m,groups):
        for b in groups:
            count = m//b
            start = lo
            for j in range(count):
                length = b+int(j<m%b)
                for v in range(start+1,start+length):
                    exchange(v,start)
                    exchange(start+m,v+m)
                exchange(start,start+m)
                start += length
            check(start==lo+m)
    for level in range(1,6):
        m = W>>level
        for lo in range(0,W,2*m):
            for t in range(m//2):
                a = lo+2*t
                block = (a,a+1,a+m,a+m+1)
                for u,v in [(0,1),(2,3),(0,2),(1,3),(1,2)]:
                    exchange(block[u],block[v])
            pair(lo,m,(3,4,6,7,9))
        for lo in range(m,W-m,2*m):
            pair(lo,m,(3,4))
        if level==2:
            checkpoint = len(program)
    masks = [1<<i for i in range(W)]
    for a,b in program[:checkpoint]:
        i,j = masks[a],masks[b]
        masks[a],masks[b] = i|j,min(i,j,key=int.bit_count)
    forced = min(masks[:W//4],key=int.bit_count)
    check(forced.bit_count()<=W//2)
    for i in range(W):
        if forced.bit_count()==W//2:
            break
        forced |= 1<<i
    bits = [(forced>>i)&1 for i in range(W)]
    for j,(a,b) in enumerate(program,1):
        bits[a],bits[b] = bits[a]&bits[b],bits[a]|bits[b]
        if j==checkpoint:
            check(sum(bits[:W//4])>0)
    check(sum(bits)==W//2 and sum(bits[:W//2])>0)


def witness():
    # Earlier uniform forcing bound, then an average for arbitrary wirings.
    m = 2**40
    old = 4
    for b in (3, 4, 6, 7, 9):
        old *= b+2
    check(old == 95040 and m//old > F(m,5*2**15))
    unit = F(sum(range(1,5)),4)*2**5
    check(unit == 80)
    replay()
    cases = []
    for rounds in (0,1,2,5):
        price = 4*unit**2*2**rounds
        d = 2*price
        check(d.denominator == 1 and d < 2**(16+rounds))
        # Width large enough for both child halvers and the floor loss.
        width = 2**42
        check(width//d > F(width,2**(16+rounds))+1)
        cases.append([rounds, int(d), 16+rounds])
    # Universal log-price obstruction for adjacent exchange at each zoom.
    check(F(1+2,4)==F(3,4))
    check(33*(F(1,2)-F(1,128)) > 2*8)
    check(F(1,4)/2**33 == F(1,2**35) > F(1,2**36))
    return dict(old=old, mean=int(unit), brick=cases, general=36)


def bernstein_product(a,b):
    # Coefficients include the binomial factors.
    c = [F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def cap_test(groups,u,v,r,cap):
    def power(d,f):
        a,b = f(F(33,100)),f(F(23,10))
        return [comb(d,j)*a**(d-j)*b**j for j in range(d+1)]

    p = lambda t: t/7
    q0 = lambda t: (F(23,10)-t)/5
    prod = [F(1)]
    for l,h in groups:
        P = power(l,lambda t: 1-p(t))
        H = power(l,lambda t: 1+(u-1)*p(t))
        A = power(h,lambda t: 1+(v-1)*q0(t))
        Z0 = power(h,lambda t: v*q0(t))
        f = bernstein_product(P,A)
        extra = bernstein_product([x-y for x,y in zip(H,P)],
                                  [z+(a-z)/r for a,z in zip(A,Z0)])
        prod = bernstein_product(prod,[a+b for a,b in zip(f,extra)])
    check(len(prod)==13)
    def verify(c,d):
        if max(c) <= cap:
            return 1
        check(d>0,"cap",cap)
        left,right = [],[]
        while c:
            left.append(c[0])
            right.append(c[-1])
            c = [(x+y)/2 for x,y in zip(c,c[1:])]
        return verify(left,d-1)+verify(right[::-1],d-1)
    return verify([x/comb(12,i) for i,x in enumerate(prod)],14)


def tournament():
    stages = [[(2,1),(2,2),(3,2)]] + [[(3,2),(4,3)]]*2 + [[(7,5)]]*3
    params = [[31655,8020,6811],[57369,8381,6582],[71261,7793,5792],
              [69963,9239,6457],[104199,7633,4678],[121835,7309,4442]]
    for size,gates in [(2,[(0,1)]),(3,[(0,1),(1,2),(0,1)])]:
        for mask in range(1<<size):
            w = [(mask>>j)&1 for j in range(size)]
            for a,b in gates:
                w[a],w[b] = w[a]&w[b],w[a]|w[b]
            check(w == sorted(w))
    # Three ordinary pairs and two triples. Each has one protected output.
    A,V = F(5455,10000),F(2923,10000)
    r = A/V
    C = (1+V+A*V)**3*(1+V+A*V+A*A*V)**2
    price = 3+2*3
    leaves = []
    check(len(stages)==len(params)==6)
    for groups,row in zip(stages,params):
        check(sum(l for l,h in groups)==7 and sum(h for l,h in groups)==5)
        for l,h in groups:
            price += l+h-1
            for i in range(l+1):
                for j in range(h+1):
                    high,low = int(i>0),int(j==h)
                    check(i-high+min(high,low)==i-int(i>0 and j<h))
        u,v,cap = [F(x,10000) for x in row]
        r *= u/v
        V *= v
        check(r>1)
        leaves.append(cap_test(groups,u,v,r,cap))
        C *= cap
    check(price==71 and V<1 and 100*C**100 < 99*V**230*r**33)
    check(1-F(23,50)>=F(54,100) and F(100,5*54)<=F(1,2))
    # ((7B+1)(5B+1))^6 <= (8B)^12, exp(-B/10000) beats this.
    check((12*45*7+150)*10000 < 10*2**42 and ln(2)<F(7,10))
    return dict(groups=[list(map(list,t)) for t in stages],opening=[5455,2923],
                rows=params,leaves=leaves,price=price)


def finite_zoom():
    # Only the first budget is used, scaled to the actual padded input.
    _,_,T,H,rows = data["cases"][0]
    options = []
    for i,g,cost,j,s in [(19,16,60,24,F(19,5)),(20,32,185,25,F(8,5)),
                         (19,32,185,24,F(29,10)),(20,64,525,25,F(29,20))]:
        M = 2**33
        entropy = ln(2**i+1)/2**i
        check(s<=4 and max(F(a[0],w) for a,w in zip(rows,data['widths'])) < 6)
        check(ln(32*M)+ln(315)+24 < 60)
        check(M*(s*H/D-entropy) > 25*60+ln(4))
        check(M*(8*F(3,1000)**2-entropy)>ln(M+1)+ln(4))
        check(s*rows[j-1][-1]/D-F(3,1000)>0)
        check((s*rows[j-1][-1]/D-F(3,1000))**2 > F(g+1,16*g*g))
        rate = F(133582,4096)+F(i*(i-1)-132,4)-F(1,2**i)+F(cost,g)+2*j
        options.append((i,g,j,s,rate,s*T/D))
    return options


def cost_bounds(start,opening):
    check(2*3639+merge(256)==9327)
    s64,s32 = 16*19+221,2*60+merge(16)
    check(s32==185 and s64==525)
    def rate(leaf, size, caps, signs):
        return F(leaf,size)+sum(F(signs*merge(b),size<<(i+1))
                                for i,b in enumerate(caps[:-1]))
    long = F(3639,256)+F(133581,4096)+F(1998303,65536)+F(73,2)
    check(32*255 >= 3*256)
    for delta in range(257):
        for i in reversed(range(8)):
            delta -= 2*max(0,delta-2**i)
            check(0<=delta<=2**i)
    sg = 4*133581+2*merge(4096)+merge(8192)
    check(sg == 739127 and G == 16384)
    for delta in range(513):
        for i in reversed(range(9)):
            delta -= 2*max(0,delta-2**i)
            check(0<=delta<=2**i)
    partial = F(9327,512)*2+F(merge(512),1024)+F(67735,4096)+9-F(7*63,32768)
    partial += F(sum(charge for _,_,charge,_ in passes()),HALF)
    partial += F(2*STRIDE*merge(49)+11*(9*K+STRIDE),R)
    packets = F(2*(2*K-1),R)*F(sg,G)+F(4*K,R)*F(s64,64)+F(10*K,R)*F(60,16)
    f = F(14,256)
    charges = (partial,packets,rate(s64,64,main,2),F(opening,128),f*long,
               f*rate(s32,32,buffer,1),F(1,128),F(109,128),F(50))
    cost=sum(charges)
    c = cost/12
    check(start==F(26833955969269,682665984000))
    check(cost-partial-50+partial*R/D<22)
    check(start*(1+F(512,2**50))<40 and F(1,128)<=rho<F(1,64))
    options = finite_zoom()
    def before(k):
        # A subinterval has n/2^k in (lo,hi]. Use sentinel pruning only
        # inside the opening and legacy initializer as specified in the text.
        def budget(lo,hi):
            lower,upper = lo*2**k,hi*2**k
            choices = [(F(k*(k+1),4),"layers")]
            if lo==1:
                choices += [(F(k*(k-1),4)+1-F(1,2**k),"Batcher")]
                if k>=12:
                    choices += [(F(133582,4096)+F(k*(k-1)-132,4)-F(1,2**k),"Young")]
            def add(name,b,v):
                check(0<=b<k)
                group = 2**b
                finish = exact[b]+2*b+F(2,group)
                pad = 1 if lo==1 else 1+group/lower
                choices.append((v+pad*finish,name+"-"+str(b)))
            if k>=21 or (k==20 and lo==1):
                add("init",k-8,start*(1 if lo==1 else 1+512/lower))
            if k>=34:
                for i,g,j,s,price,e in options:
                    size = 2**i
                    b = 0
                    while 2**b < e*size*ceil_frac(upper/size):
                        b += 1
                    add("run"+str(i)+"g"+str(g),b,price*(1 if lo==1 else 1+size/lower))
            return min(choices)
        exact.append(budget(F(1),F(1))[0])
        if k==1:
            return [F(1,2),1,"pair"]
        return max((v/(k+ln(lo,False)/ln(2,False)),l,name)
                   for l in range(32,64)
                   for lo in [F(l,64)] for v,name in [budget(lo,F(l+1,64))])

    exact=[F(0)]
    finite = [before(k) for k in range(1,70)]
    limits = []
    for threshold in (8,10):
        last = next(i for i,row in enumerate(finite) if row[0]>=threshold)
        maximum = max(x[0] for x in finite[:last])
        limits.append([threshold,last,ceil_frac(10**6*maximum)])
    check(all(row[0]<c for row in finite))
    for ell in range(38,50):
        b = ell-6
        fixed = 40+22*F(Q,Q-1)+(exact[b]+2*b+F(2,2**b))*(1+F(1,64*Q))
        check(fixed < c*ell,ell)
    return dict(charges=list(map(str,charges)),coefficient=str(c),limits=limits,
                options=[list(map(str,row)) for row in options],
                dyadic_rates=list(map(str,exact)),interval_maxima=[
                    [ceil_frac(x*10**6),i,name] for x,i,name in finite])


def ceil_frac(x):
    return -(-x.numerator//x.denominator)


if __name__ == "__main__":
    check(sha256(payload).hexdigest() ==
          "37f9880583f5fa0c7eab64aa5780a26724bf1ea7b75613761dd277bf688c864b",
          "wrong certificate")
    report = {"forcing":witness(),"opening":tournament()}
    print("verified witnesses and paired tournaments",flush=True)
    finite()
    report.update(cost_bounds(opening(),report["opening"]["price"]))
    check(report["coefficient"]=="417130996803/34359738368")
    check(report["limits"]==[[8,42,7918992],[10,66,9970403]])
    print("new bounds",report["coefficient"],report["limits"],flush=True)
    period()
    cube(data["opening"])
    check(report==data["round13"],"round 13 certificate differs")
    print("crossing verified")
