"""Standalone numerical certificate for splitruns.tex. Python 3.10+."""
import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from pathlib import Path
from struct import iter_unpack

D, Q, R, U = 2**50, 4096, 2**20, 2**22
q, rho, Z, theta = F(3,128), F(23,2560), F(46,100), F(33,100)
main = [15,16,19,24,36,59,105,199,384]
buffer = [16,21,28,45,80,150,292]
G, K = 16384, 6144
data = json.loads(Path(__file__).with_suffix('.json').read_text())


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
        x = F(684,1000)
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
    n, grid = 2**22, 2**18
    small = F(1,4096)
    check(ln(30*n+1)+ln(100) < F(n,100000))
    check(ln(30*n+1)+ln(n)+ln(100) < F(6,100)*small*n)
    def H(x,up):
        check(0 < x < 1)
        return -x*ln(x,not up)-(1-x)*ln(1-x,not up)
    def value(k,d,x,y):
        check((k*d).denominator == 1 and k*d <= 30)
        return (1-d)*k*H(x/k,False)+H(y,True)+d*k*y*H(x/(k*y),True)
    def rect(k,d,x,y):
        x,y = F(int(x*grid),grid), F(int(y*grid)+1,grid)
        check(value(k,d,x,y) < -F(1,100000),k,d)
    r = theta/5
    check(rho*256/5 == Z)
    rect(F(7,5),15,r,Z-r)
    rect(F(1,10),20,r/2,Z-r/2)
    rect(F(1),3,Z-r,Z)
    a,b = F(27,100),F(1,4)
    for d,load,p in [(8,2*theta,a),(7,theta,b)]:
        x,y = p*load,(1-p)*load
        B = y/x
        check(x > small and y < F(1,2) and d > 1+B)
        check(ln(1-y,False) > (d-1)*ln(1-x))
        check(value(F(1),d,x,y) < -F(6,100)*x)
        check(1+ln(1/small)+B+(d-B)*ln(B*small) < -ln(100))
        rect(F(1),d,x,y)
    check(a+(1-a)*(b+(1-b)/2)/2 <= F(1,2))
    check(D//256 == 2**42 and (2**24)//4 == n)
    c = [F(3*(j+3)*(j+4),2) for j in range(24)]
    for j in range(24,44):
        c.append((8+20+5*3+c[-1])/2+(7+5*3+c[-2])/4)
    check(max(c[42:]) <= 124 and F(43+124,2)+F(22+124,4) <= 124)
    print("graphs and core verified",flush=True)


HALF, STRIDE, CAP = R//2, 2048, 21*K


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
    check(2*CAP <= HALF and CAP == 63*STRIDE and 9*K % STRIDE == 0)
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


def obstruction():
    # Bound Phi for all positive real widths and all admissible tilts.
    grid, path = data['dual']
    P = 10**14
    last = P
    lines = []
    for v,c in grid:
        check(type(v) is int and type(c) is int and 0<v<=last and P<c<2*P)
        # q f'(q)-c/P f(q), multiplied by P**2
        a,b,d = v*(2*P-c), 2*(P-v)*(P-c), c*(P-v)
        check(a+b+d>0)
        disc = b*b-4*a*d
        if disc>0:
            s = isqrt(disc*S*S)
            u = (s-b*S)//(2*a)
            if u>=S:
                l,r = F(u,S),F(u+1,S)
                check(ln_frac(2*l-1+F(v,P)*(l-1)**2,False)>=F(c,P)*ln_frac(r),v,c)
        lines.append((2*ln(F(2*P,c)),ln(F(last,P))))
        last = v
    lines.append((2*ln(2), ln(F(last,P))))
    check(len(path)==24 and len(grid)==6052)
    x,spent = F(1),F(0)
    for d in path:
        check(type(d) is int and 0<d<10**6)
        z=F(d,10**6)
        x/=1-z
        spent+=x*max([F(0)]+[a+b*z for a,b in lines])
    _,_,T,H,_ = data['cases'][0]
    check(T==2220073068 and H==10687130376)
    check(x<14500 and spent<F(470,100)<F(H,T))
    check(x*T<D*(F(28,1000)+rho/8+F(1,10**6)))
    t = F(251,200)
    check(exp_upper(-(-t*S//1)) < (2*t+1)*S)
    check(4*t/(2*t+1)**2 < F(408,1000))
    check(rho/Q < F(28,1000)*F(592,1000)**18)
    print("24-row and zero-budget-limit obstructions verified",flush=True)


def period():
    check(sum(F(1,k*k) for k in range(1,21))+F(1,20)<F(33,20))
    check(D % (256*U) == 0 and D*q == 6*(D//256) and 2*K == 3*Q)
    leak = F(17,16)*tree(D,R,F(3,512),F(17,16)*rho,F(285,100),64,main,2,q)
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


def pruned(n,k):
    # Exact cost of each level including at most one incomplete group.
    total = 0
    for j in range(1,k+1):
        size = 1 << j
        full,r = divmod(n,size)
        total += full*merge(size//2)+max(0,r-size//2)
        for i in range(j-1):
            parts = 1 << i
            a,b = divmod(r,parts)
            total += (parts-b)*max(0,(a-1)//2)+b*(a//2)
    return total


def costs(start):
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
    partial += F(2*STRIDE*merge(63)+11*(9*K+STRIDE),R)
    packets = F(2*(2*K-1),R)*F(sg,G)+F(4*K,R)*F(s64,64)+F(10*K,R)*F(60,16)
    f = F(14,256)
    charges = (partial,packets,rate(s64,64,main,2),15*f,f*long,
               f*rate(s32,32,buffer,1),F(1,128),F(124,128),F(50))
    cost=sum(charges)
    c=cost/12
    print("charges",*charges,"period",cost,"coefficient",c,flush=True)
    check(c==F(1256865508553,103079215104) and 1219320022261429<c*10**14<1219320022261430)
    other = cost-partial-50
    check(F(2092,100)<other<F(2093,100))
    check(96-50-other<F(2508,100) and 120-50-other<F(4908,100))
    check((cost-12)/12>F(1119,100))
    axes = [F(0),F(1,2),F(5,4),F(19,8),F(60,16),F(s32,32),F(s64,64),
            F(2*s64+merge(64),128),F(3639,256),F(9327,512)]
    for j in (10,11):
        axes.append(axes[-1]+F(merge(2**(j-1)),2**j))
    axes.append(F(133581,4096))
    check(all(v>=F(i*(i-1),4)-1 for i,v in enumerate(axes)))
    check(min(F(i*(i-1)+(19-i)*(18-i),4)-2 for i in range(20))==F(77,2))
    check(F(77,2)+38+other>96)
    for i in range(13,71):
        axes.append(axes[-1]+F(merge(2**(i-1)),2**i))
    check(axes==sorted(axes))
    rates=[]
    for d in range(1,64):
        n = 0
        while rho/2**d < F(28,1000)*F(592,1000)**n:
            n+=1
        axis = min(axes[i]+axes[d+7-i] for i in range(d+8))
        rates.append(((axis+2*n+F(2092,100))/d,d,n,axis))
    val,d,n,axis=min(rates)
    check(F(8008,1000)<val<F(8009,1000) and (d,n)==(18,26))
    check(F(76,8)>F(8008,1000))
    print("minimum two-axis budget", val, d, n, axis, flush=True)
    check(start == F(26833955969269,682665984000) < F(3931,100))
    def finish(b):
        return F(133582,4096)+F(b*(b-1)-132,4)+2*b+F(1,2**b)
    def lower(k):
        return F(k*(k-1),4)-1
    def proxy(k):
        return F(k*k,4)-F(4136*k,10000)
    check(1 <= 2*c)
    for k in range(2,21):
        check(k*(k+1)<=4*c*(k-1))
    for k in range(20,51):
        b,n = k-8,2**k
        check((n*finish(b)).denominator == 1)
        exact = int(start*n)+int(n*finish(b))-2*merge(2**b)
        check(exact < min(n*c*k,pruned(n,k)))
        check((exact<n*proxy(k)) == (k>=23))
        if k<=23:
            check(exact == [100481763,217724105,471066772,1017565226][k-20])
            print("dyadic",k,exact,"Batcher",pruned(n,k),"proxy",n*proxy(k))
        if k==20:
            continue
        upper = start*(1+F(1024,n))+finish(b)*F(129,128)
        check(upper < c*(k-1),k)
        if k==21:
            lo = min(F(pruned(j+1,k),j+256) for j in range(n//2,n,256))
            check(upper < F(10446,100) < F(10479,100) < lo)
            print("k=21 interval lower rate",lo)
        else:
            check(upper < lower(k),k)
    check(F(1,128)<=rho<F(1,64) and 2**(51-1)==D)
    check(start*(1+F(512,2**50))<40)
    check(cost-partial-50+partial*R/D < 22)
    for ell in range(38,50):
        b = ell-6
        direct = start+finish(b-8)+2*b+F(2,2**b)
        fixed = 40+22*F(Q,Q-1)+direct*(1+F(1,64*Q))
        check(fixed < c*ell,ell)
    check(c*51 < min(lower(51),proxy(51)) and 2*c < 50)
    return c


if __name__ == "__main__":
    obstruction()
    finite()
    c = costs(opening())
    period()
    cube(data['opening'])
    print("splitruns verified",c)

