"""Exact numerical certificate for reserve_lift.tex. Standard library only.
The integer lane tilt routines and first lane table are from Crossing.
"""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json
import sys

D, Q, rho = 2**50, 4096, F(23,2560)
T, H = 2220073068, 10687130376
start = F(26833955969269,682665984000)
old = F(417130996803,34359738368)
table = Path(__file__).with_suffix('.json')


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


def ceil(x):
    return -(-x.numerator // x.denominator)


def upper(x):
    return ceil(10**6*x)


def transfer():
    R, J, g = 2**208, 2**20, 2**32
    b = R-80
    rounds = 210
    check(2**rounds >= b+10 and 2*rounds*J <= g//2)
    check(F(3*8*g*4, J*J) <= F(1,2))
    check(ln(2,False)/128 > F(1,2**34)+ln(420)/2**20)
    check(J >= 5 and F(2*rounds*J,g)+F(2,64*J) < 1)
    check(60-80-14 == -34)
    check(60-80-18 == -38 and b+66 <= R)
    check(F(1,128)+F(2,2**38) < F(1,64))
    t = (b+9)//4
    check(4*t >= b+6)
    rates = []
    for a in [F(31,5),F(41,5)]:
        cost = a*R*(1+F(9,J))+F(179435,100000)*R*(1+F(8,J))
        cost += 2*rounds+F(2+264*t,J)
        check(cost/b < a+F(1795,1000))
        rates.append(upper(cost/b))
    return rates


def strip_test():
    # Exhaust counts for up to four groups, including the two end cuts.
    tested = 0
    for g,l in [(1,4),(2,8),(2,12),(3,12)]:
        for m in range(1,5):
            for ys in product(range(l+1), repeat=m):
                z = sum(ys)
                err = sum(max(0,min(l,z-i*l)-y) for i,y in enumerate(ys))
                if err > g:
                    continue
                cores = [min(l-2*g,max(0,y-g)) for y in ys]
                left = z-sum(cores)
                for i,c in enumerate(cores):
                    check(c+min(2*g,max(0,left-2*g*i)) == min(l,max(0,z-l*i)))
                tested += 1
    return tested


def young(k):
    return F(133582,4096)+F(k*(k-1)-132,4)-F(1,2**k)


def small(k):
    v = F(k*(k-1),4)+1-F(1,2**k)
    if k>=12:
        v = min(v,young(k))
    if k>=20:
        v = min(v,start+small(k-8)+2*(k-8)+F(2,2**(k-8)))
    return v


def period():
    prev = F(3639,256)+F(133581,4096)+F(1998303,65536)+F(73,2)
    new = small(22)
    check(new<prev and new == start+young(14)+28+F(2,2**14))
    p = old*12-F(14,256)*(prev-new)
    check(p-50-F(2457911,32768)*(1-F(2**20,D)) < 22)
    check(start*(1+F(512,D)) < 40 and F(1,128)<=rho<F(1,64))
    return p


def independent():
    check(6*(2*rho/Q+F(1,2**26)) < F(1,2**15))
    check(15 > F(269,10)*(2-1/ln(2)))
    check(period()-50+F(269,10)>120)
    return [15,269,upper((period()-50+F(269,10))/12)]


@lru_cache(None)
def mean_bound(g):
    q = 2048
    largest = 0
    for z in range(q//2+1):
        r,a = divmod(g*z,q)
        total = sum(comb(g,k)*z**k*(q-z)**(g-k)*
                    ((q-a)*abs(k-r)+a*abs(k-r-1)) for k in range(g+1))
        largest = max(largest,total)
    return F(largest,2*g*q**(g+1))+F(1,2*q)


def menu(rows,i):
    M = 2**max(33,i+13)
    I = ln(2**i+1)/2**i
    check(ln(32*M)+ln(315)+24 < 70)
    floor = F(1+upper((I+F(1800,M))*D/H),10**6)
    check(M*(floor*H/D-I)>25*70+ln(4))
    delta = next(F(t,10**5) for t in range(1,401)
                 if M*(8*F(t,10**5)**2-I)>ln(4*(M+1)))
    # An auxiliary lane pair shrinks a strict bound B to 0.613 B.
    # B >= sP times the last threshold of row 25, divided by D.
    base = F(rows[-1][-1],D)
    check(floor*M*base > 10000 and F(31,100000)*base > F(H,D))
    check(F(9999,8001)>F(1249,1000))
    x = F(1249,1000)
    series = 1
    for u in range(12,0,-1):
        series = 1+x*series/u
    check(F(4,5)*(1-1/series)**2 > F(405,1000))
    check(F(18,1000)**2/F(10001,10000)>F(31,100000))
    check(M*(floor*H/D-I)>ln(64))
    choices = []
    for g,c in [(4,5),(8,19),(16,60),(32,185),(64,525)]:
        mu = mean_bound(g)
        for j in range(22,42):
            scale = (mu+delta)*D/rows[min(25,j)-1][-1]*F(613,1000)**max(j-25,0)
            s = max(floor,F(1+upper(scale),10**6))
            if s<=4:
                choices.append((small(i)+F(c,g)+2*j,s*T/D,i,g,j,s))
    keep = []
    for row in sorted(choices):
        if not keep or row[1]<keep[-1][1]:
            keep.append(row)
    return keep


def logceil(x):
    k = x.numerator.bit_length()-x.denominator.bit_length()
    check(k>=0)
    return k+int(x > 2**k)


def finish(b,s,V,g=None):
    if s==0:
        return V[b]+2*b+F(2,2**b)
    check(2**(b-1)<g<=2**b)
    full = F(4,2**s)*(b+1+F(1,2**(b+1)))-F(2,2**s)
    thin = F(4*g*(b+1)+2,2**(b+s))
    return V[b+s]+min(full,thin)+F(b+1,2)+1


def solve(rows):
    p = period()
    menus = {i:menu(rows,i) for i in range(18,29)}
    V = [small(k) for k in range(34)]
    dyadic, worst = [], []
    def optimum(k,L,U,power):
        winner = (F(20*k),())
        seen = {}
        for i,options in menus.items():
            if k<i+14:
                continue
            P = ((U+2**i-1)//2**i)*2**i
            mult = 1 if power else 1+F(2**i,L)
            for price,e,_,g,j,s in options:
                load = e*P
                b = logceil(load)
                m = logceil(load/rho)
                v = price*mult
                for t in range(1+max(0,(m-39)//12+1)):
                    if t:
                        m = max(m,50)
                        check(load<=rho*2**m)
                        v += p+F(22*2**m,L)
                        m -= 12
                        load = rho*2**m
                        b = logceil(load)
                    front = seen.setdefault(b,[])
                    if not any(x<=load and y<=v for x,y in front):
                        front.append((load,v))
                        for h in [0,2,3,4,5]:
                            if b+h>=k:
                                continue
                            pad = 1 if power else 1+F(2**(b+h),L)
                            total = v+finish(b,h,V,ceil(load))*pad
                            winner = min(winner,(total,(i,g,j,str(s),t,b,h)))
        check(winner[1])
        return winner
    for k in range(34,90):
        v,w = optimum(k,2**k,2**k,True)
        V.append(v)
        dyadic.append([str(v),list(w)])
        if k<=42:
            continue
        def interval(l):
            L = l*2**(k-7)
            v,w = optimum(k,L,L+2**(k-7),False)
            return v/(k+ln(F(l,128),False)/ln(2,False)),l,w
        r,l,w = max(interval(l) for l in range(64,128))
        worst.append([upper(r),l,list(w)])
    limits = []
    for c in [8,10]:
        last = next(i+42 for i,row in enumerate(worst) if row[0]>=10**6*c)
        limits.append([last,max([7918992]+[x[0] for x in worst[:last-42]])])
    for ell in range(38,50):
        b = ell-6
        check(40+F(22*Q,Q-1)+(1+F(1,64*Q))*finish(b,0,V)<ell*p/12)
    return dict(period=str(p),universal=upper(p/12),limits=limits,
                dyadic=dyadic,worst=worst,means=[upper(mean_bound(2**j)) for j in range(2,7)],
                menus={str(i):[[g,j,str(s)] for _,_,_,g,j,s in items]
                       for i,items in menus.items()})

if __name__ == '__main__':
    data = json.loads(table.read_text())
    widths,rows = data["lanes"]
    blob = json.dumps([widths,rows],separators=(',',':')).encode()
    check(sha256(blob).hexdigest() == 'e4d86c3b1587baeda192f907a5c331e04fdb44d2f1bdbe93143cdec5ddef6f07')
    check(len(widths)==25 and all(w>=1600 and row[0]<6*w for w,row in zip(widths,rows)))
    transitions(widths,rows,T,H,314,D)
    report = dict(transfer=transfer(),strip_tests=strip_test(),
                  independent=independent(),**solve(rows))
    check(report['limits']==[[43,7938921],[80,9983046]])
    check(report['universal']==12133736 and report['transfer']==[7994480,9994498])
    if sys.argv[1:]==["--emit"]:
        print(json.dumps(dict(lanes=data['lanes'],report=report),separators=(',',':')))
    else:
        check(sys.argv[1:]==[] and data==dict(lanes=data["lanes"],report=report))
        print("Verified",report['universal'],report['limits'],report['transfer'])
