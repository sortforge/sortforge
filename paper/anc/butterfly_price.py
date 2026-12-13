"""Two-sided rational certificate for the binary collision price.

No inputs or floating-point dependencies. Python 3.10+. See butterfly_price.tex.
All assertions needed for certification are explicit exceptions, even under -O.
"""
from bisect import bisect_right
from math import isqrt
from fractions import Fraction


def require(ok, *data):
    if not ok:
        raise ArithmeticError(data)


def certificate(m=14, tail=80, rounds=200, verbose=False, audit=False,
                check_polygon=None):
    require(3 <= m <= 18 and 3 <= tail <= 100 and rounds > 0)
    # Nodes x/D, heights y/Y. Every spacing divides D. Internal heights
    # are kept in units 1/Z so slopes at denominator Y are integers.
    D = 1 << (m + tail)
    H = D * D
    Z = 1 << 200
    Y = H * Z
    x = [0]
    for e in range(tail, 1, -1):
        a = D >> e
        parts = 1 << max(m-2, m - (e-2)//4)
        x.extend(range(a, 2*a, a//parts))
    x.append(D//2)
    mid = len(x) - 1
    x.extend(D-u for u in x[-2::-1])
    N = 2*mid
    X = [a*D for a in x]
    require(x[0] == 0 and x[mid]*2 == D and x[-1] == D)
    require(all(b > a and D % (b-a) == 0 for a,b in zip(x,x[1:])))
    # The iteration merely proposes a polygon. Its convergence is
    # irrelevant to the verifier, which starts below.
    def terms(t):
        t = min(t, H-t)
        i = bisect_right(X, t)-1
        return i, (t-X[i]) * (H // (X[i+1]-X[i]))

    batch = []
    for a in x[1:mid+1]:
        i,l = terms(a*a)
        j,r = terms(2*D*a-a*a)
        batch.append((2*Z*a*(D-a), i,l,j,r))
    z = [0]*(mid+2)
    for _ in range(rounds):
        z = [0]+[(v + H*(z[i]+z[j]) + (z[i+1]-z[i])*l +
                 (z[j+1]-z[j])*r)//(2*H) for v,i,l,j,r in batch]+[0]
    y = [h*H for h in z[:-1]]
    y.extend(reversed(y[:-1]))

    # Verifier. P(t/H) = (s[i]*t + b[i])/Y on [X[i], X[i+1]].
    require(len(y) == len(X) == N + 1, "knot/height count")
    s = [(y[i+1]-y[i])//(X[i+1]-X[i]) for i in range(N)]
    b = [y[i]-s[i]*X[i] for i in range(N)]
    require(y[0] == y[-1] == 0 and y == y[::-1])
    require(all(x[i]+x[N-i] == D for i in range(N+1)))
    for i in range(N):
        require(s[i]*X[i+1]+b[i] == y[i+1], "slope", i)
        if i:
            require(s[i-1] >= s[i], "concavity", i, s[i-1]-s[i])
    def value(t):
        i = min(N-1, bisect_right(X,t)-1)
        return s[i]*t+b[i]

    # Diagonal Bellman residual upper bound. On a cell the two output
    # secant errors are bounded by range * slope variation / 4.
    def variation(l,r):
        return s[bisect_right(X,l)-1]-s[bisect_right(X,r-1)-1]

    delta = 0
    worst = None
    for i in range(mid):
        a,c = x[i],x[i+1]
        l,r = a*a,c*c
        u,w = 2*D*a-l,2*D*c-r
        left = 2*Z*a*(D-a) + value(l) + value(u) - 2*y[i]
        right = 2*Z*c*(D-c) + value(r) + value(w) - 2*y[i+1]
        if a == 0:
            # At [0,c] use P(t) <= initial_slope*t and mean conservation.
            num,den = c, isqrt(c*(D-c))
        else:
            # Square branch lies below its chord, the other above it.
            bonus = (r-l)*variation(l,r) + (w-u)*variation(u,w)
            curvature = (c-a)**2 * (2*Z - s[bisect_right(X,r-1)-1]
                                    + s[bisect_right(X,u)-1])
            num = 4*max(left,right) + bonus + max(curvature,0)
            den = 8*D*Z*isqrt(a*(D-a))
        d = (num*10**13 + den-1)//den
        if d > delta:
            delta, worst = d, i
    lower = Fraction(y[mid],Y)
    upper = lower + Fraction(4*delta,10**13)
    if verbose:
        print("knots",N+1,"delta",delta,"worst interval",worst,flush=True)

    # Certify the independent gate inequality on every pair of knots.
    # A rectangle is closed using upper tangents on inputs, lower chords
    # on outputs and the four corners of a separately concave expression.
    def chord(a,c):
        lo,hi = value(a),value(c)
        return lambda t: lo+(hi-lo)*(t-a)//(c-a) if a<c else lo

    boxes = 0
    loss = 0
    todo = [(0,mid,0,N)]
    while todo:
        i,j,k,l = todo.pop()
        if i>l or i+k>N:
            continue
        boxes += 1
        p,q,r,t = x[i],x[j],x[k],x[l]
        if j==i and k==l:
            slack = (Z*(D*(p+r)-2*p*r) - (Z//2)*(p-r)**2
                     +value(p*r)+value(D*(p+r)-p*r)-y[i]-y[k])
            if slack < 0:
                den = Z*(D*(p+r)-2*p*r)
                loss = max(loss, (-slack*10**13+den-1)//den)
            continue
        a,c = min(N-1,(i+j)//2), min(N-1,(k+l)//2)
        lo = chord(p*r,q*t)
        hi = chord(D*(p+r)-p*r,D*(q+t)-q*t)
        def ok(u,v):
            cost = Z*(D*(u+v)-2*u*v) - (Z//2)*(u-v)**2
            return (s[a]*D*u+b[a]+s[c]*D*v+b[c] <=
                    cost+lo(u*v)+hi(D*(u+v)-u*v))
        if ok(p,r) and ok(p,t) and ok(q,r) and ok(q,t):
            continue
        if j-i >= l-k:
            todo.extend([(i,a,k,l),(a+1,j,k,l)])
        else:
            todo.extend([(i,j,k,c),(i,j,c+1,l)])
    if audit:
        # Slow independent cross-check on a small grid. No box pruning.
        naive = 0
        for i,p in enumerate(x):
            for j,q in enumerate(x):
                den = Z*(D*(p+q)-2*p*q)
                gap = y[i]+y[j]-value(p*q)-value(D*(p+q)-p*q)-den+(Z//2)*(p-q)**2
                if gap > 0:
                    naive = max(naive,(gap*10**13+den-1)//den)
        require(naive == loss, naive, loss)
        for i in range(mid):
            for j in range(17):
                t = X[i]+j*(X[i+1]-X[i])//16
                # Direct rational evaluation, with no derivative estimate.
                vv = Fraction(t*(H-t),H*H)
                def interp(arg):
                    k = bisect_right(X,arg)-1
                    return Fraction(y[k],Y)+Fraction(y[k+1]-y[k],Y)*(arg-X[k])/(X[k+1]-X[k])
                lo = Fraction(t*t,H)
                res = vv+(interp(lo)+interp(2*t-lo))/2-interp(t)
                require(res <= 0 or res**2 <= vv*Fraction(delta,10**13)**2)
    if verbose:
        print("boxes",boxes,"loss",loss,flush=True)
    if (m,tail,rounds) == (14,80,200):
        require((N+1, boxes, loss, delta) == (778243, 3186746, 4302, 22471))
        require(Fraction(10**13, 2*(10**13+loss)) >= Fraction(499999, 10**6),
                "normalized mismatch coefficient")
    if check_polygon is not None:
        check_polygon(D, x, y, Y, loss)
    return lower*10**13/(10**13+loss),upper


if __name__ == "__main__":
    certificate(5, 12, 80, audit=True)
    low, high = certificate(verbose=True)
    require(Fraction(1266434579021,10**12) < low <= high < Fraction(1266434588555,10**12))
    print("enclosure in units of 10^-12:", low*10**12//1, -(-high*10**12//1))
