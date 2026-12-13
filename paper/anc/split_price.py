"""Verify the split-output sorting bound by exact integer arithmetic."""
from bisect import bisect_right
from guard_price import polygon, require


def verify(D, x, y, Y):
    # All probability arguments have denominator dividing N, including
    # products of two knots followed by a threshold map.
    M = 20*D
    N = 1000*M*M*316
    W = 10**8*N*Y
    u = W//N
    grid = [p*(N//D) for p in x]
    val = [t*(W//Y) for t in y]
    slopes = []
    for i in range(len(x)-1):
        s, r = divmod(val[i+1]-val[i], grid[i+1]-grid[i])
        require(r == 0)
        slopes.append(s)
    require(slopes[0] <= 64*u and N//2 in grid)

    def h(p):
        require(0 <= p <= N)
        i = min(len(slopes)-1, bisect_right(grid, p)-1)
        return val[i]+(p-grid[i])*slopes[i]

    V, B, C = (t*(W//100000) for t in (140002, 188305, 256800))
    require(W % 100000 == 0 and N % 1000 == 0)
    def check(label, gap):
        print(label, gap*10**12//W, flush=True)
        require(gap >= 0, label)

    q, e, m, k = (z*(N//1000) for z in (250, 375, 500, 832))
    check("PF", B+C+W//2-2*W+h(m)-3*V)
    check("PP same", 2*B+C-2*W+h(m)-4*V)
    check("PP opposite", 5*W//4+2*h(q)+2*h(e)-4*V)
    for d, G, t in [(1,B,N-q),(2,C,k)]:
        check(("HF",d), ((d+1)*t-e)*u+h(t)+h(e)-G-V)
        check(("HP low",d), ((d+1)*t+(N-e)-2*q)*u+h(t)+h(e)+h(q)-G-2*V)
        if d == 1:
            discount = W//40
            check("HP high", C+h(m)-W-2*V-discount)
            check("discounted HP high", W//2+h(m)+h(q)-2*V+discount)
        else:
            check("H2P high", 3*t*u-W+B+h(m)+h(t)-G-2*V)
        for j, J, t2 in [(1,B,N-q),(2,C,k)]:
            check(("HL",d,j), ((d+1)*t+(j+1)*t2-N)*u+h(t)+h(t2)-G-J)
        check(("HH",d,1), (d+1)*t*u+h(m)+h(t)-G-B)
    check("H2H2", (3*k+N-e)*u+h(e)+h(k)-2*C)

    def mul(p, a):
        require(p % 1000 == 0)
        return (p//1000)*a

    s = [213,199,184,171,150,130,105,75,48,24,0]
    s += [-v for v in s[-2::-1]]
    bends = [i*(N//20) for i in range(21)]
    mesh = sorted(set(grid+bends))
    require(all(p % (N//M) == 0 for p in mesh))
    def price(p):
        i, r = divmod(20*p, N)
        tilt = s[i]*N if not r else s[i]*(N-r)+s[i+1]*r
        require((V+W+h(p)) % 2 == 0 and u % 1000 == 0)
        return (V+W+h(p))//2 + tilt*(u//1000)

    def vs_pair(p):
        w, v = mul(p,581), p+mul(N-p,265)
        return price(w+v-p)+(p-2*w)*u+h(v)+h(w)-h(p)-2*V
    extra = [(1000*b-265*N)//316 for b in bends if 265*N < 1000*b < 581*N]
    require(all((1000*b-265*N) % 316 == 0 for b in bends))
    check("P pool", min(map(vs_pair, grid+extra)))

    def guarded_pool(p, r, d, a, b):
        w = r+mul(p-r,b)
        v = m+p-r+mul(m-p+r,a)
        return ((d+1)*v+(d-1)*w-d*p)*u+h(w)+h(v)-h(p)
    for d, G, a, b in [(1,B,134,413),(2,C,243,575)]:
        check(("H pool",d), min(guarded_pool(p,r,d,a,b)-G
              for p in grid for r in (p//2,min(m,p))))

    # A has an arbitrary guard of bias p. In the next three tests
    # its realized value is the OR of its guard and a fresh .595 bit.
    def high(p):
        v = p+mul(N-p,595)
        return 2*v*u+h(v)-price(p)
    for label, rem in [
            ("AF", h(e)-e*u-V),
            ("AP low", (N-e-2*q)*u+h(q)+h(e)-2*V),
            ("AP high", h(m)+B-W-2*V),
            ("AL1", W-2*q*u+h(q)-B),
            ("AL2", 2*W-3*(N-k)*u+h(k)-C)]:
        check(label, min(map(high,mesh))+rem)
    check("A opposite", 2*min(map(high,mesh))-W)

    # The four threshold parameters are the maximum on 00, then the
    # minima on 00, 10, 01. On 11 both outputs are one.
    def joint(p, z, r, d, a, b, l, j):
        require(0 <= b <= min(a,l,j) and max(a,l,j) <= 1000)
        zero = N-p-z+r
        w = r+mul(zero,b)+mul(p-r,l)+mul(z-r,j)
        v = N-zero+mul(zero,a)
        high = v-(p-r)+mul(p-r,l)
        return (2*v+(d-1)*high)*u+h(w)+h(v)
    for d, G, pars in [(1,B,(348,16,49,942)),(2,C,(448,181,662,337))]:
        check(("AH",d), min(joint(p,m,r,d,*pars)-price(p)-G
              for p in mesh for r in (p//2,min(m,p))))

    def apool(p,z,r):
        w = r+mul(z-r,470)
        v = p+z-r+mul(N-p-z+r,260)
        return (2*v-z)*u+h(w)+h(v)
    def aa(p,z,r):
        return joint(p,z,r,1,487,286,403,403)
    for tag, fn, cost in [("A pool",apool,h),("AA",aa,price)]:
        left, right = list(map(price,mesh)), list(map(cost,mesh))
        worst = W
        for i,p in enumerate(mesh):
            for j,z in enumerate(mesh):
                if tag == "AA" and i>j:
                    continue
                gap = min(fn(p,z,p*z//N),fn(p,z,min(p,z)))-left[i]-right[j]
                if gap < worst:
                    worst = gap
                    require(gap >= 0, tag, p, z, gap)
        check(tag,worst)


if __name__ == "__main__":
    verify(*polygon())
