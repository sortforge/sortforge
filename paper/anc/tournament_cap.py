"""Upper bound for a bounded first release on a minimum tournament."""
from fractions import Fraction

from butterfly_price import certificate, require


def verify(D, x, y, Y, loss):
    # A two-sided price certificate gives an upper bound as well.
    # Use P directly since h <= P + 4 delta at all arguments.
    require(len(x) == len(y) and 2*x[len(x)//2] == D)

    def conjugate(d):
        return Fraction(max(2*D*v + d*(2*p-D)*Y for p, v in zip(x, y)), 2*D*Y)

    m = 24
    g = [conjugate(d) for d in range(m)]
    # Conditional on j > m, the weighted mean of j-2 is m.
    cap = sum(g[abs(j-2)] / 2**j for j in range(1, m+1)) + (g[0]+m//2)/2**m
    require(m % 2 == 0)
    require(g[0] == Fraction(y[len(x)//2], Y))
    return cap - g[0]


if __name__ == "__main__":
    offsets = []
    _, upper = certificate(9, 48, 150, verbose=True,
                           check_polygon=lambda *args: offsets.append(verify(*args)))
    # upper = P(1/2)+4 delta. Add the uniform error exactly once.
    bound = upper + offsets[0]
    print("ceiling in units of 10^-12", -(-bound*10**12 // 1))
    require(bound <= Fraction(1381416535709, 10**12))
