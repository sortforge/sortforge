"""Upper bound for the three local rules specified in split_price.tex."""
from fractions import Fraction as Q

from butterfly_price import certificate, require


def ceiling(D, x, y, Y, loss):
    # Subtract P(1/2) before returning. The caller adds the certified
    # upper envelope back with the appropriate total coefficient.
    def peak(d, lo=Q(0), hi=Q(1)):
        # A polygon plus a linear form attains its maximum at an
        # interval endpoint or an enclosed knot.
        vals = [Q(max(v*D+d*p*Y for p, v in zip(x, y)
                      if lo*D <= p <= hi*D), D*Y)]
        for z in (lo, hi):
            i = next(i for i in range(len(x)-1) if x[i] <= D*z <= x[i+1])
            t = (D*z-x[i])/(x[i+1]-x[i])
            vals.append(((1-t)*y[i]+t*y[i+1])/Y + d*z)
        return max(vals)

    a = Q(1401, 10000)
    B = max(peak(2, Q(1,2), (1+a)/2), peak(2, (7+a)/8, Q(1))) - Q(1,2)
    C = (peak(3)+peak(1))/2
    mid = Q(y[len(x)//2], Y)
    return (2*B+C-2+mid)/4 - mid


if __name__ == "__main__":
    terms = []
    _, envelope = certificate(9, 48, 150, check_polygon=lambda *args: terms.append(ceiling(*args)))
    cap = envelope + terms[0]
    print("upper bound in 10^-12", -(-cap*10**12//1))
    require(cap < Q(14025,10000))
