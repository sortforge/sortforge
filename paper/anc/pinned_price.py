"""Exact integer checks for pinned_price.tex. Run with Python 3.10+."""
from bisect import bisect_right
from fractions import Fraction

from butterfly_price import certificate, require


def verify(D, x, y, Y, loss):
    # h(x_i/D) = y_i * scale / denom. No floating-point operations.
    scale = 10**13
    denom = Y * (scale + loss)
    require(len(x) == len(y) and x[0] == y[0] == 0 and x[-1] == D)
    require(y[1] * scale * D <= 80 * x[1] * denom, "endpoint slope")
    mid = len(x) // 2
    score, i = max((y[i] * scale * D + (D//2 - x[i]) * denom, i)
                   for i in range(mid+1))
    require(D == 2*x[mid] and D <= 5*x[i] <= 2*D)
    require(Fraction(x[i], D) == Fraction(6103, 16384))
    ff = Fraction(score, D*denom)

    def ordinate(t):
        # Round 3*y(t/(3D)) down, where y is linearly interpolated.
        j = bisect_right(x, t//3) - 1
        return 3*y[j] + (y[j+1]-y[j])*(t-3*x[j])//(x[j+1]-x[j])

    # On a knot interval the output terms are concave and -h(p) is affine.
    gap = min(ordinate(2*p) + ordinate(2*(D-p)) - 3*v
              for p, v in zip(x[:mid+1], y[:mid+1]))
    fp = Fraction(denom + scale * gap, 3*denom)
    print("FF tail probability", Fraction(x[i], D))
    for label, bound in (("FF per input", ff), ("FP", fp)):
        print(label, "lower bound in units of 10^-12", bound * 10**12 // 1)
    require(ff > Fraction(1330793, 10**6) and fp > Fraction(138247, 100000))


if __name__ == "__main__":
    certificate(5, 12, 80, audit=True)
    certificate(12, 64, 180, verbose=True, check_polygon=verify)
