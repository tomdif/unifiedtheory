"""Arb checks for WILSON_DELAYED_ENTROPY.md. No Wilson integral is evaluated."""
import json
from collections import namedtuple

from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Use the regular interpreter to check all inequalities")
ctx.prec = 160

Row = namedtuple("Row", "n x0 floor pivot power increment purity d2 bulk rate")
ROWS = [
    Row(3500, "6.817", "6.799", "6.828", "1.62", "0.038",
        "0.938", "0.06425", "0.0045535", "0.019"),
    Row(3500, "6.805", "6.769", "6.828", "1.62", "0.006",
        "0.93765", "0.06464", "0.0045779", "0.0048"),
    Row(35000, "6.783", "6.748", "6.807", "1.59", "0.009",
        "0.937", "0.065427", "0.0046291", "0.0066"),
    Row(35000, "6.781", "6.743", "6.807", "1.59", "0.002",
        "0.93694", "0.065493", "0.0046332", "0.0021"),
    Row(350000, "6.7779", "6.739", "6.8055", "1.565", "0.001",
        "0.93685", "0.06560", "0.0046402", "0.0013"),
]
CELLS = (2048, 4096, 8192)
r, a, u, rho = A(7)/4, A(4)/7, A("0.79"), A("0.00004")
boost, switch, end = A("1.35"), A("7.1"), A(16)


def y(x):
    return (-x).exp().log1p()


def f(x):
    return 1/(1+x.exp())


def h(x):
    return y(x)+x*f(x)


def g(x, b=r):
    return b*y(x/b)-y(x)


def slope(x):
    return f(x/r)-f(x)


def intervals(lo, hi, count):
    assert lo < hi
    for j in range(count):
        left = lo + j*(hi-lo)/count
        right = lo + (j+1)*(hi-lo)/count
        yield left.union(right)


def certify(row):
    n = row.n
    x0, xc, pivot, power, inc = map(A, row[1:6])
    eps = A(7)/(2*n)
    cap, d = 1+eps, 8*eps
    ell = xc-inc
    assert n >= 3500 and 1 < cap < r
    assert 6 < xc-d < xc < x0 < pivot < switch
    assert 0 < inc and 1 < power < 3 and 1 < boost < 3
    assert (-g(x0, A(2))).exp() < A(row.purity)
    assert pivot-(pivot-x0)*(r*cap**2)**power > xc

    # Intermediate shapes and half-clock enlargement, for either first order.
    assert 2*cap/r < A("1.15")
    assert xc-(switch-ell) > A("6.3")
    for b in (A(2), r):
        z = 1-1/b
        assert z*xc > 1 and 4*(-6*z).exp() < 1/b
        lo = 1/(1+(-xc/b).exp())-(-z*xc).exp()
        hi = b+(1+xc)*(d-z*xc).exp()
        assert d*lo > (cap**3-1)*hi
        assert (A("1.15")*b/(b-1))**3*(-A("6.3")/b).exp() < A(2).log()

    def pressure(x):
        return 3*r*y(x/r)-cap*x*f(cap*x/r)+4*cap*(h(x-d)-y(x))

    early = power*cap**(power-3)
    for x in intervals(xc, x0, CELLS[0]):
        assert pressure(x) < early*(pivot-x)*slope(x)

    # The actual third clock is floor(ut), between w_min*t and u*t.
    w_min = u-eps/7
    assert 0 < a < w_min < u < 1 and rho < (-A(10)).exp()
    c_min, c_max = r/(u-a), r/(w_min-a)
    d_min, d_max = (r-u)/(u-a), (r-w_min)/(w_min-a)
    assert 11*d_min > c_max
    assert 11*d_min*(d_min+1) > (2*d_max+1)*c_max
    ratio = (r*cap)**(-4)
    base = g(xc)+(1-ratio)*h(xc-d)
    cap_entropy = h(-rho.log())
    advance = cap**boost-1
    for x in intervals(xc, switch, CELLS[1]):
        X = x+advance*(x-ell)
        # Bounds on the two earlier excited sums for every spatial change.
        high = (r*cap**4*(base-ratio*g(X))+(a/r)*rho).expm1()
        low = ((y(u*X/r)-u*y(X/r))/(r*cap**2)-u*eps/(100*r**2)).expm1()
        assert 0 < low < high
        log_ratio = (high/low).log()
        assert c_min*log_ratio > 10
        entropy = low*(low/high)**d_max*(1+c_min*log_ratio)/(1+rho)
        assert 0 < entropy < cap_entropy
        cost = cap**2*(pressure(x)+boost*(x-ell)*slope(x))
        assert cost < A("0.01")
        assert cost < 3*r*entropy

    # Linear comparison from 7.1 on. Beyond 16 the majorants decrease.
    for x in intervals(switch, end, CELLS[2]):
        assert pressure(x)+(x-ell)*slope(x) < 0
    z = 1-cap/r
    assert z*end > 1
    tail = (3*r*(1+(-end/r).exp())
            +4*(1+end)*d.exp()*((-end).exp()+(-z*end).exp())
            +(switch-ell)*(ell*eps/r).expm1())
    assert tail < ell
    rate = (switch-ell)/(2*r*cap**3*((switch-ell)/inc)**(1/boost))
    assert rate > A(row.rate) > 0

    # Two-cube and bulk corollaries including the two nonaligned end steps.
    n_cube = 8*n//7
    assert 7*n_cube == 8*n
    coef = h(x0/r)/(r**3*(1+cap)*(1+cap**2))
    bracket = g(x0)-r**4*coef
    assert bracket < 0
    for k, bound in [(2, A(row.d2)), (64, A(row.bulk)*64**4)]:
        assert k-A(7)/n_cube > r
        assert k**4*coef+(1-A(7)/(k*n_cube))**(-4)*bracket > bound
    assert g(A("6.7"), A(2)) > A(row.d2)
    assert (A("2.3")**3*A("-3.35").exp()).expm1() < (-A(row.rate)).exp()
    return dict(row._asdict(), cube_n_min=n_cube)


if __name__ == "__main__":
    print(json.dumps({
        "scope": "Finite scalar inequalities only. The Wilson inputs remain conditional.",
        "precision_bits": ctx.prec,
        "cells_per_row": list(CELLS),
        "rows": [certify(row) for row in ROWS],
    }, sort_keys=True, indent=2, allow_nan=False))
