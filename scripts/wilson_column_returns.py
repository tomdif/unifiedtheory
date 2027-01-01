"""Arb replay of the adaptive one-site bounds in WILSON_COLUMN_RETURNS.md."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path

from flint import arb as A, ctx

CASES = [
    ("0.4", "0.87", 5), ("0.42", "0.62", 6),
    ("0.422", "0.59", 6), ("0.4238", "0.56", 6),
    ("0.431", "0.43", 6), ("0.4348", "0.34", 6),
    ("0.4358", "0.31", 6), ("0.44", "0.15", 6),
    ("0.441", "0.078", 6), ("0.4413", "0.05", 7),
    ("0.4414", "0.045", 8), ("0.4415", "0.023", 9)
]


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ceiling(x):
    return int((x * 10**10).upper().ceil().unique_fmpz())


def parameters(beta):
    b = Q(beta)
    g = b / 4
    t = 10*b**2 / (8 + 26*b**2)
    d = 25*b**4 / (12*(8 + 26*b**2)) * (1 + t/(3*(1-t)))
    require(0 < b <= Q("0.4415") and 25*b*b < 8 and 0 < t < Q(3, 20),
            "tilt range")
    require(4*d < 1 and 0 < 6*g < Q("0.663"), "heat bath and variance")
    for q in range(5):
        center = ((6-q)*g + 5*q*g**2)/(1-q*d/4)
        require(max(center, 5*g + g*center) < 1, "local star convergence")
    cost = g**2 - d/4
    require(0 < cost < Q(1, 80), "diagonal")
    return A(g.numerator)/g.denominator, A(cost.numerator)/cost.denominator


@lru_cache(None)
def neighbors(i):
    return tuple([6*(i//6)+j for j in range(6) if i%6//2 != j//2]+[i-6, i+6])


def leaves(i, live):
    # The two vertical legs and the largest remaining parallel pair in the plane.
    groups = [[j for j in live if j//6 == i//6 and j%6//2 == a] for a in range(3)]
    leaf = [j for j in live if j//6 != i//6] + max(groups, key=len)
    require(len(leaf) <= 4 and all(j in neighbors(i) and
            all(h not in neighbors(j) for h in leaf) for j in leaf), "induced star")
    return len(leaf)


def row(beta, exponent, depth):
    g, cost = parameters(beta)
    rate = A(exponent)
    w = [A(j*rate).cosh() for j in range(depth+1)]
    den = 1 - g*(4+2*w[1])
    require(den > 0 and 0 < rate < A("0.871") and depth <= 9, "Green function")
    base = [x/den for x in w]

    @lru_cache(None)
    def radial(eigen, n):
        s = 1 - g*eigen
        p = (s*s-4*g*g).sqrt()
        return (2*g/(s+p))**n/p

    @lru_cache(None)
    def green(i, j):
        n = abs(i//6 - j//6)
        a, b = i%6, j%6
        same = int(a//2 == b//2)
        return (radial(4,n) + (3*same-1)*radial(-2,n)
                + (6*int(a == b)-3*same)*radial(0,n))/6

    counts = [0]*(depth+1)
    # Each entry stores a deleted vertex, its unscaled LDL row on the
    # earlier vertices, the reciprocal pivot and the reduced right side.
    past = [(2, (), 1/green(2,2), base[0])]
    def visit(i):
        k = len(past)-1
        counts[k] += 1
        rhs = base[abs(i//6)]
        coeff, lower_row = [], []
        diag = green(i,i)
        for j, lower, inv, val in past:
            a = green(i,j)
            for b, c in zip(lower, coeff):
                a -= b*c
            h = a*inv
            coeff.append(h)
            lower_row.append(a)
            rhs -= h*val
            diag -= h*a
        require(rhs > 0 and diag >= A("0.9999"), "Schur elimination")
        if k == depth:
            return g*rhs
        removed = {j for j, *_ in past}
        live = [j for j in neighbors(i) if j not in removed]
        q = leaves(i, live)
        past.append((i, lower_row, 1/diag, rhs))
        total = w[abs(i//6)] + sum(visit(j) for j in live)
        past.pop()
        return g*diag*total/(1+q*cost*diag)

    value = 4*visit(0)
    require(value < A("0.999999"), "infinite column contraction")
    return dict(beta=beta, rate=exponent, depth=depth, visited=counts,
                infinite_row_1e10=ceiling(value), finite_row_1e10=ceiling(value)+100)


def collar():
    g = A("0.110375")
    rho = A(7)/5
    alpha = A("0.87")
    K = 7/((1-6*g)**2 * (1-g*(4+2*rho.cosh())))
    require(0 < K < 800, "walk bound")
    decay = rho - alpha
    # For spatial rows at least 128 levels from both end planes.
    far = 2*24*g*800*(-64*decay).exp()/(1-(-decay).exp())
    ends = 24*g*800*(-128*decay).exp()
    hit = 127*24*g*14*800**2 * (-rho*192 + 64*alpha).exp()
    delta = A("0.663")**55 / (1-A("0.663"))
    distortion = (1+4*delta/80)**9-1
    require(far + ends + hit + distortion < A("1e-8"), "finite correction")
    return dict(width=128, walk_constant=800, row_addition_1e10=100)


def run(bits):
    ctx.prec = bits
    return dict(collar=collar(), rows=[row(*args) for args in CASES])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bits", type=int, choices=(160, 256), default=160)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    s = json.dumps(run(args.bits), indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data/wilson_column_returns.json").write_text(s)
    print(s, end="")
