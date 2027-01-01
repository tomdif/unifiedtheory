"""Exact response checks for WILSON_SEAM_PAIRS.md.

Clear positive denominators. On a rectangular domain use tensor product
Bernstein coefficients and dyadic subdivision with integer arithmetic.
No floating-point estimates enter the bound.
"""

from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import sympy as sp
import json

if not __debug__:
    raise RuntimeError("Please keep assertions on.")

x, h = sp.symbols("x h")
A = Q(563, 1000)
scale = 10**9


def subdivide1(row):
    left, right = [], []
    n = len(row) - 1
    while row:
        left.append(row[0] << n)
        right.append(row[-1] << n)
        row = [a + b for a, b in zip(row, row[1:])]
        n -= 1
    return left, right[::-1]


def transpose(grid):
    return [list(row) for row in zip(*grid)]


def prove(poly, xl, xu, hu):
    n = poly.degree(x)
    m = poly.degree(h)
    terms = poly.terms()
    # Convert the two power variables to parameters in [0,1], then to Bernstein.
    # B_k(x^j)=C(k,j)/C(n,j) is the coefficient at k.
    xx = [
        [
            sum(
                comb(i, j) * xl ** (i - j) * (xu - xl) ** j * Q(comb(k, j), comb(n, j))
                for j in range(min(i, k) + 1)
            )
            for i in range(n + 1)
        ]
        for k in range(n + 1)
    ]
    hh = [[hu**j * Q(comb(k, j), comb(m, j)) for j in range(m + 1)] for k in range(m + 1)]
    rows = [[sum(int(coef) * X[i] * H[j] for (i, j), coef in terms) for H in hh] for X in xx]
    from math import lcm

    mult = lcm(*(c.denominator for row in rows for c in row))
    grid = [[int(v * mult) for v in row] for row in rows]
    cells = depth = 0

    def visit(z, lev):
        nonlocal cells, depth
        if min(min(row) for row in z) > 0:
            cells += 1
            depth = max(depth, lev)
            return
        assert all(z[i][j] > 0 for i in (0, -1) for j in (0, -1)), (lev, n, m)
        assert lev < 60
        if m == 0 or lev % 2 == 0:
            left, right = zip(*(subdivide1(row) for row in transpose(z)))
            visit(transpose(left), lev + 1)
            visit(transpose(right), lev + 1)
        else:
            left, right = zip(*(subdivide1(row) for row in z))
            visit(left, lev + 1)
            visit(right, lev + 1)

    visit(grid, 0)
    return dict(degrees=[n, m], leaves=cells, depth=depth)


def verify(expr, xl, xu, hu=Q(1)):
    num, den = sp.together(expr).as_numer_denom()
    # Ensure a common sign if the symbolic rational representation was flipped.
    if den.subs({x: xl, h: 0}) < 0:
        num = -num
        den = -den

    def as_integer(p):
        return sp.Poly(p, x, h, domain=sp.QQ).clear_denoms(convert=True)[1]

    return [prove(as_integer(poly), xl, xu, hu) for poly in (num, den)]


def interval(low, high, a, b, c, f, t, u, target):
    low, G, a, b, c, f, t, u, target = map(Q, (low, high, a, b, c, f, t, u, target))
    M = G**2 / 2 * (1 + G**2 / 8)
    assert M < Q(4, 13) and (1 - M / 4) ** 2 * (1 + A * M) >= 1
    assert 0 < low < G < 1 and 0 < target < 1
    assert all(p > 0 for p in [a, b, c, f, t, u]) and 5 * G < G + 8 / G
    assert a + b * (5 * G) ** 2 / (1 + c * (5 * G) ** 2) < 1
    assert f + t * (4 * G) ** 2 / (1 + u * (4 * G) ** 2) < 1

    def d(r):
        return G**2 * r * r * (Q(2) / (8 + r * r + G * G) + 1 / (8 + (r - G) ** 2)) / 36

    q = 1 - h * h / (24 + Q(3, 2) * h * h)
    D = (x + G) ** 2
    z = (x * x + 2 * low**2 / 3 - x * G * h / 3) / (12 + Q(9, 8) * D) + low**2 / 36 * (
        1 - h * h / 16
    ) / ((1 + D / 16) * (1 + D / 24)) ** 2
    one = a + b * x * x / (1 + c * x * x)
    two = f + t * x * x / (1 + u * x * x)
    avg = a + b * (x * x + 2 * low**2 / 3 - G * x * h / 3) / (1 + c * D)
    assert 4 + 30 * A * d(5 * G) < 5 * target
    assert Q(245, 100) ** 2 > 6
    cert = {}
    cert["first"] = verify((1 - one) - q * (1 - z + 2 * A * d(x)), Q(0), 5 * G, 6 * G)
    cert["second"] = verify((1 - two) ** 2 - q * (1 - avg) ** 2, Q(0), 4 * G, 6 * G)
    for z0, z1, upper, key in [(0, 3, x + G, "row_low"), (3, 5, 4 * G, "row_high")]:
        keep = f + t * (low**2 + Q(3, 5) * x * x) / (1 + u * upper**2)
        cert[key] = verify(target - (1 - keep + 5 * A * d(x)), G * z0, G * z1)
    row2 = (30 * G * G / 16) ** 2 * target
    rate = Q(1) - Q(1 + isqrt((scale**2 * row2) // 1), scale)
    assert rate > 0 and row2 <= (1 - rate) ** 2
    star = 1 - Q(245, 100) * G / 4
    hb = rate * star / (6 + rate * star)
    return dict(
        interval=list(map(str, (low, G))),
        first=list(map(str, (a, b, c))),
        second=list(map(str, (f, t, u))),
        target=str(target),
        polynomials=cert,
        scaled_decimated=(scale * rate) // 1,
        scaled_hb=(scale * hb) // 1,
        scaled_diffusion=(3 * scale * hb) // 1,
    )


def geometry(n):
    def adj(p):
        return [
            tuple((j + s * (i == d)) % n for i, j in enumerate(p)) for s in (-1, 1) for d in range(3)
        ]

    base = (0, 0, 0)
    neighbors = adj(base)
    paths = {}
    for j in neighbors:
        for k in adj(j):
            if k == base:
                continue
            paths.setdefault(k, set()).add(j)
    assert sum(map(len, paths.values())) == 30 and max(map(len, paths.values())) <= 2
    return [len(paths), max(map(len, paths.values()))]


def main():
    rows = [
        interval(".72", ".74", ".038", ".049", ".08", ".0535", ".039", ".1", ".928"),
        interval(".74", ".744", ".041", ".05", ".08", ".0575", ".04", ".1", ".9223"),
        interval(".744", ".7453", ".041", ".05", ".08", ".058", ".04", ".1", ".9215"),
    ]
    result = dict(
        rows=rows,
        denominator=scale,
        coefficient=str(A),
        torus={str(n): geometry(n) for n in (4, 6, 8, 10)},
    )
    out = Path(__file__).resolve().parents[1] / "data" / "wilson_seam_pairs.json"
    out.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    for row in rows:
        print(
            row["interval"],
            row["scaled_decimated"],
            row["scaled_hb"],
            row["scaled_diffusion"],
            sum(p["leaves"] for cert in row["polynomials"].values() for p in cert),
        )


if __name__ == "__main__":
    main()
