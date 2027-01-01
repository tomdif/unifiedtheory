"""Integer certificate for WILSON_SPATIAL_POLE.md.

After clearing and cancelling denominators the degree is at most 19 in
each squared cosine and at most 3 along each linear parameter segment.
Tensor interpolation is over the integers with common denominators.
No floating point arithmetic or nonstandard package is needed.
"""

from functools import lru_cache
from itertools import product
from math import prod, lcm, comb
from pathlib import Path
import json

N = 19
GRID = range(N + 1)
CUBE = list(product(GRID, repeat=3))
SIGNS = list(product((-1, 1), repeat=3))
ENDPOINTS = ((128, 96), (48, 16), (32, 8), (8, 0))
OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_spatial_pole.json"


@lru_cache(None)
def fractions(v):
    # Common denominator and the unnormalized sums in (11).
    D = 1
    E = [0] * 3
    R = 0
    for sg in SIGNS:
        b = [1 + u * s for u, s in zip(v, sg)]
        S = 6 - sum(b)
        d = (S - 1) * (S + 3)
        p = D * prod(b) ** 2
        d0 = 3 * p * (S + 1)
        E = [e * d + d0 * k for e, k in zip(E, b)]
        R = R * d + p * (S + 5)
        D *= d
    return D, E, R


def exact(v, m, t):
    v = tuple(sorted(v))
    D, e, R = fractions(v)
    R += D * t
    a, b, c = [x + D * m for x in e]
    x, y, z = [1 - u * u for u in v]
    ans, rem = divmod(R * (x * b * c + y * c * a + z * a * b) - a * b * c, D)
    assert rem == 0
    return ans


def transform():
    # Homogenized Lagrange columns for w/(1+w).
    nodes = [25 * j * j for j in GRID]
    den = [prod(a - b for b in nodes if a != b) for a in nodes]
    scale = lcm(*den)
    columns = []
    for j, a in enumerate(nodes):
        p = [scale // den[j]]
        for b in nodes:
            if b == a:
                continue
            p = [(u * (1 - b) - v * b) for u, v in zip([0] + p, p + [0])]
        columns.append(p)
    mat = list(zip(*columns))
    # All univariate monomials, compared to independent binomial coefficients.
    for k in GRID:
        for i in GRID:
            val = sum(a * x**k for a, x in zip(mat[i], nodes))
            assert val == scale * (comb(N - k, i - k) if i >= k else 0)
    return mat, scale


MAT, L = transform()


@lru_cache(None)
def coeffs(m, t):
    vals = {k: exact([5 * j for j in k], m, t) for k in CUBE}
    for _ in range(3):
        vals = {(j, k, i): sum(a * vals[l, j, k] for l, a in enumerate(MAT[i])) for i, j, k in CUBE}
    scale = L**3
    assert all(u % scale == 0 for u in vals.values())
    out = tuple(vals[k] // scale for k in CUBE)
    # Test two points outside the interpolation nodes. Each squared cosine
    # is v^2 so multiply the coefficient by v^(2i) (1-v^2)^(N-i).
    for v in [(1, 0, 2), (2, 7, 12)]:
        rows = [[r ** (2 * i) * (1 - r * r) ** (N - i) for i in GRID] for r in v]
        test = sum(u * rows[0][i] * rows[1][j] * rows[2][k] for u, (i, j, k) in zip(out, CUBE))
        if all((3 - sum(a * b for a, b in zip(v, sg))) not in (1, -3) for sg in SIGNS):
            assert test == exact(v, m, t)
    return out


def certify(start, end):
    # Endpoint parameters are 128*m and 512/t, in the paper notation.
    a, b = start
    c, d = end
    fs = [coeffs(a + i * (c - a), b + i * (d - b)) for i in range(4)]
    # From the four samples P(0),P(1),P(2),P(3) to 18 times cubic
    # Bernstein ordinates b0=p(0), b1=b0+p'(0)/3, b2=b3-p'(1)/3, b3=p(1).
    w = ((18, 0, 0, 0), (7, 18, -9, 2), (2, 21, -6, 1), (0, 18, 0, 0))
    counts = []
    for j, row in enumerate(w):
        for k in range(4):
            assert sum(u * i**k for i, u in enumerate(row)) * comb(3, k) == 18 * comb(j, k)
        vals = [sum(q * u for q, u in zip(row, terms)) for terms in zip(*fs)]
        assert min(vals) >= 0 and max(vals) > 0
        counts.append(
            {"positive": sum(u > 0 for u in vals), "zero": sum(u == 0 for u in vals), "negative": 0}
        )
    return {"start": start, "end": end, "cubic_ordinates": counts}


def main():
    segments = [certify(a, b) for a, b in zip(ENDPOINTS, ENDPOINTS[1:])]
    data = {
        "degree_bounds": [N, N, N, 3],
        "coordinate_units": ["128m", "512/t"],
        "segments": segments,
        "checked": len(segments) * len(CUBE) * 4,
    }
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(data)


if __name__ == "__main__":
    main()
