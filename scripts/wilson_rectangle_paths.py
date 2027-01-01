"""Reproduce WILSON_RECTANGLE_PATHS.md with integers and Arb."""

import argparse
import json
from pathlib import Path
from itertools import combinations
from math import factorial
import wilson_two_slice_square as z
from wilson_winding_moments import Traces, arb, ctx, Poly

DATA = Path(__file__).resolve().parents[1] / "data/wilson_rectangle_paths.json"


class Sixth(Traces):
    def __init__(self, j, k):
        z.Fields.__init__(self, 3, 6, 17, 2)
        self.j = j
        self.k = k
        self.P = 6
        self.W = 6 * self.N + 3
        self.H = 6 * self.L + 1

    def trace(self):
        j, k = self.j, self.k
        ans = Poly([])
        for r in range(j + k + 1):
            rows = list(range(max(0, r - k), min(r, j) + 1))
            block = {(i, a): self.mat(j, k, i, r - i, a, r - a) for i in rows for a in rows}
            Q = {
                (i, a): sum((block[u, i][1] * block[u, a][0] for u in rows), Poly([]))
                for i in rows
                for a in rows
            }
            ans += sum(Q[i, i] ** 3 for i in rows)
            for u, v in combinations(rows, 2):
                ans += 3 * (Q[u, u] + Q[v, v]) * Q[u, v] * Q[v, u]
            if len(rows) == 3:
                ans += 3 * (Q[0, 1] * Q[1, 2] * Q[2, 0] + Q[0, 2] * Q[2, 1] * Q[1, 0])
        return ans


ROWS = {
    (1, 1): (300000, 8000, 231000, 410000),
    (1, 2): (8000, 1350, 6900, 14700),
    (2, 2): (250, 5, 435, 490),
}


def sixth():
    out = {}
    for key, p in ROWS.items():
        s = Sixth(*key)
        s.polynomial()
        out[str(key)] = s.test(*p, decimal=10**9)
        del s
    return out


def test_cg():
    """Independent trace/projection check at the identity and sigma_3."""
    for j in range(1, 15):
        for l, s in [(j - 1, 1), (j + 1, -1)]:
            # In V1 tensor Vl the unique highest/lowest spin projector
            # traces to (j+1) I/2 on V1.
            P, d = z.projections(1, l)[j]
            n = l + 1
            for a in range(2):
                for c in range(2):
                    u = sum(P[a * n + i, c * n + i] for i in range(n))
                    assert 2 * u == d * (j + 1) * int(a == c)
            # P (sigma_3 tensor I) P agrees with the multiple of total J3.
            # All matrices use the same monomial basis as the square check.
            from flint import fmpz_mat

            sigma = fmpz_mat(2 * n, 2 * n)
            total = fmpz_mat(2 * n, 2 * n)
            for i in range(2 * n):
                sigma[i, i] = 1 - 2 * (i // n)
                total[i, i] = sigma[i, i] + l - 2 * (i % n)
            assert (P * sigma * P) * (l + 1) == s * d * (total * P)


def amp(j):
    x = arb(j + 1) / 2
    L = x.sqrt() * z.alpha(j)
    J = (arb(j * (j + 1) * (j + 2)) / 6).sqrt() * (z.char(j - 1) - z.char(j + 1))
    return max(L, J)


def estimate():
    s = arb(40142) / 10000
    t = arb(16815) / 1000
    v = arb(1369) / 1000
    low = arb(0)
    for (j, k), (a, b, c, h) in ROWS.items():
        value = (a + b * 2 * s + c * t + h * v) / 10**9
        root = (value ** (arb(1) / 6) + arb((j + 1) * (k + 1)) ** (arb(1) / 6) * 4 / 10**6) ** 3
        low += (2 if j != k else 1) * amp(j) * amp(k) * root
    partial = arb(0)
    high = arb(0)
    for j in range(1, 13):
        y = amp(j) * arb(j + 1).sqrt()
        if j >= 3:
            high += y * (2 * partial + y) * z.char(j, 4 * z.B) ** 3
        partial += y
    # amp(j) * sqrt(j+1) <= 4*(j+1)^2 * (b/2)^(j-1)/j!
    j = 13
    more = 8 * (j + 1) ** 2 * (z.B / 2) ** (j - 1) / factorial(j)
    assert (arb(j + 2) / (j + 1)) ** 2 * z.B / 2 / (j + 1) < arb(1) / 2
    high += more * (2 * partial + more)
    C = low + high
    u = z.char(1)
    centered = (C + 2 * u * (arb(24481) / 10**6).sqrt()) ** 2
    assert C < arb(834) / 10000 and centered < arb(256) / 10000
    return C, dict(
        low=z.up(low), high=z.up(high), norm=z.up(C), squared=z.up(C**2), centered=z.up(centered)
    )


def combine(C):
    record = json.loads((DATA.parent / "wilson_square_products.json").read_text())["boxes"]["6"]
    delta = arb(record["excess"]) / 10**10
    D = arb(record["vacuum_low"]) / 10**10
    g = arb(record["denom_low"]) / 10**10
    wind = arb(record["wind_upper"]) / 10**10
    u = z.char(1)
    m = 648
    # Mean square of the linear remainder projected perpendicular to the vacuum.
    lin = delta * (4 / (m * u * u) + 4 * u**4)
    rect = 2 * m * u**6 * (lin.sqrt() + C / D.sqrt()) ** 2 / g
    total = rect + (delta + wind / D) / g
    avail = (arb(1014889) / 10**7 - total) * g * D
    assert rect < arb(743) / 10**5
    return dict(
        rectangles=z.up(rect),
        total=z.up(total),
        available_low=int((avail * 10**10).lower().floor().unique_fmpz()),
    )


def run(bits):
    ctx.prec = bits
    z.B = arb(102) / 100
    z.Fields.coeffs.cache_clear()
    inputs = sixth()
    C, stats = estimate()
    return dict(tests=inputs, path_e10=stats, combined_e10=combine(C))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    test_cg()
    out = run(160)
    assert out == run(256)
    data = json.dumps(out, indent=2, sort_keys=True) + "\n"
    if args.write:
        DATA.write_text(data)
    assert DATA.read_text() == data
    print(data, end="")


if __name__ == "__main__":
    main()
