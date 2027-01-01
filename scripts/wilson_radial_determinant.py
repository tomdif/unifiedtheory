"""Outward integer bounds for WILSON_RADIAL_DETERMINANT. No float arithmetic.

Angles at a grid vertex are i*pi/n.  The coarse side of a cell is pi/16.
All values other than the exact angle indices are kept as integers in
units 1/Q. Products are divided only with explicit downward/upward rounding.
"""

from itertools import combinations_with_replacement, product
from math import isqrt
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError("Run with assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_radial_determinant.json"
N = 16


def ceildiv(n, d):
    return -((-n) // d)


def trig(n, Q):
    """Enclose sin^2(i*pi/(2*n)), for a power of two n."""
    s0 = [0] * (n + 1)
    s1 = [0] * (n + 1)
    s0[n] = s1[n] = Q
    t = n // 2
    while t:
        for i in range(t, n // 2 + 1, 2 * t):
            # cos(i*pi/n) = sqrt(1-sin^2(2*i*pi/(2*n))).
            a = isqrt(Q * (Q - s1[2 * i]))
            b = isqrt(Q * (Q - s0[2 * i]))
            if b * b < Q * (Q - s0[2 * i]):
                b += 1
            l = (Q - b) // 2
            u = ceildiv(Q - a, 2)
            assert 0 <= l <= u <= Q // 2
            s0[i] = l
            s1[i] = u
            s0[n - i] = Q - u
            s1[n - i] = Q - l
        t //= 2
    assert all(s1[i] < s0[i + 1] for i in range(n))
    return s0, s1


def verify(bits):
    Q = 3 << bits
    axes = range(4)
    # 1/stiffness in directions 0,1,2,3 and lower residual allowances
    d = (3 * Q // 16,) + (Q // 12,) * 3
    a = (Q // 12,) + (Q // 3,) * 3
    b = 5 * Q // 12
    tables = {n: trig(n, Q) for n in (N, 2 * N, 4 * N)}

    def vect(n, q, upper):
        return tuple(tables[n][int(upper)][x] for x in q)

    def alias(q, n, upper):
        # p_l = k/2 + pi*l reduced by independent reflection.
        # sum over both aliases even where the reduced values coincide.
        s = tables[2 * n][int(not upper)]
        for child in product(*[(x, 2 * n - x) for x in q]):
            r0, r1, r2, r3 = (s[i] for i in child)
            c0, c1, c2, c3 = Q - r0, Q - r1, Q - r2, Q - r3
            g = (c1 * c2 * c3) ** 2
            yield (child, 4 * (r0 + r1 + r2 + r3), (g * c0, g * c1, g * c2, g * c3))

    # Upper bound for L_mu(1) in units of 1/Q.
    def rows(n, q):
        s = vect(n, q, False)
        y = [2 * Q - i for i in s]
        r = [ceildiv(y[1] * y[2] * y[3], 32 * Q**2)]
        for i, j, k in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
            r.append(ceildiv((4 * Q - 3 * s[i]) * y[j] * y[k], 32 * Q**2))
        assert r[0] <= Q // 4 and max(r) <= Q // 2
        return r

    den = 4 * Q**7

    def two(q, upper):
        rnd = ceildiv if upper else int.__floordiv__
        outer1 = [0] * 4
        outer2 = [0] * 4
        for p, omega, w in alias(q, N, upper):
            assert omega > 0
            f0 = rnd(Q**2, omega)
            z0 = z1 = z2 = z3 = 0
            for _, om, c in alias(p, 2 * N, upper):
                val = rnd(Q**2, om)
                z0 += val * c[0]
                z1 += val * c[1]
                z2 += val * c[2]
                z3 += val * c[3]
            r = rows(2 * N, p)
            for i, z in enumerate((z0, z1, z2, z3)):
                val = d[i] + rnd(z, den)
                if upper:
                    val += ceildiv(b * r[i], Q)
                else:
                    val = max(d[i], val - ceildiv(a[i] * r[i], Q))
                outer1[i] += w[i] * f0
                outer2[i] += w[i] * val
        return [[d[i] + rnd(f[i], den) for i in axes] for f in (outer1, outer2)]

    def bounds(lo, hi, upper):
        # The upper K uses lower f at the high corner.
        if not upper and not any(lo):
            return [(0, 0), (0, 0)]
        q = hi if upper else lo
        low, high = vect(N, lo, False), vect(N, hi, True)
        extrema = [(0, 0), (0, 0)]
        rnd = ceildiv if upper else int.__floordiv__
        for j, f in enumerate(two(q, not upper)):
            y = [rnd(Q**2, u) for u in f]
            # compressed inverse = diag(y) - (y*r)(y*r)^*/sum(y*s)
            # time entry increases with other s, decreases with its own s
            s = high if upper else low
            t = low if upper else high
            other = sum(y[i] * s[i] for i in (1, 2, 3))
            tm = rnd(y[0] * other, other + y[0] * t[0])
            # Spatial trace has linear-fractional dependence on the s-vector.
            tr = []
            for z in product(*zip(low[1:], high[1:])):
                sy = [z[i - 1] * y[i] for i in (1, 2, 3)]
                denom = s[0] * y[0] + sum(sy)
                assert denom > 0
                numer = sum(sy[i - 1] * y[i] for i in (1, 2, 3))
                tr.append(rnd(sum(y[1:]) * denom - numer, denom))
            sp = max(tr) if upper else min(tr)
            # Spatial orientations are averaged after the integral.
            tm = rnd(d[0] * tm, Q)
            sp = rnd(d[1] * sp * 2, 3 * Q)
            if upper and j == 1:
                r = rows(N, lo)
                tm += ceildiv(tm * r[0], 16 * Q - Q // 4)
                sp += ceildiv(sp, 31)
            extrema[j] = tm, sp
        return extrema

    totals = [[[0, 0], [0, 0]] for _ in range(2)]
    count = 0
    for x in range(N):
        for z in combinations_with_replacement(range(N), 3):
            mult = 1 if z[0] == z[2] else 3 if z[0] == z[1] or z[1] == z[2] else 6
            count += mult
            lo = (x,) + z
            hi = tuple(i + 1 for i in lo)
            for upper in (False, True):
                for j, row in enumerate(bounds(lo, hi, upper)):
                    for k, t in enumerate(row):
                        totals[j][k][int(upper)] += mult * t
    assert count == N**4
    result = []
    for row in totals:
        enclosures = []
        for lower, upper in row:
            assert 0 < lower < upper
            enclosures.append(
                [lower * 3 * 10**7 // (32 * count * Q), ceildiv(upper * 3 * 10**7, 32 * count * Q)]
            )
        t, s = enclosures
        assert s[0] > t[1]
        result.append(dict(temporal_e7=t, spatial_e7=s, separation_e7=s[0] - t[1]))
    print("Checked fixed-point bits", bits, result, flush=True)
    return dict(cells=count, one_step=result[0], later_steps=result[1])


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    opt = p.parse_args()
    a = verify(38)
    assert a == verify(54)
    doc = json.dumps(a, indent=2) + "\n"
    if opt.write:
        OUT.write_text(doc)
    assert OUT.read_text() == doc
    print(doc, end="")


if __name__ == "__main__":
    main()
