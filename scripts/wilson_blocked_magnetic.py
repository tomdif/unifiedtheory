"""Outward enclosures of the limiting spatially blocked F12 correlator.

Exact rational moments of compactly supported sums of independent uniforms.
The two Arb precisions enter only for factors involving pi and for formatting.
"""

from flint import fmpq as Q, fmpq_poly as Poly, arb as A, ctx
from math import comb, factorial
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_blocked_magnetic.json"
DEG = 640


def take(p, k):
    return Poly(p.coeffs()[: k + 1])


def signed_mgf(r, k):
    # sum E[Z_r^(2j)] (-s)^j/j! where Z_r sums r uniform [-1/2,1/2].
    assert r % 2 == 0
    data = []
    for j in range(k + 1):
        s = sum((-1) ** i * comb(r, i) * (r // 2 - i) ** (2 * j + r) for i in range(r + 1))
        data.append(Q((-1) ** j * factorial(2 * j) * s, factorial(j) * factorial(2 * j + r)))
    assert data[0] == 1 and data[1] == -Q(r, 12)
    return Poly(data)


def moments(k):
    a = signed_mgf(6, k + 1)
    z = signed_mgf(4, k + 1)
    a2 = take(a * a, k)
    c = Poly([Q(11**j, factorial(j)) for j in range(k + 1)])
    t = take(take(a2 * z, k) * c, k)
    d = take(take(2 * take(a.derivative() * a, k) * z - a2 * z.derivative(), k) * c, k)
    # R is squared radius, d carries the signed z^2 - x^2 - y^2 insertion.
    assert t[0] == 1 and t[1] == 11 - Q(4, 3) and d[0] == -Q(2, 3)
    return [(factorial(j) * t[j], factorial(j) * d[j]) for j in range(k + 1)]


def enclose(m, d, k):
    h = d * d + 11
    q = Q(11, h)
    s = sum(Q(comb(j + 2, 2), h**j) * (d * d * m[j][0] + m[j][1]) for j in range(k + 1))
    err = (d * d + 22) * comb(k + 3, 2) * q ** (k + 1) / (1 - q) ** 3
    lo, hi = (s - err) / h**3, (s + err) / h**3
    assert 0 < lo < hi < Q(1, d**4)
    return lo, hi


def floorq(x):
    return int(x.numer() // x.denom())


def table(inputs, bits):
    ctx.prec = bits
    rows = []
    for d, (lo, hi) in inputs.items():
        p = (4 / A.pi() ** 2) * A(lo).union(A(hi))
        wick = A(3) / 32 * p**2

        def bracket(x, n):
            y = x * 10**n
            i = int(y.lower().floor().unique_fmpz())
            assert i <= y and y < i + 1
            return [i, i + 1]

        rows.append(
            dict(
                delay=d,
                ratio_e12=[floorq(lo * d**4 * 10**12), 1 + floorq(hi * d**4 * 10**12)],
                G_e15=bracket(p, 15),
                wick_e18=bracket(wick, 18),
            )
        )
    return rows


def pin():
    a = [22, 43, 34, 17, 4]
    assert sum(a) == 120
    # Check spatial integrals of the fourth and sixth powers of the window.
    for n in [1, 2, 4, 8, 16, 32, 64]:
        r = Q(1, n**2)
        assert (1 + r) * (11 + 5 * r + 4 * r**2) * (2 + r) == sum(v * r**k for k, v in enumerate(a))
        for p, target in [(2, (2 + r) / 3), (3, (11 + 5 * r + 4 * r**2) / 20)]:
            hist = [1]
            for _ in range(p):
                hist = [sum(hist[max(0, j + 1 - n) : j + 1]) for j in range(len(hist) + n - 1)]
            assert Q(sum(t * t for t in hist), n ** (2 * p - 1)) == target
            if p == 2:
                assert (
                    Q(
                        2 * sum(t * t for t in hist) - 2 * sum(t * v for t, v in zip(hist, hist[n:])),
                        n ** (2 * p - 1),
                    )
                    == 1 + r
                )
    v = sum(Q(u, 90) / (1 - Q(1, 2 ** (1 + 2 * j))) for j, u in enumerate(a))
    return str(v)


def main():
    par = argparse.ArgumentParser()
    par.add_argument("--write", action="store_true")
    opt = par.parse_args()
    m = moments(DEG)
    dct = {}
    for d in [1, 2, 3, 4, 6, 8, 12, 16]:
        k = DEG if d == 1 else 200
        l, h = enclose(m, d, k)
        l2, h2 = enclose(m, d, k - 16)
        assert l2 <= l and h <= h2
        dct[d] = (l, h)
    r = table(dct, 160)
    assert r == table(dct, 256)
    record = dict(degree_d1=DEG, degree_other=200, magnetic=r, contact_pin_infinite=pin())
    text = json.dumps(record, indent=2) + "\n"
    if opt.write:
        OUT.write_text(text)
    assert OUT.read_text() == text
    print(json.dumps(record), flush=True)


if __name__ == "__main__":
    main()
