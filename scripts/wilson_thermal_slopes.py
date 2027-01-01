"""Finite bounds for WILSON_THERMAL_SLOPES.md. Run without optimization."""

from pathlib import Path
from itertools import product
from collections import Counter
from flint import arb as A, ctx
import argparse
import json

if not __debug__:
    raise RuntimeError("Run without -O")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_thermal_slopes.json"


def r(j, x):
    return x.bessel_i(j + 1) / x.bessel_i(j)


def Z(x):
    return 2 * x.bessel_i(1) / x


def face(a, H):
    """Upper conditional mean for one face at coefficients <= a, fields <= H."""
    assert a >= 1 and a < A("2.043")
    n = 48
    d, v = A(0), A(0)
    ia = a.bessel_i(1)
    ih = H.bessel_i(1)
    for j in range(n):
        c, u = a.bessel_i(j + 1) / ia, H.bessel_i(j + 1) / ih
        w = (j + 1) ** 2 * c * u**4
        d += w
        v += w * (j / a + r(j + 1, a))
    # c_j(H) <= 1, c_j(a) <= (a/4)^j, raw slope <= j+1.
    assert ((A(n + 2) / (n + 1)) ** 3) * a / 4 < A(2) / 3
    u = (v + 3 * (n + 1) ** 3 * (a / 4) ** n) / d
    assert u < 1 / a + r(2, a) and u < 2 / a
    return u


def mag(b, h, n=32):
    # Raise only spatial plaquettes. Of the five other staples on a face
    # link at most three have the increased coupling.
    return sum(face(b + h * j / n, 5 * b + 3 * h * j / n) for j in range(1, n + 1)) / n


def spin(b, lo):
    # w^2/24 dominates w^k/(4*6*...*(2k+2)) for 6 <= w <= 8.
    w = A(6166) / 1000
    assert 6 * b < w and w < 8
    adj = Counter(sum(h) for h in product((2, 1, -1, -2, -1, 1), repeat=3))
    assert sum(adj.values()) == 216 and all(adj[-k] == v for k, v in adj.items())
    lg = sum(v * (1 - b * k / w).log() for k, v in adj.items())
    return ((w**2 / 24).log() - 2 * lg / 216) / 3 - Z(lo).log()


def upper(x):
    return int((x * 10**9).upper().ceil().unique_fmpz())


def verify(bits):
    ctx.prec = bits
    hi, lo, h = A(1021) / 1000, A(1019) / 1000, A(3) / 5
    # Logarithmic electric score versus -log c_j.
    alpha1 = (1 / lo + r(2, hi) - r(1, lo)) / (-r(1, hi).log())
    alpha2 = 1 / lo / ((4 / hi).log() + (A(3) / 2).log() / 2)
    assert alpha1 < A(".643") and alpha2 < A(".643")
    chi = spin(hi, lo)
    assert chi < A(".108")
    L = 648
    assert (A(1000) / 9).log() < 5
    E = (A(".108") + A(5) / L) / 3
    assert E < A(".039")
    v0 = face(hi, 5 * hi)
    mh = mag(hi, h)
    mb = mag(hi, hi)
    assert r(1, lo) > A(".244") and Z(lo).log() > A(".127")
    assert v0 < A(".454") and mh < A(".534") and mb < A(".576")
    e = A(".039")
    up = A(".534") + e / h + A(".643") * (hi * A(".576") - A(".127") + 2 * e) - A(".244")
    dn = 2 * A(".454") - A(".244") - (A(".127") - e) / hi
    assert up < A(".71") and dn < A(".58")
    rows = []
    for u, left, right in (
        (10200, 64, 52),
        (10161, 89, 72),
        (9492, 540, 440),
        (9366, 620, 510),
        (9235, 720, 590),
    ):
        assert 9000 <= u < 10300
        budget = (A(10300) / u).log()
        assert 4 * L * A(".71") * right / 10**7 < budget
        assert 4 * L * A(".58") * left / 10**7 < budget
        rows.append([u, left, right])
    return dict(
        upper_e9=dict(
            face=upper(v0),
            half=upper(mh),
            full=upper(mb),
            electric1=upper(alpha1),
            electric2=upper(alpha2),
            spin=upper(chi),
            slope_plus=upper(up),
            slope_minus=upper(dn),
        ),
        input_e6_radii_e7=rows,
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    report = verify(160)
    assert report == verify(256)
    body = json.dumps(report, indent=2) + "\n"
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text() == body
    print(body, end="")


if __name__ == "__main__":
    main()
