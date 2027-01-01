"""Rational tests of the recorded exit actions and the S^3 tilt bound."""

from pathlib import Path
import json
from flint import fmpq as Q

root = Path(__file__).resolve().parents[1]
rf = root / "mass_gap_swarm_20261221" / "route_f_formal_comp"


def dbl(x):
    return int(x.p) / int(x.q)


def variance():
    # Z(r)=sum z_n * r^(2n). Compute coefficients at degree 2n.
    nmax = 18
    z = [Q(1)]
    for n in range(1, nmax + 2):
        z.append(z[-1] / (4 * n * (n + 1)))
    num = []
    tr = []
    for n in range(nmax + 1):
        c = sum(z[i + 1] * (2 * i + 2) * (2 * i + 1) * z[n - i] for i in range(n + 1))
        sub = sum(z[i] * 2 * i * z[n + 1 - i] * 2 * (n + 1 - i) for i in range(1, n + 1))
        num.append(c - sub)
        tr.append(sum(z[i + 1] * (2 * i + 2) * z[n - i] for i in range(n + 1)))
    assert min(num) > 0 and min(tr) > 0

    def ev(a, x):
        s = Q(0)
        for c in reversed(a):
            s = x * s + c
        return s

    best = Q(1)
    for j in range(520):
        L = Q(j, 128) ** 2
        R = Q(j + 1, 128) ** 2
        tail_ratio = R / (4 * (nmax + 2) * (nmax + 3))
        assert tail_ratio < 1
        upper = ev(z[:-1], R) + z[-1] * R ** (nmax + 1) / (1 - tail_ratio)
        best = min(best, min(ev(num, L), ev(tr, L)) / upper**2)
    # e^(-x)>=1-x
    floor = best * (1 - Q(12, 100))
    print("tilt eigenvalue floors before and after adjoint comparison", dbl(best), dbl(floor))
    assert floor > Q(6, 100)


def actions():
    def load(p):
        return json.loads(p.read_text(), parse_float=qfloat)

    a = load(rf / "wave62_mechanism_discovery_results.json")["exp2_iterated_markovian_rg"]
    b = load(root / "data" / "wilson_fit_extension.json")
    for i in (3, 4):
        r = a[f"SU2_b{i}.00"]["steps"][-1]
        yield str(i), r["out_beta8_mean"]
    for r in b["runs"]:
        yield str(r["offset"]), r["steps"][-1]["beta8"]


def qfloat(s):
    from fractions import Fraction

    a = Fraction(s)
    return Q(a.numerator, a.denominator)


def check():
    variance()
    v = Q(6, 100)
    for label, x in actions():
        s, t, a, b, u, h, l, d = map(abs, x)
        H = 4 * s + 2 * t + 12 * u + 5 * h + 72 * l + 48 * d
        osc = Q(4, 3) * (4 * a + 2 * b)
        assert H <= Q(65, 16) and osc <= Q(12, 100)
        assert x[5] < 0 and Q(3, 10**4) < h < Q(1, 100)
        # Scalar version for gauge-invariant tests
        tv = Q(89, 100) * v**2 * h / 8
        kl = Q(36, 100) * v**2 * h**2
        print(label, *[dbl(z) for z in (H, osc, h, tv, kl)])
    assert Q(99, 100) * (1 - Q(1, 100) * Q(102, 100) / (2 * v)) > Q(89, 100)
    assert Q(4, 5) * Q(89, 100) - Q(8, 25) * Q(106, 100) > Q(36, 100)
    print("All signed-exit inequalities passed.")


if __name__ == "__main__":
    check()
