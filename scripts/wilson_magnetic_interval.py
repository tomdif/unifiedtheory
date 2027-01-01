"""Interval and rational comparison in WILSON_MAGNETIC_INTERVAL.md."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path
import wilson_marked_faces as marked
import wilson_magnetic_degrees as degrees
from math import comb, factorial
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Use python without -O")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_magnetic_interval.json"


class Jet:
    def __init__(self, v, d=0):
        self.v = A(v)
        self.d = A(d)

    def __add__(self, o):
        if not isinstance(o, Jet):
            o = Jet(o)
        return Jet(self.v + o.v, self.d + o.d)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.d)

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return o + (-self)

    def __mul__(self, o):
        if not isinstance(o, Jet):
            o = Jet(o)
        return Jet(self.v * o.v, self.v * o.d + self.d * o.v)

    __rmul__ = __mul__

    def __pow__(self, k):
        if k == 0:
            return Jet(1)
        return Jet(self.v**k, k * self.v ** (k - 1) * self.d)

    def __truediv__(self, k):
        return Jet(self.v / k, self.d / k)


def coef(j):
    return comb(j, j // 2) // (j // 2 + 1) if j % 2 == 0 else 0


def box(b):
    # M[k] = E_0 t^k exp(y t) on the whole interval.
    def moments(p, r):
        y = p * b
        res = []
        for k in range(r + 2):
            s = A(0)
            for j in range(31, -1, -1):
                s = s * y + A(coef(k + j)) / (2 ** (k + j) * factorial(j))
            res.append(s + A(0, "1e-23"))
        return res

    m = moments(1, 3)
    assert m[0] > 0
    mean = m[1] / m[0]

    def ev(p, w, k):
        return Jet(w[k] / m[0] ** p, p * (w[k + 1] - mean * w[k]) / m[0] ** p)

    a0 = Jet(1)
    u, a2, a3 = [ev(1, m, k) for k in (1, 2, 3)]
    a = 2 * (a2 - u * u)
    c = 2 * (a0 - a2) / 3
    I = a**2 + 3 * c**2
    p = 2 * (a3 - 2 * u * a2 + u**3)
    q = 2 * (u - a3) / 3
    J = 4 * (p * p + 3 * q * q + 6 * (q - u * c) ** 2)
    m2 = moments(2, 4)
    d = [ev(2, m2, k) for k in range(5)]
    K = 4 * ((1 + u * u) ** 2 * d[0] - 4 * u * (1 + u * u) * d[1] + 4 * u * u * d[2]) - I - J
    poly = [2 * (u * u * a + c), -4 * u * a, 2 * (a - c)]
    V = sum(x * y * d[i + j] for i, x in enumerate(poly) for j, y in enumerate(poly)) - I**2
    return [I, J, K, V]


def proof(bits):
    ctx.prec = bits
    B = A(51) / 50
    cuts = 0
    calls = 0
    maxd = 0
    mins = [A(100)] * 4

    def bis(l, h, depth):
        nonlocal cuts, calls, maxd
        t = l.union(h)
        vals = box(t)
        calls += 1
        residuals = [k * j.v + t * j.d for k, j in zip([1, 1, 1, 2], vals)]
        if all(r > 0 for r in residuals):
            cuts += 1
            maxd = max(maxd, depth)
            for i, r in enumerate(residuals):
                mins[i] = min(mins[i], r.lower())
            return
        if depth > 18:
            raise ValueError(l, h, residuals)
        m = (l + h) / 2
        bis(l, m, depth + 1)
        bis(m, h, depth + 1)

    bis(B / 5, B, 0)
    return dict(
        leaves=cuts,
        depth=maxd,
        calls=calls,
        floors=[int((x * 10**8).floor().unique_fmpz()) for x in mins],
    )


def scalar():
    b = Q("1.02")
    assert 2 * (2 * b) ** 32 / factorial(32) < Q("1e-23") and 2 * b / 33 < Q(".5")
    assert Q(".239") - Q(1, 6) + Q(1, 6) * (2 * Q(".123") - Q(1, 2)) >= Q(".03")
    assert Q(".1") * (Q(1, 4) + Q(1, 3) * Q(1, 8)) < Q(".03")
    assert (3 - 2 * Q(".1")) * Q(".03") > Q(".03")
    assert Q(".239") * Q(".9") > Q(1, 6)
    assert b * b / Q("3.6") == Q(".289")
    assert (2 + Q("1.5")) * Q(".289") < Q("1.5") - Q(".28")
    assert (1 - b / 4) ** 2 > Q(1, 4)
    assert 4 * (1 + b / 20) ** 4 < 5
    # Magnetic unit: each power of w can carry one repeated or two single insertions.
    assert Q(".9") * 4 - Q("1.5") - 2 * Q(".011") > Q("1.5")
    assert 2 * Q(".28") < Q("1.5")
    assert Q(".011") + 10 * 5 * Q(".003581") < Q(".2")
    assert Q(".9") * 4 - 2 * Q("1.5") - Q(".2") > 0
    assert 6 * Q(".9") - 4 * Q(".28") > Q("1.5")
    # Every normalized trace charge must pay x^3 or better.
    assert Q(".9") * 4 - Q(".56") - Q(".0106") > 3
    assert 6 * Q(".84") > 3 and 6 * Q(".70") > 3
    assert 8 * Q(".9") - Q("1.12") - Q(".0106") > 3
    assert Q(".9") * 8 - Q(".0053") > 3
    assert 4 * Q(".90") - Q(".0053") > 3
    assert 2 * Q(".90") > Q("1.5")


def endpoint(bits):
    marked.setup(bits)
    B = marked.b
    diag = marked.diagonal()
    old = json.loads(marked.OUT.read_text())["diagonal"]
    assert all(diag[k] == old[k] for k in diag)
    assert max(diag["diag_e9"]) > 10**9
    tests = box(B)
    assert all(x.v < A(y) / 10**9 and x.v > A(y - 1) / 10**9 for x, y in zip(tests, diag["terms_e9"]))
    z, max_s, M = degrees.exp_bound(A(9), 512)
    assert M < A("22.491422") and max_s < 10
    assert marked.w < A(".003581")
    return dict(
        terms_e9=diag["terms_e9"][:4],
        diagonal_e9=diag["diag_e9"],
        zeta_e12=int((10**12 * z).ceil().unique_fmpz()),
        upper_s_e12=int((10**12 * max_s).ceil().unique_fmpz()),
        log_moment_e12=int((10**12 * M).ceil().unique_fmpz()),
    )


def compare():
    # The rounded comparison of the nine families, applied after scaling.
    m = Q(".131970")
    q = 10**6
    costs = [
        (34859, 7890, 6782),
        (46670, 5960, 1790),
        (12044, 2065, 13122),
        (5127, 710, 10640),
        (1813, 266, 15687),
        (5030, 599, 3737),
        (727, 91, 4093),
        (208, 39, 17046),
        (1331, 142, 2969),
    ]
    a = Q(".001015")
    y = sum(map(Q, [".00231", ".000959", ".001384", ".000912"]))
    assert y == Q(".005565")
    D = sum(map(Q, [".00146", ".003352", ".002112", ".011163", ".007968", ".010765"]))
    assert D == Q(".036820")
    P = Q(".000674") * Q(".191773") + m * D + 3 * a * a + 2 * a * y + y * y
    for t, v, s in costs:
        assert v <= t and Q(s, q) <= m
        P += Q(s * (t - v), q * q) + m * Q(v, q)
    assert P == Q(".007861354867")
    b, c, d, e = map(Q, [".01663", ".00435", ".00136", ".00056"])
    assert 2 * (a + y + c) + Q(".000454") < m
    Y = P + m * b + 6 * a * c + 2 * y * c + 3 * c * c + 3 * d * d + e * e
    assert Y == Q(".010193552867") < Q(".01020") < Q(".31858") ** 4
    return str(Y)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    scalar()
    a = proof(160)
    b = proof(256)
    print("Derivative enclosures:", a, b, flush=True)
    assert a == b
    r = endpoint(160)
    assert r == endpoint(256)
    blob = json.dumps(dict(differentiation=a, endpoint=r, comparison=compare()), indent=2) + "\n"
    if args.write:
        OUT.write_text(blob)
    assert OUT.read_text() == blob
    print(blob, end="")


if __name__ == "__main__":
    main()
