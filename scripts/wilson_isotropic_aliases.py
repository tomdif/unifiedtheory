"""Exact directed path and alias checks for WILSON_ISOTROPIC_ALIASES."""

from collections import defaultdict
from fractions import Fraction as R
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_isotropic_aliases.json"
A = range(4)


class C:
    __slots__ = ("x", "y")

    def __init__(self, x=0, y=0):
        self.x, self.y = R(x), R(y)

    def __add__(self, b):
        if not isinstance(b, C):
            return C(self.x + b, self.y)
        return C(self.x + b.x, self.y + b.y)

    __radd__ = __add__

    def __neg__(self):
        return C(-self.x, -self.y)

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return (-self) + b

    def __mul__(self, b):
        if not isinstance(b, C):
            return C(self.x * b, self.y * b)
        return C(self.x * b.x - self.y * b.y, self.x * b.y + self.y * b.x)

    __rmul__ = __mul__

    def conj(self):
        return C(self.x, -self.y)

    def norm(self):
        return self.x**2 + self.y**2

    def __eq__(self, b):
        u = self - b
        return u.x == 0 and u.y == 0

    def __repr__(self):
        return str((self.x, self.y))


def paths(i):
    others = [j for j in A if j != i]
    for d in product((-1, 0, 1), repeat=3):
        steps = [(j, v) for j, v in zip(others, d) if v]
        m = len(steps)
        for p in permutations(steps):
            yield R(1, 2 ** (3 + m) * factorial(m)), p + ((i, 1), (i, 1)) + tuple(
                (j, -v) for j, v in reversed(p)
            )


def stencil(i):
    out = defaultdict(R)
    pp = list(paths(i))
    assert len(pp) == 79 and sum(w for w, p in pp) == 1
    for w, p in pp:
        x = [0] * 4
        for j, v in p:
            if v == -1:
                x[j] -= 1
            out[j, tuple(x)] += w * v / 4
            if v == 1:
                x[j] += 1
        assert x == [2 * int(j == i) for j in A]
    return {k: v for k, v in out.items() if v}


ST = [stencil(i) for i in A]


def direct(h):
    phases = [{-1: t.conj(), 0: C(1), 1: t, 2: t * t} for t in h]
    out = []
    for row in ST:
        a = [C() for i in A]
        for (j, x), v in row.items():
            a[j] += v * prod(phases[r][x[r]] for r in A if x[r])
        out.append(a)
    return out


def formula(h):
    x = [(1 - t.x) / 2 for t in h]

    def q(i, j):
        if i == j:
            return (1 + h[i]) * (prod(1 - x[r] for r in A if r != i) / 4)
        a, b = [x[r] for r in A if r != i and r != j]
        return (1 - h[i] * h[i]) * (1 - h[j].conj()) * ((1 - (a + b) / 2 + a * b / 3) / 16)

    return [[q(i, j) for j in A] for i in A]


def gram(i, j, g):
    s = [t.norm() / 4 for t in g]
    if i == j:
        u, v, w = [s[r] for r in A if r != i]
        b = 174 - 10 * (u + v + w) + u * v + u * w + v * w
        return prod(1 - s[r] / 2 for r in A if r != i) / 4 + b * g[i].norm() / 1152
    u, v = [s[r] for r in A if r != i and r != j]
    return g[i] * g[j].conj() * ((178 - 22 * (u + v) + 6 * u * v) / 1152)


def verify(h0):
    g = [t * t - 1 for t in h0]
    assert sum(t.norm() for t in g) > 0
    c = [[C() for j in A] for i in A]
    inv = [[C() for j in A] for i in A]
    for sig in product((1, -1), repeat=4):
        h = [t * e for t, e in zip(h0, sig)]
        q = direct(h)
        assert q == formula(h)
        om = sum((t - 1).norm() for t in h)
        for i in A:
            assert sum(q[i][j] * (h[j] - 1) for j in A) == R(1, 4) * g[i]
            for j in A:
                v = sum(q[i][r] * q[j][r].conj() for r in A)
                c[i][j] += v
                inv[i][j] += v * (1 / om)
    for i, j in product(A, repeat=2):
        assert c[i][j] == gram(i, j, g), (i, j, c[i][j], gram(i, j, g))
        if i == j:
            inv[i][j] += R(1, 12)
    return inv


def main():
    one, im = C(1), C(0, 1)
    psi = [C(R(a, c), R(b, c)) for a, b, c in [(3, 4, 5), (5, 12, 13), (8, -15, 17), (7, 24, 25)]]
    qs = [[im] * n + [one] * (4 - n) for n in range(1, 5)] + [
        psi,
        psi[::-1],
        [psi[2], im, psi[1], one],
    ]
    for t in psi:
        qs.append([t, one, one, one])
    probes = []
    for k, h in enumerate(qs):
        assert all(t.norm() == 1 for t in h)
        inv = verify(h)
        if k == 1:
            v = (inv[0][0] - inv[0][1] - inv[1][0] + inv[1][1]) * R(1, 2)
            assert v == R(319, 3456)
        if h[1:] == [one] * 3:
            s = (h[0] * h[0] - 1).norm() / 4
            assert inv[1][1] == 1 / (4 * s) - R(5, 48)
            probes.append([str(s), str(1 / inv[1][1].x)])
    return {
        "paths_per_direction": 79,
        "stencil_terms": [len(t) for t in ST],
        "momenta": len(qs),
        "exact_4_by_4_alias_matrices": 16 * len(qs),
        "exact_gram_entries": 16 * len(qs),
        "polarization_1100": str(v.x),
        "value_without_connectors": str(R(1, 12) + R(1, 32)),
        "axis_s_and_precision": probes,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    a = p.parse_args()
    data = main()
    text = json.dumps(data, indent=2, sort_keys=True) + "\n"
    if a.write:
        OUT.write_text(text)
    else:
        assert OUT.read_text() == text
    print(text, end="")
