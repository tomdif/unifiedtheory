"""Finite rational checks for WILSON_SPIN_GRADIENT.md."""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from hashlib import sha256
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_spin_gradient.json"


def energy(n):
    return n * (n + 2)


def charge(n):
    return F(2 * energy(n), n + 1)


def edge(n, m):
    weights = {}
    for k in range(abs(n - m), n + m + 1, 2):
        p = F(k + 1, (n + 1) * (m + 1))
        h = F(energy(n) + energy(m) - energy(k), 2)
        weights[k] = (p, h)
    assert sum(p for p, h in weights.values()) == 1
    assert sum(p * h for p, h in weights.values()) == 0
    assert sum(p * h * h for p, h in weights.values()) == F(energy(n) * energy(m), 3)
    avg = sum(p * abs(h) for p, h in weights.values())
    assert 6 * avg <= charge(n) * charge(m)
    if min(n, m) == 1:
        assert 6 * avg == charge(n) * charge(m)
        assert sum(p * p * abs(h) for p, h in weights.values()) == avg / 2
    return weights


def geometry():
    # Exact fourth moments of a sphere, using the 24-cell in quaternion coordinates.
    axes = [tuple(F(s * int(j == i)) for j in range(4)) for i in range(4) for s in [-1, 1]]
    nodes = axes + [tuple(F(j, 2) for j in v) for v in product([-1, 1], repeat=4)]
    for i, j, k, l in product(range(4), repeat=4):
        x = sum(v[i] * v[j] * v[k] * v[l] for v in nodes)
        assert x == int(i == j and k == l) + int(i == k and j == l) + int(i == l and j == k)
    # Two loops with a common edge. Let u be the common edge and a,b the two
    # independent complementary three-edge products (absorbing inverses).
    # X = a.u, Y = b.u, marked derivative = a.b - X Y.
    dot = lambda x, y: sum(i * j for i, j in zip(x, y))
    prod = {}

    def D(x, y):
        if (x, y) not in prod:
            prod[x, y] = dot(x, y)
        return prod[x, y]

    # Three left-invariant orthonormal fields on S^3 from quaternion multiplication.
    def gradient(a, u):
        x, y, z, w = u
        return (D(a, (-y, x, -w, z)), D(a, (-z, w, x, -y)), D(a, (-w, -z, y, x)))

    grad = {(a, u): gradient(a, u) for a, u in product(nodes, repeat=2)}
    ss = [F(0)] * 6
    for a, b in product(nodes, repeat=2):
        ab = D(a, b)
        taps = [(dot(grad[a, u], grad[b, u]), 4 * dot(grad[a, u], grad[a, u]), u) for u in nodes]
        assert sum(v for v, _, _ in taps) == 18 * ab
        for v, single, u in taps:
            assert v == ab - D(a, u) * D(b, u)
            assert single == 4 * (1 - D(a, u) ** 2)
            low = 3 * ab / 4
            corr = v - low
            ss[0] += low * low
            ss[1] += corr * corr
            ss[2] += low * corr
            ss[3] += v * v
            ss[4] += (single - 3) ** 2
            ss[5] += single
    ss = [x / len(nodes) ** 3 for x in ss]
    assert ss == [F(9, 64), F(3, 64), 0, F(3, 16), 1, 3]
    # Multiplying the L2 norm by sqrt(product dimensions) gives the
    # projective coefficient since each vertex intertwiner is unique here.
    assert ss[0] * 2**6 == ss[1] * 2**6 * 3 == 9
    assert ss[4] * 3**4 == 81
    return [str(x) for x in ss]


def profile():
    # Expanded quadratic charge for the two adjacent channels and same square.
    def retained(n1, n2):
        return (n1 * charge(1) + n2 * charge(2)) / (n1 * energy(1) + n2 * energy(2))

    a = F(3, 8) * retained(6, 0)
    b = F(3, 8) * retained(6, 1)
    c = F(1, 4) * F(9, 4 * 6) * retained(0, 4)
    assert c == F(1, 16)
    ratio = a + b + c
    fund = a + b * 18 / (18 + charge(2))
    third = (fund + c) / 8
    assert ratio == F(161, 208) and third == F(145, 1664)
    delta = 1 - ratio

    def discr(f):
        return 9 - 6 * f + delta * f * f + third * f**3 / 3

    rows = []
    for d, a0 in [
        (F(1, 10), F(5333, 1000)),
        (F(3, 10), F(3492, 1000)),
        (F(3, 8), F(2235, 1000)),
        (F(2, 5), F(936, 1000)),
        (F(101, 250), F(387, 1000)),
    ]:
        f = 4 * d
        D = discr(f)
        assert D > 0 and a0**2 < 9 * D and max(0, a0 - 2 * delta * f) ** 2 < 4 * D
        seed = f + ratio * f * f / 6
        assert seed < 3 and (3 - seed) ** 2 > D
        rows.append(dict(coupling=str(d), discriminant=str(D), gap=str(a0)))
    assert discr(F(8, 5)) == F(19, 195) and discr(F(81, 50)) < 0
    return dict(retained=[str(v) for v in [a, b, c]], second=str(ratio), third=str(third), rows=rows)


def run():
    pairs = 0
    for i in range(1, 65):
        for j in range(1, i + 1):
            edge(i, j)
            pairs += 1
    return dict(
        angular_pairs=pairs,
        quaternion_products=24**3,
        moments=geometry(),
        profile=profile(),
        sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
    )


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    obj = run()
    text = json.dumps(obj, indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        OUT.write_text(text)
    print(text, end="")
