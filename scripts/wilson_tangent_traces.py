"""Exact return and trace inequalities with interval estimates for WILSON_TANGENT_TRACES.md."""

from argparse import ArgumentParser
from pathlib import Path
from fractions import Fraction as F
from random import Random
import json

from flint import arb, ctx


OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_tangent_traces.json"


def anchor():
    r = F(96, 1000)
    a = (1 - r * r / 8) / (1 - r * r / 12) / (1 - r * r / 4)
    assert 10 * a * r < F(962, 1000) and F(169, 100) * (7 * a / 8) ** 4 < 1
    assert 4 / (1 - F(4, 40**2)) < 5
    assert 1 / (1 - F(1, 40**4)) < F(3, 2)
    n = 1000
    m = 192 * n**3
    t = 2 * n
    b = F(962, 1000)
    assert 5 * m * b**t < F(1, 2)
    assert 5**6 * m**5 * b ** (2 * t) < F(1, 4)
    k = F(n + 1, n)
    assert k**3 * b**2 < 1 and k**15 * b**4 < 1
    assert 2 * m * (r / F(7, 2)) ** (8 * n) < F(1, 1000)
    assert k**3 * (r / F(7, 2)) ** 8 < 1
    h = arb(11) / (6 * arb.pi())
    kappa = arb.pi() / (2 * h)
    r0 = arb("0.09595")
    assert r0 - (1 - r0 * r0 / 100).log() / 2 < arb("0.096")
    g = -(kappa * r0 / 2).tanh().log()
    gain = 4 * (arb("3.5") / arb("0.096")).log() - 7 * g
    assert arb("0.01763") < gain < arb("0.01764")
    assert arb(8 * m).log() < 2 * n * arb("0.0176")
    assert F(3, n) < 2 * F(176, 10000)
    return dict(
        n_min=n,
        m_at_n_min=m,
        b_max="0.962",
        rate_slack=["0.01763", "0.01764"],
        anchor="0.09595",
        source=7,
    )


def root():
    def R(c):
        return 27 * (1 - c) / (2 * (1 - 2 * c) ** 3) - 1

    def d(c):
        return 27 * (5 - 4 * c) / (2 * (1 - 2 * c) ** 4)

    x, y = F(-61, 100), F(-60, 100)
    assert R(x) < 1 < R(y)
    assert d(x) > 4
    assert 27 * (36 + 24 * F(66, 100)) < 18 * 2 * F(21, 10) ** 5
    assert 4 - F(18, 40) > 3 and F(66, 100) ** 2 < F(1, 2)
    e = F(1, 1000)
    assert 5 + 4 * e + e * e < 6 * (1 - e) ** 3 and 6 * e < F(3, 20)
    assert F(28, 4) * F(32, 35) == F(64, 10)
    return dict(c0_bounds=["-0.61", "-0.60"], upper_R_second=18, strip_factor="32/35")


def matrix_checks():
    # Independent integer tests on nonnormal matrices using a
    # weighted l1 norm.
    rng = Random(314159)
    count = 0
    for d in range(2, 7):
        for _ in range(100):
            b = [[rng.randint(-12, 12) for j in range(d)] for i in range(d)]
            a = [rng.randint(1, 10) for i in range(d)]
            w = [rng.randint(0, 32) for i in range(d)]
            q = max(F(sum(a[i] * abs(b[i][j]) for i in range(d)), a[j]) for j in range(d))
            wb = [[w[i] * v for v in row] for i, row in enumerate(b)]
            mat = wb
            for t in range(1, 10):
                trace = sum(mat[i][i] for i in range(d))
                assert abs(trace) <= q**t * sum(x**t for x in w)
                count += 1
                mat = [
                    [sum(mat[i][k] * wb[k][j] for k in range(d)) for j in range(d)] for i in range(d)
                ]
    return count


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ctx.prec = 192
    return dict(bits=ctx.prec, **anchor(), **root(), matrix_tests=matrix_checks())


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--write", action="store_true")
    record = json.dumps(run(), indent=2) + "\n"
    if args.parse_args().write:
        OUT.write_text(record)
    elif OUT.read_text() != record:
        raise RuntimeError("Record differs")
    print(record, end="")
