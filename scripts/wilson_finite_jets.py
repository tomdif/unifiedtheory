"""Finite checks for the sparse-pressure and real derivative proofs.

The rational and interval checks do not estimate any weak-coupling Wilson cumulant.
"""

from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
from random import Random
import json
from flint import arb, arb_series, ctx


OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_finite_jets.json"


def interval(x, digits=9):
    scale = 10**digits
    a = int((x.mid() * scale).floor().unique_fmpz())
    assert arb(a - 1) / scale < x < arb(a + 2) / scale
    return [a - 1, a + 2]


def anchor():
    pi = arb.pi()
    h = arb(11) / (6 * pi)
    k = pi / (2 * h)
    r0 = arb("0.09595")
    r = arb("0.096")
    g = -(k * r0 / 2).tanh().log()
    c = 4 * (arb("3.5") / r).log()
    finite_images = 8 * (arb("0.585") / r).log()
    order = 7 * pi / (2 * (k * r0).cosh())
    assert 7 * pi / 2 < 11
    assert c - 7 * g > arb("0.0176")
    assert finite_images > c
    assert order * arb(5).log() > c
    assert (-2 * k).exp() < arb(1) / 200
    assert 14 * (1 - 2 * (-2 * k).exp()) > arb("13.8")
    assert pi / 4 > (arb(1) / 2).sqrt()
    assert (k * 17 / (11 * pi**2) - arb(51) / 121).contains(0)
    for rad, target in [(arb("0.58"), arb("0.585")), (r0, r)]:
        err = rad**3 / (3 * (100 - rad**2) ** arb("1.5"))
        assert rad + err < target
        assert 4 * rad**3 / 300 < rad
    w = arb("0.058")
    assert w.cosh() / (2 - w.cosh()) < 2
    assert arb(10).exp() > 20000
    assert arb("0.002002").exp() < 2
    assert Q(1001, 1000) * (1 - Q(3, 20000)) > 1 + Q(1, 2000)
    assert Q(1001, 1000) * Q(3003, 1000) < Q(301, 100)
    rates = {}
    for x in ("0", "0.1", "0.5", "1", "1.5", "2", "2.3", "2.5", "3", "4"):
        rates[x] = interval(7 * pi / (2 * (k * arb(x)).cosh()))
    return dict(
        bits=ctx.prec,
        interval_denominator=10**9,
        h=interval(h),
        kappa=interval(k),
        circle=interval(c),
        circle_slack=interval(c - 7 * g),
        spectator_slack=interval(finite_images - c),
        Taylor_slack=interval(order * arb(5).log() - c),
        rate_prefactor=interval(14 * (1 - 2 * (-2 * k).exp())),
        order_per_clock=rates,
    )


def collared_reversal(rng):
    count = 0
    for n in range(2, 6):
        for _ in range(10):
            # A positive, positive-definite, symmetric convolution.
            m = [[Q(1 + int(i == j), n + 1) for j in range(n)] for i in range(n)]
            w = [rng.randint(1, 11) for i in range(n)]
            b = [[rng.randint(-8, 8) for j in range(n)] for i in range(n)]

            def sharp(v):
                return [[v[j][i] * Q(w[j], w[i]) for j in range(n)] for i in range(n)]

            def mark(v):
                return [
                    [sum(v[i][j] * m[j][k] for j in range(n)) / m[i][k] for k in range(n)]
                    for i in range(n)
                ]

            f = mark(b)
            j = mark(sharp(b))
            assert sharp(sharp(b)) == b
            for x in range(n):
                for y in range(n):
                    assert sum(m[x][s] * w[s] * m[s][y] * (f[s][y] - j[s][x]) for s in range(n)) == 0
                    count += 1
    return count


def moment_step(rng):
    count = 0
    for n in range(3, 12):
        for _ in range(28):
            # Match the exact second moment to a binary distribution.
            odds = [Q(1, 1)] + [Q(rng.randint(1, 20), 1000) for j in range(1, n)]
            probs = [arb(str(x / sum(odds))) for x in odds]
            p = (1 + (2 * sum(x * x for x in probs) - 1).sqrt()) / 2
            binary = (p, 1 - p)
            for num, den in ((5, 4), (3, 2), (7, 4), (2001, 2000)):
                v = arb(num) / den

                def power(values, r):
                    return -sum(x**r for x in values).log()

                assert power(probs, v) > power(binary, v)
                assert power(probs, 2 * v) < power(binary, 2 * v)
                assert power(probs, 2 * v) - 2 * power(probs, v) < power(binary, 2 * v) - 2 * power(
                    binary, v
                )
                count += 1
    return count


def compose(rng):
    # Check the pressure derivative rule by two independent power series.
    count = 0
    depth = 18
    ctx.cap = depth + 1
    for _ in range(30):
        masses = [rng.randint(1, 20) for j in range(4)]
        actions = [rng.randint(-9, 9) for j in range(4)]
        moments = [
            sum(Q(n * s**i, sum(masses)) for n, s in zip(masses, actions)) for i in range(depth + 1)
        ]
        cumulants = [Q()]
        for i in range(1, depth + 1):
            cumulants.append(
                moments[i]
                - sum(comb(i - 1, j - 1) * cumulants[j] * moments[i - j] for j in range(1, i))
            )
        delta = arb_series([0, 1, arb(1) / 3, arb(-2) / 7])
        partition = sum(n * (delta * s).exp() for n, s in zip(masses, actions))
        direct = partition.log()
        predicted = sum(arb(str(cumulants[j] / factorial(j))) * delta**j for j in range(1, depth + 1))
        for i in range(1, depth + 1):
            assert (direct[i] - predicted[i]).contains(0)
            count += 1
    return count


def singularity_control():
    # Select exactly the real parts of known complex logarithmic singularities.
    pi = arb.pi()
    k = 3 * pi**2 / 11
    h = pi / (2 * k)
    checks = 0
    for t in (4, 8, 16):
        x = arb("0.4")
        target = t * t * (-2 * k * x).exp()
        j = int((target / (2 * pi)).floor().unique_fmpz())
        y = (2 * j + 1) * pi
        z = -(y / (t * t)).log() / (2 * k)
        assert (t * t * (-2 * k * z).exp() - y).contains(0)
        assert (2 * k * (h / 2) - pi / 2).contains(0)
        # Positive and negative signs give logarithmic singularities at z +- i*h/2.
        for shift in (-1, 1):
            phase = shift * k * h
            assert phase.cos().contains(0)
            assert (y * phase.sin()).cos().contains(-1)
            checks += 1
    # On the compact segment [-.5,.5], Cauchy's bound on radius h/3
    # suppresses every normalized Taylor coefficient up to 11*t+1.
    scale = (-2 * k * (arb("0.5") + h / 3)).exp() / 2
    t0 = 4096
    assert scale * t0 > 12 * arb(3).log() + 1
    assert -scale * t0 * t0 + (11 * t0 + 1) * arb(3).log() < -t0
    return checks


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ctx.prec = 224
    rng = Random(271828)
    return dict(
        **anchor(),
        collar_identities=collared_reversal(rng),
        moment_enlargements=moment_step(rng),
        cumulant_compositions=compose(rng),
        toy_singularities=singularity_control()
    )


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--write", action="store_true")
    record = json.dumps(run(), indent=2) + "\n"
    if args.parse_args().write:
        OUT.write_text(record)
    elif OUT.read_text() != record:
        raise RuntimeError("Record differs")
    print(record, end="")
