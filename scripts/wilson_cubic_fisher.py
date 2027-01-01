"""Outward-rounded constants and exact algebra for WILSON_CUBIC_FISHER.md."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from itertools import product
from math import factorial

from flint import arb, ctx

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_cubic_fisher.json"


def R(c):
    return 27 * (1 - c) / (2 * (1 - 2 * c) ** 3) - 1


def dR(c):
    return 27 * (5 - 4 * c) / (2 * (1 - 2 * c) ** 4)


def constants():
    c = -F(3, 5)
    d = dR(c)
    assert R(c) > 1 and R(F(-1)) == 0
    assert d == F(124875, 29282)
    assert 1 - c * c == F(4, 5) ** 2
    k = (arb(1) / 4).gamma() ** 4 / (4 * arb.pi() ** 2)
    assert arb("4.37687") < k < arb("4.37689") < arb("4.38")
    cost = d * F(4, 5) * 2 * F(438, 100)
    assert cost < 30
    target = (arb(32) / 5).exp()
    assert target > 601
    assert 30 / (target - 1) < arb("0.05")
    for i in range(300):
        assert factorial(2 * i + 1) >= 6**i * factorial(i)
    return dict(
        K_between=["4.37687", "4.37689"],
        derivative_max=str(d),
        coefficient_upper=str(cost),
        exp_6_4_gt=601,
        purity_lower="0.95",
        rate_per_2n="0.175",
    )


def algebra():
    count = 0
    for a in range(1, 34):
        for b in range(2 * a, 4 * a + 1):
            u = F(b * b - 3 * a * a, 3)
            v = a * (a * a + b * b)
            c = F(9 * a * a - b * b, 9 * a * a + b * b)
            assert R(c) == v**2 / u**3
            assert -108 * (u**3 + v**2) == -4 * b * b * (9 * a * a + b * b) ** 2
            count += 1
    spectra = 0
    digest = sha256()
    for w in product(range(6), repeat=5):
        ww = (5,) + w
        u = sum(x * x for x in ww)
        v = sum(x**3 for x in ww)
        p = sum(x**4 for x in ww)
        assert v * v <= u * p <= u**3
        digest.update(f"{u},{v},{p}\n".encode())
        spectra += 1
    return dict(rational_cubics=count, integer_spectra=spectra, spectra_sha256=digest.hexdigest())


def punctures():
    # Hyperbolic formula in the strip scaled so kappa=1.
    checks = 0
    for x, y, s in product(range(-8, 9), range(1, 13), range(19)):
        x, y, s = arb(x) / 3, arb(y) / 8, arb(s) / 6
        c = y.cos()
        d = -x if x < 0 else x - 3 if x > 3 else arb(0)
        m = 1 / d.cosh()
        num = c * c * m * m
        assert 0 < num < 1
        a = num / (1 - num)
        h = (s - x).cosh()
        g = (c / h).atanh()
        via_ratio = ((h + c) / (h - c)).log() / 2
        assert via_ratio.overlaps(g) and abs(g - via_ratio) < arb("1e-38")
        assert (g.sinh() / g).log() < a / (6 * (m * h) ** 2)
        integral = ((3 - x).tanh() + x.tanh()) / (m**2)
        assert 0 < integral < 2
        checks += 1
    return checks


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    ctx.prec = 192
    return dict(bits=ctx.prec, **constants(), **algebra(), puncture_checks=punctures())


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--write", action="store_true")
    record = json.dumps(run(), indent=2) + "\n"
    if args.parse_args().write:
        OUT.write_text(record)
    elif OUT.read_text() != record:
        raise RuntimeError("Record differs")
    print(record, end="")
