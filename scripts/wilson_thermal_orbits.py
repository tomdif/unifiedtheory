"""Exact finite controls of the inequalities in WILSON_THERMAL_ORBITS.md."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
import json
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable Python assertions")

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_thermal_orbits.json"


def gram(n=96):
    # Clear denominators before checking the determinant and the squared inequality.
    # c=k/n, a=i/n, b=j/n, R^2=2(1+c).
    accepted = 0
    tight = 0
    for k in range(n // 2, n + 1):
        for i in range(n + 1):
            for j in range(i, n + 1):
                if n**3 + 2 * i * j * k < n * (i * i + j * j + k * k):
                    continue
                accepted += 1
                p = n * (i + j) - (i - j) ** 2
                assert p >= 0
                slack = 2 * (n + k) * p**2 - 16 * n * (i * j) ** 2
                assert slack >= 0
                tight += slack == 0
    return dict(grid=n, admissible=accepted, tight=tight)


def interval():
    # The crossing polynomial has positive second derivative on the entire interval.
    a, b = F(1, 2), F(51, 100)

    def p(x):
        return 169 * x**3 - 143 * x**2 + 27 * x + 1

    assert 6 * 169 * a - 2 * 143 > 0
    assert max(p(a), p(b)) < 0
    return [str(p(a)), str(p(b))]


def cyclic():
    """Integer unnormalized autocorrelation kernels, with positive row values."""
    cases = 0
    max_ratio = F(0)
    exception = 0
    for n in (2, 4, 5, 8, 15, 16, 27, 32, 60, 81):
        for mode in range(1, 9):
            for width in (1, 2, 4, 6, 11, n):
                v = [max(0, width - min(mode * i % n, (-mode * i) % n)) for i in range(n)]
                row = [sum(v[i] * v[(i + j) % n] for i in range(n)) for j in range(n)]
                a = sum(row)
                assert a == sum(v) ** 2 and a > 0
                z = F(n * row[0], a)
                delta = z - F(n * sum(r * r for r in row), a * a)
                shift = z - F(n * row[1], a)
                mov = z - 1
                # The normalized rows have constant diagonal, hence G=eta=delta/z.
                G = F(sum(r * (row[0] - r) for r in row), row[0] * a)
                assert G == delta / z
                assert mov <= 15 * delta + 20000 * shift
                if shift and mov > 15 * delta:
                    exception += 1
                if delta:
                    max_ratio = max(max_ratio, mov / delta)
                cases += 1
    return dict(cases=cases, requiring_shift=exception, max_ratio_when_delta_positive=str(max_ratio))


def circles():
    # On the circle use ((2+2*cos(theta))**n) / binom(2n,n).
    ratios = {}
    for n in (1, 4, 16, 64, 256, 1024, 4096):
        c = comb(2 * n, n)
        z = F(4**n, c)
        z2 = F(comb(4 * n, 2 * n), c * c)
        if n <= 256:
            assert sum(comb(2 * n, k) ** 2 for k in range(2 * n + 1)) == comb(4 * n, 2 * n)
        assert z - 1 <= 15 * (z - z2)
        ratios[n] = (10**6 * (z - 1)) // (z - z2)
    assert ratios[4096] > 3300000
    return ratios


def run():
    return dict(
        sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        gram=gram(),
        crossing=interval(),
        cyclic=cyclic(),
        circle_ratios_millionths_rounded_down=circles(),
    )


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    text = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        OUT.write_text(text)
    print(text, end="")
