"""Finite arithmetic for WILSON_DYADIC_MOMENTUM.md.

The transfer comparison and its Wilson hypotheses are separate arguments.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Checks need Python assertions")

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_dyadic_momentum.json"


def lattice(k):
    assert k % 2 == 0
    # Units of T. Both pairs of generators are integer changes of basis.
    d = k * k
    u = (1, 1)
    v = (d // 2, -d // 2)
    for i in range(2):
        assert (d // 2) * u[i] - v[i] == (0, d)[i]
        assert (d // 4) * (2, 0)[i] - (0, d // 2)[i] == v[i]
    assert abs(u[0] * v[1] - u[1] * v[0]) == d
    assert 2 * v[1] == -d


def check_loop(j, D, gamma):
    assert D % 2 == 0 and D >= 100 * j ** (gamma + 2)
    a = j + 1
    i = ((D // 2 - a * j) * pow(a * a, -1, j * j)) % (j * j)
    h, remainder = divmod(D // 2 - a * a * i - a * j, j * j)
    assert h >= 0 and remainder == 0 and 2 * j * j * (i + h) <= D
    x1 = D - 2 * i * a
    x2 = F(a, j) * x1 - 2 * a
    assert x2 - 2 * h * j == D
    assert D * F(1, 2) < x1 <= D <= x2 < 2 * D
    t = F(a, j) * x1 - a
    tnew = x1 - j
    assert D * F(1, 2) < t < 2 * D and D * F(1, 2) < tnew < 2 * D
    # Same spatial generator and closing on the diagonal lattice.
    p = (t, a)
    q = (0, x1)
    pp = (x2, 0)
    qq = (-j, tnew)
    assert j * p[0] - a * q[0] == j * pp[0] - a * qq[0] == j * t
    assert j * p[1] - a * q[1] == j * pp[1] - a * qq[1] == -j * t
    for coord in (0, 1):
        assert p[coord] - pp[coord] == a and q[coord] - qq[coord] == j
    assert 50 * j**gamma * j * (j + 1) <= D


def dyadic():
    # Includes negative labels and the class with no nonzero lift.
    count = 0
    for d in (4, 16, 36, 256, 4096):
        for j in range(-2048, 2049):
            p = d * j
            layers = [u for u in range(13) if p % (d << (u + 1)) == d << u]
            assert len(layers) == int(j != 0)
            if j:
                assert 1 << layers[0] == (j & -j)
            count += 1
    return count


def odd_positions():
    count = 0
    for gap in (1, 2, 4, 17):
        for shift in (0, 1, 3):
            values = {0}
            for j in range(12):
                val = (1 + 2 * j * (j + 1)) * (-1) ** (j + shift) << (j * gap + shift)
                values |= {v + val for v in values}
                modulus = 1 << (j * gap + shift + 1)
                assert len({x % modulus for x in values}) == 1 << (j + 1)
                count += len(values)
    return count


def clocks():
    n = 0
    for H in (1200, 2400, 4800):
        epsilon = F(1, 2**H)
        delta = F(1, 2 ** (H // 20))
        M = 2 ** (H // 30)
        for m in (2, 5, 9, 17, 33):
            ratio = F(M - 1, m - 1)
            T = M * ratio**3
            first = F(M**4, m**3)
            assert first <= T <= first * (1 + 14 * F(1, m))
            assert T * F(m - 1, M - 1) ** 3 == M
            assert 8 * T**4 * epsilon < F(1, 10**50)
            assert (T - 1) * delta / (16 * m**3) > 10**12
            assert delta / (2 * m) ** 3 - 3 * m * m * epsilon >= delta / (16 * m**3)
            n += 1
    return n


def main():
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for k in range(2, 1026, 2):
        lattice(k)
    loops = 0
    for gamma in (4, 5, 9, 16):
        for j in range(4, 260):
            for offset in (0, 1, 3, 256, 3**88):
                check_loop(j, 100 * j ** (gamma + 2) + 2 * offset, gamma)
                loops += 1
    result = dict(
        knots=512,
        crossing_loops=loops,
        integer_labels=dyadic(),
        return_clocks=clocks(),
        subset_sums=odd_positions(),
    )
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUTPUT.write_text(data)
    elif OUTPUT.exists():
        assert OUTPUT.read_text() == data
    print(data, end="")


if __name__ == "__main__":
    main()
