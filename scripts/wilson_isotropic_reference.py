"""Exact controls for WILSON_ISOTROPIC_REFERENCE."""

from fractions import Fraction as F
from pathlib import Path
from itertools import permutations, product
from math import factorial
import argparse
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_isotropic_reference.json"


def circulant(m):
    # Apply (38+5 shift+5 shift^-1)H = 48(2-shift-shift^-1) on a 2m-cycle.
    def forward(h):
        a = [h, (96 - 38 * h) / 10]
        for k in range(1, m):
            a.append(((-48 if k == 1 else 0) - 38 * a[-1] - 5 * a[-2]) / 5)
        return a

    def end(a):
        return 38 * a[-1] + 10 * a[-2]

    y, z = end(forward(F(0))), end(forward(F(1)))
    a = forward(y / (y - z))
    assert not end(a)
    assert a[0] + 2 * sum(a[1:m]) + a[m] == 0
    assert a[2] > 0
    h = -sum(j * j * a[j] for j in range(1, m)) - m * m * a[m] / 2
    return a, h


def flux_path(nu, axis_coords):
    # U_nu(x) = i^sum_{j<nu} x_j. Test path at origin in Z_4 phases.
    w = [F(0)] * 4
    num = 0
    for ds in product((-1, 0, 1), repeat=3):
        steps = [(j, v) for j, v in zip(axis_coords, ds) if v]
        for p in permutations(steps):
            x = [0] * 4
            phase = 0
            for j, v in p + ((nu, 1), (nu, 1)) + tuple((j, -v) for j, v in reversed(p)):
                x[j] += v
                phase += v * sum(x[:j])
            assert x == [2 * int(j == nu) for j in range(4)]
            assert (phase - 2 * sum(v for j, v in p if j != nu)) % 4 == 0
            w[phase % 4] += F(1, 2 ** (3 + len(p)) * factorial(len(p)))
            num += 1
    assert num == 79 and w == [F(1, 2), 0, F(1, 2), 0]
    return num


def checks():
    kpath = sum(
        flux_path(nu, [j for j in range(4) if j != omitted])
        for nu, omitted in product(range(4), repeat=2)
    )
    values = []
    old, new = F(0), -F(28, 5)
    for m in range(2, 65):
        old, new = new, -F(38, 5) * new - old
        a, h = circulant(m)
        assert h == 1 - 4 * m / new
        if m <= 5:
            values.append({"L": 2 * m, "moment": str(h), "row": list(map(str, a))})
    h4, h6 = map(lambda r: F(r["moment"]), values[:2])
    assert h4 == F(108, 133) and h6 == F(3436, 3311)
    assert (h6 - h4) / 2 == F(7100, 62909)

    def f(s, a, c):
        return 1 / (4 * s) + a + c * s

    a = c = F(0)
    num = 0
    for j in range(33):
        assert a == -F(5, 36) * (1 - F(1, 4) ** j)
        assert c == F(1, 54) - F(5, 54) * F(1, 4) ** j + F(2, 27) * F(1, 16) ** j
        na, nc = a / 4 - F(5, 48), -a / 8 + c / 16
        for i in range(1, 65):
            z = F(i, 128)
            s = 4 * z * (1 - z)
            assert f(s, na, nc) == F(1, 12) + ((1 - z) ** 2 * f(z, a, c) + z * z * f(1 - z, a, c)) / 4
            p = (1 - F(1, 2) ** j) / 6
            assert f(s, p / 2 + F(1, 12), 0) == F(1, 12) + (f(z, p, 0) + f(1 - z, p, 0)) / 4
            assert f(s, -F(5, 36), F(1, 54)) == (1 - s / 3) * (1 - 2 * s / 9) / (4 * s)
            num += 1
        a, c = na, nc
    iso = (F(48, 7) - 2 * F(48, 19)) / 3
    tp = (2 * F(12, 7) - 3) / 3
    assert iso == F(80, 133) and tp == F(1, 7)
    return {
        "directed_flux_paths": kpath,
        "alias_pairs_per_rule": num,
        "even_periods_tested": 63,
        "first_rows": values,
        "split_4x6x6x6": str((h6 - h4) / 2),
        "two_momentum_discrepancies": [str(iso), str(tp)],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    data = json.dumps(checks(), indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(data)
    else:
        assert OUT.read_text() == data
    print(data, end="")
