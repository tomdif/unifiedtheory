"""Cross-check the 6^3 occupation recurrence and sum the whole electric tail."""

from argparse import ArgumentParser
from fractions import Fraction as F
from collections import Counter
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import json

from flint import arb, ctx
import wilson_alternating_links as angles
from wilson_square_products import a

DATA = Path(__file__).resolve().parents[1] / "data" / "wilson_occupied_tail.json"
if not __debug__:
    raise RuntimeError("Assertions required.")

N = 280
V = 216
UNIT = 10**13
W = F(19548, 100000)
RHO = F(683, 1000)


def kernel(bits):
    ctx.prec = bits
    angles.even_colors()
    angles.LIMITS[6] = (1020, 19548)
    angles.ROWS[6] = {5: (635, 13065, 1400)}
    return dict(angles=angles.graph_check(6, {0: [0] * 5}), base=angles.base_check())


def companion(n):
    # Direct Fourier blocks of the nonbacktracking matrix. The adjacency
    # eigenvalues of the torus are sums of three sixth-root cosine values.
    levels = Counter(sum(t) for t in product((2, 1, -1, -2, -1, 1), repeat=3))
    vals = [0] * (n + 1)
    for j, count in levels.items():
        x, y = 2, j
        for k in range(2, n + 1):
            x, y = y, j * y - 5 * x
            vals[k] += count * (y + (4 if k % 2 == 0 else 0))
    assert all(x == 0 for x in vals[1::2])
    assert vals[2] == 0 and vals[4] == 8 * 648 and vals[6] == 12 * (3888 + 864 + 108)
    assert sum(levels.values()) == V
    return vals


def ceiling(q):
    return -(-q.numerator // q.denominator)


def certify(lines):
    rows = [list(map(int, l.split())) for l in lines.splitlines()]
    assert [q[0] for q in rows] == list(range(4, N + 1, 2))
    c = companion(N)
    full = [F(1)] + [F(0)] * N
    mass = [F(0)] * (N + 1)
    for n, r, empty, half, end in rows:
        assert F(c[n], 5**n) <= F(r, UNIT)
        assert 0 <= end <= half <= empty
        # Exact unweighted exponential coefficient, with the powers of five
        # removed and the visit factor common in the fully occupied box.
        full[n] = sum(2 * c[j] * full[n - j] for j in range(4, n + 1, 2)) / n
        assert full[n] * (RHO / 5) ** n <= F(end, UNIT)
        assert full[n] / 5**n >= 0
        mass[n] = min(F(empty, UNIT), full[n] / 5**n * RHO ** max(n - V, 0)) * (5 * W) ** n
    assert F(rows[0][2], UNIT) >= F(2 * c[4], 4 * 5**4)
    assert F(rows[1][2], UNIT) >= F(2 * c[6], 6 * 5**6)
    return mass, c, rows


def tail(c, bits):
    ctx.prec = bits
    # Except for the two roots at +/-5 of the nonbacktracking matrix,
    # all eigenvalues have absolute value <=4. Use 3 as the normalized bound.
    assert 2+(6*V-2)*F(4,5)**N < 3
    z = a(".99")
    e = sum(2 * c[j] * z**j / (j * 5**j) for j in range(4, N + 1, 2))
    e += 2 * 3 * z ** (N + 2) / ((N + 2) * (1 - z**2))
    w = angles.A(W)
    rho = angles.A(RHO)
    assert 5 * w * rho < z
    q = (5 * w * rho / z) ** (N + 2) * rho ** (-V) * e.exp()
    return angles.up(q, 16), angles.up(e, 10)


def run(lines):
    mass, c, rows = certify(lines)
    k = kernel(160)
    assert k == kernel(256)
    extra, e = tail(c, 160)
    assert (extra, e) == tail(c, 256)
    kk = (
        80,
        100,
        120,
        140,
        150,
        160,
        170,
        180,
        190,
        196,
        200,
        204,
        210,
        216,
        220,
        230,
        240,
        250,
        260,
        270,
        280,
    )
    limits = {str(n): ceiling(10**12 * (sum(mass[n:]) + F(extra, 10**16))) for n in kk}
    return dict(
        kernel=k,
        N=N,
        unit=UNIT,
        rho=str(RHO),
        w=str(W),
        exponent_e10=e,
        above_e16=extra,
        limits_e12=limits,
        rows=rows,
    )


def main():
    p = ArgumentParser()
    p.add_argument("--write", action="store_true")
    p.add_argument("--quick", action="store_true")
    args = p.parse_args()
    assert not (args.quick and args.write)
    if args.quick:
        lines = "\n".join(" ".join(map(str, row)) for row in json.loads(DATA.read_text())["rows"])
    else:
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / "visits"
            source = Path(__file__).with_suffix(".cpp")
            subprocess.run(
                [
                    "c++",
                    "-std=c++17",
                    "-Wall",
                    "-Wextra",
                    "-O3",
                    "-ftrapv",
                    str(source),
                    "-o",
                    str(exe),
                ],
                check=True,
            )
            lines = subprocess.check_output([str(exe)], text=True)
    result = run(lines)
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        DATA.write_text(data)
    assert data == DATA.read_text()
    print(json.dumps({k: v for k, v in result.items() if k != "rows"}, indent=2))


if __name__ == "__main__":
    main()
