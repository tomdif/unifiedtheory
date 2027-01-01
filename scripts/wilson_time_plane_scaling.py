"""Checks for WILSON_TIME_PLANE_SCALING, using FLINT ball arithmetic."""

from flint import arb as A, ctx
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_time_plane_scaling.json"


def sq(x):
    return (x / 2).sin() ** 2


def energy(p, n):
    return 2 * n * (sq(p[0] / n) + sq(p[1] / n)).sqrt().asinh()


def bracket(x):
    i = int((x * 10**11).mid().floor().unique_fmpz())
    assert i - 1 < x * 10**11 < i + 2
    return [i - 1, i + 2]


def direct(q, x, y, j):
    """Three active axes of the four-dimensional recursion. k_3 = 0."""
    if not j:
        return 1 / (4 * (sq(q) + sq(x) + sq(y)))
    v = A(1) / 12
    for t in [q / 2, q / 2 + A.pi()]:
        for a in [x / 2, x / 2 + A.pi()]:
            for b in [y / 2, y / 2 + A.pi()]:
                w = ((1 - sq(a)) * (1 - sq(b))) ** 2 / 4
                v += w * direct(t, a, b, j - 1)
    return v


def momenta(x, n):
    if x.is_zero():
        yield A(0), A(1)
        return
    for i in range(-(n // 2), n - n // 2):
        u = x + 2 * i * A.pi()
        yield u, (sq(x) / (n * n * sq(u / n))) ** 2


def geometric(x):
    return 1 / (1 - x)


def separate(q, x, y, j):
    """Sum over spatial aliases with the time spectrum evaluated explicitly."""
    n = 2**j
    a, b = 2 * sq(x) / 3, 2 * sq(y) / 3
    t = A(0)
    for power, coeff in enumerate(((1 - a) * (1 - b), a * (1 - b) + b * (1 - a), a * b)):
        r = A(1) / (2 * 4**power)
        t += coeff * (1 - r**j) * geometric(r) / 12
    for u, g in momenta(x, n):
        for v, h in momenta(y, n):
            e = energy([u, v], n)
            t += g * h * e.sinh() / (2 * n * (e / n).sinh() * (e.cosh() - q.cos()))
    return t


def run(bits):
    ctx.prec = bits
    P = 10 * A.pi() / 32
    ax = [P, A(0)]
    sp = [3 * P / 5, 4 * P / 5]
    rows = []
    for j in [0, 1, 2, 3, 4, 6, 8, 10, 16, 24, 32, 40]:
        n = 2**j
        d = (energy(sp, n) - energy(ax, n)) * n**2 / (P**3)
        assert (A(1) / 65) < d < (A(1) / 44)
        if j >= 8:
            assert abs(d - A(12) / 625) < A(1) / n**2 + A(2) ** (-bits + 12) * n**2
        rows.append(dict(depth=j, scaled_split_e11=bracket(d)))
    checks = 0
    for j in range(4):
        for p in [ax, sp]:
            for q in [A.pi() / 3, A(0)]:
                delta = direct(q, *p, j) - separate(q, *p, j)
                assert delta.contains(0) and abs(delta) < A(2) ** (-bits + 35)
                checks += 1
    for j in range(1, 6):
        q = A.pi() / 7
        delta = direct(q, A(0), A(0), j) - (1 / (4 * sq(q)) + (1 - A(1) / 2**j) / 6)
        assert delta.contains(0) and abs(delta) < A(2) ** (-bits + 35)
        checks += 1
    return dict(
        period=32, axial=[5, 0, 0], split=[3, 4, 0], direct_checks=checks, limit="12/625", rows=rows
    )


def main():
    par = argparse.ArgumentParser()
    par.add_argument("--write", action="store_true")
    opt = par.parse_args()
    a = run(160)
    assert a == run(256)
    t = json.dumps(a, indent=2) + "\n"
    if opt.write:
        OUT.write_text(t)
    assert OUT.read_text() == t
    print(json.dumps(a))


if __name__ == "__main__":
    main()
