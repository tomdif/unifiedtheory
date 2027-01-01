"""Interval bounds and exact polynomial transport for the real Wilson criteria."""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb
from pathlib import Path
from random import Random
import json

from flint import arb, ctx

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_moving_derivative.json"


def interval(x, digits=9):
    power = 10**digits
    a = int((x.mid() * power).floor().unique_fmpz())
    assert arb(a - 1) / power < x < arb(a + 2) / power
    return [a - 1, a + 2]


def constants():
    pi = arb.pi()
    c = pi / 2
    h = arb(11) / (6 * pi)
    b = arb(7) / 4
    delta = arb(9) / 55
    u = 1 / (1 + delta**2).sqrt()
    ell = h * delta
    rho = (1 / delta).asinh()
    p = (-rho).exp()
    big = (b / delta).asinh()
    moving_slope = b.log() - 3 / (2 * c * b)
    moving_edge = -b.log() - (b * c).cos() / c
    effective = (7 * pi / 16).cos()
    assert moving_slope > arb("0.013")
    assert moving_edge > arb("0.028")
    assert effective > arb("0.195")
    assert 1 / c < arb(4).log()
    assert ell < arb("0.09595")
    assert rho > u / c
    assert 2 * ell * arb("0.585") / arb("0.58") < arb("0.193")
    assert 4 * (arb("0.585") / arb("0.193")).log() > arb("4.4")
    assert b.log() - arb("0.01") < big - rho < b.log()
    leg_slope = -big + rho - u / c * (c * b).cos()
    leg_edge = -b.log() - u / c * (c * b).cos()
    assert leg_slope > arb("0.025")
    assert leg_edge > arb("0.020")
    r1 = (1 + p * p) / (2 * b) + p**2 / b**2
    r0 = 3 * p / (delta * c * b * b.log()) + p**2 / b**2
    assert r1 < arb("0.291") and r0 < arb("0.971")
    c0 = 4 * (arb("3.5") / arb("0.096")).log()
    sigma = arb("5.7")
    assert sigma * rho < arb("14.307") < c0
    assert sigma * u / c > arb("3.581")
    return dict(
        denominator=10**9,
        moving_slope_margin=interval(moving_slope),
        moving_edge_margin=interval(moving_edge),
        sqrt_damping=interval(effective),
        ell=interval(ell),
        rho=interval(rho),
        e_rho=interval(rho.exp()),
        legendre_phase_margin=interval(leg_slope),
        legendre_horizontal_margin=interval(leg_edge),
        legendre_initial_slack=interval(c0 - sigma * rho),
        recurrence_at_one=interval(r1),
        recurrence_at_zero=interval(r0),
        legendre_rate=interval(sigma * u / c),
    )


def legendre(n):
    # Rodrigues' formula, in exact monomial coordinates.
    return {
        n - 2 * k: (-1) ** k * F(comb(n, k) * comb(2 * n - 2 * k, n), 2**n) for k in range(n // 2 + 1)
    }


def derivative(p):
    return {j - 1: j * a for j, a in p.items() if j}


def value(p, s):
    return sum(a * s**j for j, a in p.items())


def add(a, b, scale=1):
    return {i: q for i in a.keys() | b.keys() if (q := a.get(i, 0) + scale * b.get(i, 0))}


def moment(p, f):
    return sum(
        c * d * F(1, i + j + 1) for i, c in p.items() for j, d in f.items() if (i + j) % 2 == 0
    )


def translated(f, x, ell):
    return {
        j: ell**j * sum(a * comb(i, j) * x ** (i - j) for i, a in f.items() if i >= j)
        for j in range(1 + max(f))
    }


def transport():
    # Independent exact integrals for the differentiated moment recurrence,
    # jump and real/complex extension. Each check is polynomial in s.
    rng = Random(20261224)
    n = 23
    pol = [legendre(k) for k in range(n + 3)]
    dp = list(map(derivative, pol))
    ddp = list(map(derivative, dp))
    for j in range(1, n + 1):
        assert add(dp[j + 1], dp[j - 1], -1) == add({}, pol[j], 2 * j + 1)
        assert value(pol[j], F(1)) == 1
        assert value(pol[j], F(-1)) == (-1) ** j
        assert moment(pol[j], {0: 1}) == 0
    cases = 0
    for trial in range(14):
        ell = F(rng.randint(1, 7), 21)
        x = F(rng.randint(-21, 21), 13)
        f = {i: rng.randint(-20, 20) for i in range(1, n + 5)}
        fx = translated(f, x, ell)
        df = translated(derivative(f), x, ell)
        a = [moment(p, fx) for p in pol]
        da = [moment(p, df) for p in pol]
        b = {0: a[0]}
        v = {}
        vx = {}
        for j in range(1, n + 1):
            assert ell * (da[j - 1] - da[j + 1]) == (2 * j + 1) * a[j]
            b = add(b, pol[j], (2 * j + 1) * a[j])
            old = v
            v = add(old, dp[j], a[j - 1] - a[j + 1])
            vx = add(vx, dp[j], ell * (da[j - 1] - da[j + 1]))
            assert v == add(add(b, dp[j + 1], -a[j]), dp[j], -a[j + 1])
            assert vx == derivative(b)
            assert add(vx, derivative(v), -1) == add(add({}, ddp[j + 1], a[j]), ddp[j], a[j + 1])
            assert moment(b, {0: 1}) == a[0]
            assert add(v, old, -1) == add({}, dp[j], a[j - 1] - a[j + 1])
            cases += 1
    return cases


def recovery():
    # Evaluation at 0 by Legendre projection on [0,1].
    cases = 0
    w = {}
    for j in range(32):
        # P_j(2s-1)
        w = add(w, translated(legendre(j), -1, 2), (2 * j + 1) * (-1) ** j)
        for k in range(j + 1):
            assert sum(c * F(1, i + k + 1) for i, c in w.items()) == int(k == 0)
            cases += 1
    return cases


def moving():
    # Exercise the real residual relation at each degree and the endpoint
    # inversion at arbitrarily displaced equispaced nodes.
    rng = Random(314)
    count = 0
    for n in range(4, 31):
        f = {i: F(rng.randint(-8, 8), 7) for i in range(n, 2 * n + 1)}
        x = F(rng.randint(-4, 12), 19)
        h = F(3, 5)
        ds = translated(f, x, h)
        dsdx = translated(derivative(f), x, h)
        for m in range(n):
            assert dsdx[m] * h == (m + 1) * ds[m + 1]
            count += 1
        for r in range(1, min(n, 8) + 1):
            us = [-F(n * r + i, r) for i in range(r + 1)]
            poly = {i: ds[i] for i in range(r + 1)}
            interp = {}
            for i, x_i in enumerate(us):
                basis = {0: F(1)}
                for j, x_j in enumerate(us):
                    if i != j:
                        tmp = add({k + 1: a for k, a in basis.items()}, basis, -x_j)
                        basis = {k: a / (x_i - x_j) for k, a in tmp.items()}
                interp = add(interp, basis, value(poly, x_i))
            assert add(interp, poly, -1) == {}
            count += 1
    return count


def run():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    ctx.prec = 224
    return dict(
        bits=ctx.prec,
        **constants(),
        transport=transport(),
        endpoint_moments=recovery(),
        moving_residuals_and_interpolation=moving(),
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
