"""Exact transport, energy and jumps for a moving Legendre approximation.

This tests the real identities and constants. It does not bound Wilson
prediction errors in the open weak-coupling regime.
"""

from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random

from flint import arb, ctx

from wilson_moving_derivative import add, derivative, interval, legendre, moment, translated, value

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_endpoint_pressure.json"


def twice(p, s):
    return {k: 2 * s * v for k, v in p.items() if v}


def algebra():
    rng = Random(85911)
    largest = 21
    ps = [legendre(j) for j in range(largest + 1)]
    cases, jumps, kernels = 0, 0, 0
    plus, minus = {}, {}
    for j, p in enumerate(ps):
        plus = add(plus, p, 2 * j + 1)
        minus = add(minus, p, (-1) ** j * (2 * j + 1))
        assert moment(plus, plus) == moment(minus, minus) == (j + 1) ** 2
        for k in range(j + 1):
            assert moment(plus, {k: 1}) == 1
            assert moment(minus, {k: 1}) == (-1) ** k
            kernels += 2
    for _ in range(16):
        ell, x = F(rng.randint(1, 21), 17), F(rng.randint(-15, 16), 11)
        source = {i: F(rng.randint(-10, 10), 3) for i in range(largest + 6)}
        f = translated(source, x, ell)
        fx = translated(derivative(source), x, ell)
        b, bx, kp, km = {}, {}, {}, {}
        for m, p in enumerate(ps):
            sign, z = (-1) ** m, 2 * m + 1
            a, ax = moment(f, p), moment(fx, p)
            b = add(b, p, z * a)
            bx = add(bx, p, z * ax)
            kp = add(kp, p, z)
            km = add(km, p, sign * z)
            r, rx = add(f, b, -1), add(fx, bx, -1)
            ep, em = value(r, 1), value(r, -1)
            # Two independent calculations of the endpoint residual.
            assert ep == value(f, 1) - moment(kp, f)
            assert em == value(f, -1) - moment(km, f)
            assert ep - sign * em == 2 * ell * ax
            assert add(twice(bx, ell), derivative(b), -2) == add(add({}, kp, ep), km, -em)
            d = moment(r, r)
            assert 4 * ell * moment(r, rx) == ep**2 - em**2
            assert d == moment(f, f) - moment(b, b)
            if m:
                assert old_ep - ep == z * a
                assert old_d - d == z * a * a == (old_ep - ep) ** 2 / z
                jumps += 1
            old_d, old_ep = d, ep
            cases += 1
    return dict(projection_and_balance=cases, jumps=jumps, kernel_moments=kernels)


def numerical():
    pi = arb.pi()
    c = pi / 2
    h = 11 / (6 * pi)
    ell = 3 / (10 * pi)
    rho = (h / ell).asinh()
    r = 17 / (11 * pi**2)
    x0 = arb("0.72")
    b = x0 + ell
    corr = b + r * ((b / 10).asinh() - b / (100 + b * b).sqrt())
    assert b < corr < arb("0.821")
    base = rho * arb("0.060")
    last = base * (-x0 * c / h).exp()
    assert base < arb("0.151")
    assert last < arb("0.0218")
    rem1, rem2 = arb("0.16856961") - base, arb("0.02232607") - last
    assert rem1 > 0 and rem2 > 0
    return dict(
        denominator=10**9,
        corrected_window_stop=interval(corr),
        strong_base_cost=interval(base),
        strong_base_slack=interval(rem1),
        strong_end_cost=interval(last),
        strong_end_slack=interval(rem2),
    )


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    ctx.prec = 224
    data = json.dumps(dict(bits=ctx.prec, **numerical(), **algebra()), indent=2) + "\n"
    if args.write:
        OUT.write_text(data)
    elif data != OUT.read_text():
        raise ValueError("Record mismatch")
    print(data, end="")


if __name__ == "__main__":
    main()
