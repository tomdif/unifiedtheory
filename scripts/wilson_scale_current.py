"""Interval certificate for the two ratios in WILSON_SCALE_CURRENT.md."""

from argparse import ArgumentParser
from fractions import Fraction as F
import json
from pathlib import Path

from flint import arb, ctx


OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_scale_current.json"


def ball(x):
    return arb(x.numerator) / x.denominator


def B(t):
    return t - 1 - t.log()


def L(t, r):
    return (
        (1 / r + 1 / t) * ((1 - 1 / t) * r).exp() + (t / 3 - 1 / r) * ((1 - t) * r).exp() - 4 * t / 3
    )


def run():
    if not __debug__:
        raise RuntimeError("Please run with assertions enabled")
    ctx.prec = 160
    t, q, a, b = map(arb, ("1.18", "0.365", "0.276", "0.0026"))
    assert 0 < q < 1 < t and 0 < b < a
    delta = a * B(t) - b * B(q)
    assert arb("0.00302858") < delta < arb("0.00302859")

    # 0 < r <= 1. Use the mean value theorem on the difference quotient.
    small = a * (t * (1 - 1 / t).exp() + t / 3) + b * ((1 / q - q) * (1 - q).exp() + 4 * q / 3)
    assert small < arb("0.51")
    # r >= 20. One negative exponential dominates the growing positive
    # exponential, and the remaining terms are negative in total.
    assert a * t / 3 + b * 4 * q / 3 < a * 4 * t / 3
    assert 0 < 1 - 1 / t < 1 - q and q / 3 - 1 / arb(20) > 0
    good = b * (q / 3 - 1 / arb(20)) * ((1 - q) * 20).exp()
    bad = a * (1 / t + 1 / arb(20)) * ((1 - 1 / t) * 20).exp()
    assert good > 10 * bad > 0
    # Evaluate every point in [1,20] using closed, overlapping Arb balls.
    # All endpoints and midpoints here are exactly dyadic.
    stack = [(F(1), F(20), 0)]
    sizes = {}
    bound = arb("0.998")
    while stack:
        x, y, d = stack.pop()
        r = arb(ball((x + y) / 2), ball((y - x) / 2))
        assert r.contains(ball(x)) and r.contains(ball(y)) and r > 0
        if a * L(t, r) - b * L(q, r) < bound:
            sizes[d] = sizes.get(d, 0) + 1
        else:
            assert d < 24
            m = (x + y) / 2
            stack.extend([(x, m, d + 1), (m, y, d + 1)])
    assert sum(F(n, 2**d) for d, n in sizes.items()) == 1
    return {
        "ratios": ["59/50", "73/200"],
        "multipliers": ["69/250", "13/5000"],
        "bound_on_0_1": "0.51",
        "bound_on_1_20": "0.998",
        "bound_on_20_infty": "0",
        "precision_bits": ctx.prec,
        "subintervals_by_depth": {str(k): sizes[k] for k in sorted(sizes)},
        "delta_between": ["0.00302858", "0.00302859"],
    }


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("--write", action="store_true")
    result = json.dumps(run(), indent=2) + "\n"
    if args.parse_args().write:
        OUT.write_text(result)
    elif OUT.read_text() != result:
        raise RuntimeError("Record differs")
    print(result, end="")
