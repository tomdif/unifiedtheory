"""Exact sufficient constants and analytic controls for WILSON_BALL_GAP.md.

The local Poincare and shell hypotheses are inputs. Python 3, no packages.
"""

from fractions import Fraction as F
from math import factorial
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


def trunc(x, digits=8):
    n = x * 10**digits // 1
    assert n >= 0
    return f"{n//10**digits}.{n%10**digits:0{digits}d}"


def cosh_by_square(y):
    # Upper series at sqrt(y), with a positive geometric remainder.
    assert 0 < y < 1
    return sum(y**j / factorial(2 * j) for j in range(14)) + y**14 / factorial(28) / (
        1 - y / (29 * 30)
    )


def transfer_test(c, g, R=128):
    # Gamma >= c*u/R^2 and J=3*u. Use Q=u/10 and delta -> 0.
    target = F(1, 10)
    y = g * g * target / c
    margin = 1 + (target - c / R**2) / 3 - cosh_by_square(y)
    assert margin > 0
    return dict(stochastic_coefficient=str(c), rate_times_radius=str(g), cosh_slack=trunc(margin, 10))


def example(kind, local, clock_divisor, target, g):
    R = 128
    eta = F(9, 10)
    assert eta * R < R - 1
    p = F(81, 100)
    assert eta**4 * (3 - 2 * eta**2) * eta > p
    U = F(1, R)
    assert 3 * (4 + 6 * U + 4 * U**2 + U**3) < 13
    kk = 2 * (1 - eta) ** 2 / (2 + 3 * (1 - eta) ** 2)
    assert kk == F(2, 203)
    if kind == "heat_bath":
        loss = 2 / (1 - 2 * U**2)
        kk -= 2 * U**2
        K = F(374)
    else:
        loss = F(24)
        K = F(3780)
    assert kk * clock_divisor / 26 > K
    a = F(2 * local, 3)
    h = F(4, 5)
    gamma = 2 * a * h * p * K / (K + 2 * a * h) - a * h * h - loss
    assert gamma > target
    return dict(
        kind=kind,
        local_coefficient=local,
        clock_divisor=clock_divisor,
        reserve_times_R_squared=trunc(gamma),
        **transfer_test(target, g),
    )


def moment(data):
    # Normalized radial integral in the four-ball.
    return sum(F(4 * n, 4 + p) for p, n in data.items())


def geometry():
    assert moment({0: 1}) == 1
    assert moment({0: 1, 2: -1}) == F(1, 3)
    assert moment({0: 1, 2: -2, 4: 1}) == F(1, 6)
    assert moment({2: 4}) == F(8, 3)
    assert moment({2: 1}) / 4 == F(1, 6)
    assert F(1, 2) * moment({2: 4}) / 4 == F(1, 3)
    return dict(mean="1/3", mean_square="1/6", derivative_square="8/(3 R^2)")


def main():
    out = dict(
        geometry=geometry(),
        minimum_radius=128,
        note="Sufficient implications only. No measured or assumed actual local spectral data.",
        rows=[
            example("heat_bath", 6, 10**6, F(".535"), F(".595")),
            example("diffusion", 72, 10**7, F("6.24"), F("2.03")),
            example("diffusion", 144, 10**7, F("34.1"), F("4.70")),
        ],
        older_weighted_heat_bath=transfer_test(F(".52"), F(".586"), 1000),
    )
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
