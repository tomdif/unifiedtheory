"""Directed ball checks for WILSON_WIDE_TRACE and WILSON_HOT_CONSTANT.

The results concern the scalar determinant and the homogeneous quartic
integral. They do not verify the interacting marked-flow assumptions.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import ceil
from pathlib import Path
import json
from flint import acb, arb as A, ctx

ctx.prec = 208
PI = A.pi()
SB = PI**2 / 15
EULER = A.const_euler()
CT0 = A(72).log() - 2 - EULER
OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_wide_trace.json"


@lru_cache(None)
def sphere(n):
    one = [(i * i, 2 if i else 1) for i in range(n + 1)]
    two = Counter()
    for i, a in one:
        for j, b in one:
            two[i + j] += a * b
    three = Counter()
    for i, a in two.items():
        for j, b in one:
            three[i + j] += a * b
    assert sum(three.values()) == (2 * n + 1) ** 3 and three.pop(0) == 1
    return sorted(three.items())


def error(r, n):
    # At max norm m>=n+1, every one of the four sums has tail
    # bounded by 10^6 m^3 exp(-2 pi m/r), incl. 26m^2 points.
    assert 1 <= r <= 4
    m = n + 1
    assert m > r and (A(m + 1) / m) ** 3 * (-2 * PI / r).exp() < A(1) / 2
    return A(0, 2 * 10**6 * m**3 * (-2 * PI * m / r).exp())


def sums(r0):
    n = ceil(17 * r0)
    r = A(r0.numerator) / r0.denominator
    direct = A(0)
    slope = A(0)
    for j, w in sphere(n):
        a = 2 * PI * A(j).sqrt() / r
        q = (-a).exp()
        direct -= 6 * w * (-q).log1p()
        slope += 6 * w * a * q / (1 - q)
    tail = A(0)
    adjust = A(0)
    for j, w in sphere(17):
        h = A(j).sqrt()
        q = (-2 * PI * r * h).exp()
        sq = 4 * q / (1 - q) ** 2
        cm = 2 * q / (1 - q)
        tail += w * (3 * r * sq / (2 * j) + 3 * cm / (2 * PI * j * h))
        adjust += w * 3 * PI * r * r * sq * (1 + cm) / h
    err = error(r, n)
    err2 = error(A(1), 17) * 16
    direct += err
    slope += err
    tail += err2
    adjust += err2
    lam = r * (slope + 6 - 3 * SB * r**3 + adjust)
    const = direct - SB * r**3 + 6 * r.log() + lam / r - tail
    return direct, slope, lam, const


def quartic(q):
    # sigma = 4/3 * sqrt(r^3/b), where q = b/r^3.
    sigma = 4 / (3 * A(q).sqrt())
    d = sigma / 2
    c = (PI / 2).sqrt()
    sq = A(2).sqrt()

    def f(z, analytic):
        den = (z * z + d).sqrt(analytic=analytic)
        return c * (z * z / sq).erf() / (den**3)

    main = acb.integral(f, 0, 4, rel_tol=1e-29, abs_tol=1e-29, eval_limit=50000)
    assert main.imag.contains(0)
    # For R>=4, 0<=1-erf(R^2/sqrt(2))<=exp(-128).
    tail = c / d * (1 - 4 / (16 + d).sqrt())
    result = 4 * (main.real + tail * (1 + A(0, A(-128).exp())))
    rem = result - A(q).log() - CT0
    assert abs(rem) < 13 * d / 2 and result.rad() < A("1e-20")
    return {
        "eight_I_over_pi6": result.str(22),
        "after_log": (result - A(q).log()).str(22),
        "error_after_constant": rem.str(17),
        "scaled_by_sqrt_q": (rem * A(q).sqrt()).str(17),
    }


def main():
    tests = {}
    ref = None
    for r in [Fraction(1), Fraction(4, 3), Fraction(2), Fraction(3), Fraction(4)]:
        T, rT, lam, const = sums(r)
        if not ref:
            ref = (lam, const)
        assert ref[0].overlaps(lam) and ref[1].overlaps(const)
        assert lam.rad() < A("1e-30") and const.rad() < A("1e-30")
        tests[str(r)] = {
            "T": T.str(26),
            "rTprime": rT.str(26),
            "Lambda": lam.str(28),
            "C_T": const.str(28),
        }
    ctx.prec = 144
    values = {str(q): quartic(q) for q in (10**2, 10**4, 10**8, 10**12, 10**16)}
    data = {"shape": tests, "constant": CT0.str(26), "quartic": values}
    OUT.write_text(json.dumps(data, indent=2) + "\n")
    print(tests["1"])
    print(data["constant"], values["10000000000000000"])


if __name__ == "__main__":
    main()
