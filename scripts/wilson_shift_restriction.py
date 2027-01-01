"""Exact arithmetic checks for WILSON_SHIFT_RESTRICTION.md."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_shift_restriction.json"


def require(value, context):
    if not value:
        raise ArithmeticError(context)


def geometry():
    checked = 0
    for k in range(2, 130, 2):
        for m in range(1, k):
            w = 1-Q(2*m, k)
            z = (1+w)/(1-w)
            # X=1. New coordinates below have their common sqrt(2)
            # denominator stripped off, so the determinant doubles.
            t, x = z+1, z-1
            long = (k-m*t, -k-m*x)
            require(long == (0, -k*(1+w)), "period subtraction")
            require(t*w == x and -t*long[1] == 2*k*z, "volume")
            require(-long[1]/(k*t) == (1-w*w)/2, "log units")
            require((1-w)/(1+w) == 1/z, "clock exchange")
            require(k/(1+1/z) == k-m, "reverse divisibility")
            checked += 1
    return checked


def slit():
    r, e = Q(1, 4), Q(1, 25)
    # asinh(a)>log(2a). Lower-bound the log by the positive
    # series 2*atanh((2a-1)/(2a+1)), without a floating-point log.
    x = (2*r/e-1)/(2*r/e+1)
    lo = 2*sum(x**j/j for j in range(1, 80, 2))
    require(0 < x < 1 and lo > Q(252, 100), "log bound")
    root = Q(1013, 1000)
    require(root**2 > 1+(e/r)**2, "square root")
    numerator = Q(252, 100)-Q(1, 2)-e/r
    delta = 4*e/Q(22, 7)*(numerator/((1+r)*root)-2*r/(1-r*r))
    require(numerator > 0 and delta > Q(1, 22), "strict frame loss")
    return str(delta)


def budget():
    r = Q(1, 2)
    require(2*(1+r*r)/(1-r*r) < 4, "outer arc")
    require(16/r/(1-(Q(1, 4)/r)**2) < 50, "weighted loss")
    require(Q(9, 2)/Q(1, 4)*10+1 < 200, "return slope")
    require(Q(1, 2)/Q(5, 4)**2/400 >= Q(1, 1300), "short interval")
    require(Q(1, 2)/Q(5, 4)**2/4 >= Q(1, 13), "long interval")
    require(2**2 < 5 < 2**3, "dyadic overlap")
    require(Q(24, 31) < 1 and Q(24, 7) < 4, "unclipping")
    total = 3*50
    slope = 13*total
    require(Q(slope*slope, 1300) >= total, "slope cap")
    bound = 13*slope*total+16*(8**2+16**2)
    require(bound < 4_000_000, "dyadic square sum")
    return bound


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = {"matched_angles": geometry(), "strict_deficit_lower_bound": slit(),
              "dyadic_sum_upper_bound": budget(),
              "scope": "Rational geometry and bounds only. No Wilson data."}
    text = json.dumps(record, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUTPUT.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
