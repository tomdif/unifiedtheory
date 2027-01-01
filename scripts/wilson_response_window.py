#!/usr/bin/env python3
"""Certify the uniform inequalities of WILSON_RESPONSE_WINDOW.md."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
from flint import arb as A, ctx

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_response_window.json"


def check(condition, msg):
    if not condition:
        raise ArithmeticError(msg)


def row(xmin, xmax, lo, hi, signal, budget, purity, cells):
    def y(x):
        return (1+(-x).exp()).log()

    def f(x):
        return 1/(1+x.exp())

    def h(x):
        return y(x)+x*f(x)

    def g(x):
        return 2*y(x/2)-y(x)

    def angle(x):
        return 2*((-g(x)/4).exp()).acos()

    a, b = A(xmin), A(xmax)
    check(angle(b) < A(lo) < A(hi) < angle(a), "angle range")
    check((-g(a)).exp() > A(purity), "target purity")
    check(A(hi)-A(lo) > A(".373")*A(budget), "total budget")
    v, d = A(5001)/5000, A(8)/5000
    step = (b-a)/cells
    for i in range(cells):
        l, u = a+i*step, a+(i+1)*step
        # Monotone endpoint bounds over [l,u] and all eps in (0,1/5000].
        check(3*v**2*(g(l)+h(l-d)) < 8*(f(u/2)-f(l-d)),
              f"intermediate {xmin} cell {i}")
        lower = l*f(v*u/2)+4*y(u)-6*v**2*y(l/2)-4*v**3*h(l-d)
        chi = 2*((g(l)/2).exp()-1).sqrt()
        check(lower > A(".373")*(A(signal)+A(".0002"))*chi, f"angle drop {xmin} cell {i}")
    return dict(x=[xmin, xmax], angle=[lo, hi], threshold=signal,
                extra_angle_margin="0.0002",
                budget=budget, purity=purity, cells=cells)


def finite_controls():
    """Change of offset on nonmonotone piecewise linear angle paths."""
    def clip(v, w):
        return min(w, max(Q(0), v))

    rates = [Q(i, 1000) for i in (373, 310, 366, 370, 340)]
    steps = [Q(1, i) for i in (50, 51, 52, 53, 54)]
    k, c = Q(35, 100), Q(373, 1000)
    w = [k*c*d for d in steps]
    a, left = [Q(0)], [Q(0)]
    for rate, d, width in zip(rates, steps, w):
        a.append(a[-1]+rate*d)
        left.append(left[-1]+width)
    u0, u1 = Q(1, 500), Q(1, 200)
    path = [(Q(0), Q(0)), (Q(1, 200), left[3]), (Q(1, 100), left[1]),
            (Q(3, 200), left[-1])]
    contribution, total = Q(0), Q(0)
    count = 0
    for (s, p), (t, q) in zip(path, path[1:]):
        v = (q-p)/(t-s)
        for i, width in enumerate(w):
            x, y = sorted(s+(z-p)/v for z in left[i:i+2])
            x, y = max(x, s), min(y, t)
            if y <= x:
                continue
            rate = (a[i+1]-a[i])/width

            def val(r):
                return clip(a[i]+rate*(p+v*(r-s)-left[i])-r-u0, u1-u0)

            length = max(0, min(y, a[i+1]-u0)-max(x, a[i]-u1))
            bound = length*max(0, abs(v)-k)/k
            check(val(y)-val(x) <= bound, "clipped offset")
            contribution += val(y)-val(x)
            total += bound
            count += 1
    check(contribution == u1-u0 <= total, "total offset")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    ctx.prec = 160
    rows = [row("9", "13", ".078", ".209", ".35", ".35", ".97", 4000),
            row("10", "11.5", ".113", ".163", ".40", ".134", ".98", 3000),
            row("10.6", "10.8", ".135", ".140", ".41", ".013", ".99", 1000)]
    output = dict(rows=rows, segments=finite_controls(), precision_bits=ctx.prec,
                  scope="Uniform finite scalar bounds and synthetic paths only.")
    raw = json.dumps(output, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
