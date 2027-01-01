"""Exact scalar checks and discrete spectral controls for WILSON_ASPECT_PRESSURE.md."""
import argparse
from fractions import Fraction as Q
import json
from math import exp, fsum, isclose, log, log1p, pi, prod
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_aspect_pressure.json"


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def coefficient(a):
    return a * (3 - 3*a*a + a**4) / (1 - a*a)**3


def scalar():
    count = 0
    previous = Q(0)
    for tick in range(129):
        a = Q(tick, 256)
        k = coefficient(a)
        q = 1 - a*a
        require(previous <= k <= Q(148, 27)*a <= 6*a, "coefficient bound")
        require(k == a * sum(1/q**j for j in range(1, 4)), "reciprocal identity")
        previous = k
        # Extremizer of the scalar inequalities, with C = 1.
        c, h = 1 - q**3, a*q**3
        require(k*h == c, "sharp scalar example")
        for y in (Q(1), Q(17, 16), Q(3, 2), Q(2), Q(17)):
            delta = (a/y)**2
            face = Q(0)
            for j in range(1, 4):
                new = 1 - (1-delta)**j
                require(new - face == delta*(1-face), "three directional excesses")
                face = new
            require(y**4 * face <= 3*y*y*a*h/q**3, "multiple of the side")
            for errors in ((Q(0),)*3, (Q(1, 7), Q(2, 13), Q(1, 12))):
                current = Q(0)
                for err in errors:
                    current += delta*(1-current) + err
                require(current == face + sum(e*(1-delta)**(2-i)
                                              for i, e in enumerate(errors)), "error transport")
                count += 1
    require(coefficient(Q(1, 2)) == Q(74, 27), "half aspect")
    return {"aspect_grid": 129, "three_step_trials": count,
            "coefficient_at_half": "74/27", "dyadic": mixed_boxes()}


def mixed_boxes():
    # Costs are in units of the smaller side to the fourth power.
    for m in range(1, 17):
        x = Q(1, 4**m)
        corners = []
        for k in range(4):
            sides = [1]*(3-k) + [2]*k
            cost = Q(0)
            while sides:
                t = sides.pop(0)
                scale = t * 2**m if not sides else min(sides)
                cost += Q(1, (scale*t)**2)
            corners.append(2**k * cost)
        require(corners == [2+x, Q(5, 2)+x/8, Q(5, 4)+x/4, 1+x/2], "corner costs")
        factor = sum(corners)/4
        require(factor == Q(27, 16) + 15*x/32, "integrated cost")
        if m == 1:
            require(factor*Q(32, 77) == Q(3, 4), "one doubling")
    require(Q(27, 16)*Q(4, 9) == Q(3, 4), "vanishing aspect")
    return {"corners_tested": 64, "general_threshold": "32/77", "vanishing_aspect": "4/9"}


def log_b(t):
    # B(t) = B(1/t). The argument used in the series is at least one.
    t = max(t, 1/t)
    theta = log1p(2 * fsum(exp(-pi*t*i*i) for i in range(1, 13)))
    return pi*t/12 + theta - fsum(log1p(-exp(-2*pi*t*i)) for i in range(1, 13))


def direct_sum(logs):
    m = max(logs)
    return m + log(fsum(exp(x-m) for x in logs))


def orientations():
    count = 0
    for beta in (1/2, 1/8, 1/32, 1/256):
        for shape in ((1, 1, 1, 1), (1/7, 1, 2, 5), (3/17, 5/3, 7/2, 11/4)):
            volume = prod(shape)
            values = [log_b(beta*x*x/volume) for x in shape]
            ref = direct_sum([fsum(values)-u for u in values])
            for i, t in enumerate(shape):
                space = shape[:i] + shape[i+1:]
                v = prod(space)
                rates = [beta/v] + [v/(beta*x*x) for x in space]
                readings = [fsum(log_b(t*r) for j, r in enumerate(rates) if j != m)
                            for m in range(4)]
                require(isclose(ref, direct_sum(readings), rel_tol=1e-12), "axis exchange")
                count += 1
    return count


def control(a):
    rows = []
    limit = 3/(1-a*a)
    for d in (4, 32, 256, 4096, 65536):
        beta = 1/d
        c = pi/(4*beta)
        space = log_b(a/beta)
        time = log_b(a*beta)
        h = direct_sum([3*space] + [2*space + time]*3) - a*c
        require(0 < c <= coefficient(a)*h, "discrete comparison")
        rows.append({"inverse_beta": d, "ratio": round(c/(a*h), 10)})
    require(3 < rows[-1]["ratio"] < limit and
            abs(rows[-1]["ratio"] - limit) < 0.0003, "small beta asymptotics")
    return {"aspect": a, "limit": round(limit, 10),
            "upper_factor": round(coefficient(a)/a, 10), "control": rows}


def record():
    return {"scope": "Scalar arithmetic and rectangular spectral examples only",
            "exact": scalar(), "orientations": orientations(),
            "examples": [control(a) for a in (1/2, 1/4, 1/8, 1/16, 1/32)]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    out = json.dumps(record(), indent=2, sort_keys=True, allow_nan=False) + "\n"
    if parser.parse_args().write:
        OUTPUT.write_text(out)
    print(out, end="")
