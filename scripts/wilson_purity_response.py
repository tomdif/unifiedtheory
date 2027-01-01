#!/usr/bin/env python3
"""Interval and rational controls for WILSON_PURITY_RESPONSE.md."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path

from flint import arb as A, ctx


OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_purity_response.json"


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def constants():
    ctx.prec = 192
    x = A(53)/5
    t = x/2
    e = A(1)/5000
    v, d = 1+e, 8*e

    def f(z):
        return 1/(1+z.exp())

    def y(z):
        return (1+(-z).exp()).log()

    def h(z):
        return y(z)+z*f(z)

    g = 2*y(t)-y(x)
    chi = 2*((g/2).exp()-1).sqrt()
    s = x*f(t)-6*y(t)-4*x*f(x)
    s_min = x*f(v*t)+4*y(x)-6*v**2*y(t)-4*v**3*h(x-d)
    xi = 11/(3*A.pi()**2)
    crit = s/(xi*chi)
    enc = {}

    def bracket(name, value, lo, hi):
        check(A(lo) < value < A(hi), name)
        enc[name] = [lo, hi]

    for n, length, lower in ((10, 14, "0.99"), (1000, 31, "0.95"),
                             ("asymptotic", 36, "0.93692")):
        a = A(length)/200
        poly = 1-a**2/2+a**4/24-a**6/720
        check(0 < poly < a.cos() and poly**4 > A(lower), f"purity {n}")
        enc[f"cos4_{length}_over_200_lower"] = lower

    bracket("G", g, "0.0099334387", "0.0099334388")
    bracket("exp_minus_G", (-g).exp(), "0.9901157349", "0.9901157350")
    bracket("chi", chi, "0.1411251069", "0.1411251070")
    bracket("S", s, "0.0217166217", "0.0217166218")
    bracket("S_min", s_min, "0.0216467836", "0.0216467837")
    bracket("S_over_chi", s/chi, "0.1538820571", "0.1538820572")
    bracket("S_min_over_chi", s_min/chi, "0.1533871903", "0.1533871904")
    bracket("xi", xi, "0.3715110066", "0.3715110067")
    bracket("S_over_xi", s/xi, "0.0584548543", "0.0584548544")
    bracket("critical", crit, "0.4142059169", "0.4142059170")
    bracket("critical_squared", crit**2, "0.1715665416", "0.1715665417")

    # Outward enclosures supplied to the finite scalar lemmas.
    check(g < A("0.00994") and f(t) > A("0.00496") and
          f(x-d) < A("0.000025"), "intermediate margin")
    check(h(x-d) < A("0.00028945") and f(v*t) > A("0.00496156")
          and y(x) > A("0.00002491") and y(t) < A("0.00497918"),
          "spatial margin")
    check(3*v**2*(g+h(x-d)) < 8*(f(t)-f(x-d)), "enlargement")
    check(f(t) < A("0.005") and chi < A("0.14113"), "relative margin")
    err = (x*t*A(".005")+6*(v+1)*A(".005") +
           4*(3*v**2*A(".00029")+8*x*A(".000025")))
    check(err < A(".353") and 2*err/s < 33, "reciprocal error")
    check(0 < s_min < s and s*e < g, "band endpoint")
    check(A(".373")*A(".41") < A(".1533") < s_min/chi, "response")
    check(A(".373")*A(".058") < A(".02164") < s_min, "signed response")
    check(A(".0582")*xi < s_min, "nominal signed response")
    cost = (1+v+v**2+v**3)*(g+h(x-d))
    check(cost < A(".04092") and A(".159")*xi < A(".1")-A(".04092"),
          "third period")
    return enc


def spectral():
    """Use symmetric K' in the eigenbasis of K, including repeated levels."""
    count, strict, repeated = 0, 0, 0
    for n, a, b, diag in product((4, 6, 8, 14), (2, 3, 4), (3, 4, 5),
                                 product((-1, 0, 1), repeat=3)):
        z = (Q(1), Q(1, a), Q(1, b))
        off = {(0, 1): Q(-1, 5), (0, 2): Q(1, 7), (1, 2): Q(1, 4)}

        def moments(t):
            total = sum(w**t for w in z)
            return total, sum(w**(t-1)*d for w, d in zip(z, diag))/total

        zn, mu = moments(n)
        z2, nu = moments(2*n)
        z3, _ = moments(3*n)
        c_eq = sum(w**n*(d/w-mu)**2 for w, d in zip(z, diag))/zn
        c = c_eq
        for (i, j), val in off.items():
            term = 2*(z[i]*z[j])**(n//2-1)*val**2/zn
            c += term
            if z[i] == z[j]:
                c_eq += term
        check(0 <= c_eq < c, "equal energies")
        check(z3**2 <= z2**3, "third moment")
        ratio = zn*z3/z2**2-1
        check((mu-nu)**2 <= c_eq*ratio, "projected response")
        check((mu-diag[0])**2 <= (zn-1)*c_eq, "Perron response")
        strict += int((mu-nu)**2 < c_eq*ratio)
        repeated += int(a == b)
        count += 1
    return dict(cases=count, repeated_levels=repeated, strict_projection=strict)


def clipped():
    """Exact clipped integrals for nonmonotone paths with adjacent size bands."""
    widths = [Q(1, i+5) for i in range(12)]
    right, pos = [], Q(0)
    for w in widths:
        pos += w
        right.append(pos)
    path = [Q(0), Q(3, 4), Q(1, 3), pos+1, Q(1, 5), pos, Q(5, 6), pos+2]
    cases = 0
    for cap in range(1, len(widths)+1):
        level = Q(0)
        for start, stop in zip(path, path[1:]):
            # The k-th affine cost minus its threshold is path - right[k].
            lo, hi = sorted((start, stop))
            mesh = sorted({lo, hi} | {v for v in right if lo < v < hi})
            for a, b in zip(mesh, mesh[1:]):
                mid = (a+b)/2
                active = sum(r-w < mid < r
                             for r, w in zip(right[:cap], widths[:cap]))
                check(active <= 1, "disjoint bands")
                level += active*(b-a)*(1 if start < stop else -1)
                cases += 1
            expected = sum(min(w, max(Q(0), stop-r+w))
                           for r, w in zip(right[:cap], widths[:cap]))
            check(level == expected, "signed clipped integral")
            if stop >= right[cap-1]:
                check(level == sum(widths[:cap]), "saturation")
    return dict(bands=len(widths), signed_segments=cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    output = dict(enclosures=constants(), precision_bits=ctx.prec,
                  spectral=spectral(), clipped=clipped(),
                  scope="Finite scalar and matrix checks. No Wilson trajectory samples.")
    raw = json.dumps(output, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
