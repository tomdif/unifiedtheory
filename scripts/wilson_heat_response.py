#!/usr/bin/env python3
"""Finite controls for WILSON_HEAT_RESPONSE.md."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import comb
from pathlib import Path
from flint import arb as A, ctx

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_heat_response.json"


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def colors():
    """All residue classes needed to check an even torus, including wraps."""
    checked = 0
    for x in product(range(4), repeat=4):
        def move(i):
            return tuple((a+(i == j)) % 4 for j, a in enumerate(x))

        def label(base, axis):
            return axis, sum(base) % 2

        for i in range(4):
            for j in range(i+1, 4):
                face = [(x, i), (move(i), j), (move(j), i), (x, j)]
                check(len({label(y, k) for y, k in face}) == 4, "colors")
                ticks = [2*y[0]+int(k == 0) for y, k in face]
                for u in ticks:
                    for v in ticks:
                        check(min((u-v) % 8, (v-u) % 8) <= 2, "one tick")
                checked += 1
    return checked


def chebyshev(x, d):
    """T_i(2x-1) for i through d."""
    y = 2*x-1
    out = [1, y]
    for _ in range(2, d+1):
        out.append(2*y*out[-1]-out[-2])
    return out[:d+1]


def filters():
    count = 0
    for i in range(41):
        x = Q(i, 40)
        tt = chebyshev(x, 49)
        for t in (1, 4, 9, 20, 36, 49):
            probs = [Q((1 if j == 0 else 2)*comb(2*t, t+j), 4**t)
                     for j in range(t+1)]
            check(sum(probs) == 1 and sum(p*u for p, u in zip(probs, tt)) == x**t,
                  "walk expansion")
            for d in range(0, t+1):
                tail = sum(probs[d+1:])
                value = sum(probs[j]*tt[j] for j in range(d+1))+tail
                check(0 <= x**t <= value <= x**t+2*tail, "positive majorant")
                count += 1
        for k in range(2, 50):
            # sin^2(k theta) from cos(2k theta), x = cos^2 theta.
            f = (1-tt[k])/(2*k*k*(1-x)) if x != 1 else 1
            check(0 <= f <= 1/(1+Q(k*k-1, 3)*(1-x)), "resolvent filter")
            count += 1
    return count


def ring(q, m):
    """Exact spin-ring control. Odd/even conditional resampling preserves linear spins."""
    corr = [(q**i+q**(m-i))/(1+q**m) for i in range(m)]
    d = m//2-2
    a = q/(1+q*q)
    pair = corr[m//2]
    initial = [Q(1)]+[Q(0)]*(m-1)
    vec = initial
    moment = []
    for t in range(3*m+1):
        if t <= d:
            check(sum(v*corr[(i+m//2) % m] for i, v in enumerate(vec)) == pair,
                  "finite propagation")
        moment.append(sum(v*c for v, c in zip(vec, corr)))
        vec = [(vec[i]+a*(vec[i-1]+vec[(i+1) % m]))/2 for i in range(m)]
    check(all(x >= y >= 0 for x, y in zip(moment, moment[1:])), "autocorrelation")
    # Apply every Chebyshev truncation to this observable via its moments.
    polys = [[Q(1)], [Q(-1), Q(2)]]
    for j in range(2, d+1):
        x, y = polys[-1], polys[-2]
        polys.append([4*b-2*c-e for b, c, e in zip([0]+x, x+[0], y+[0, 0])])
    terms = [sum(v*w for v, w in zip(p, moment)) for p in polys]
    for t in range(d+1, 3*m+1):
        weights = [Q((1 if j == 0 else 2)*comb(2*t, t+j), 4**t) for j in range(d+1)]
        tail = 1-sum(weights)
        trial = sum(v*w for v, w in zip(weights, terms))+tail
        check(pair <= trial <= moment[t]+2*tail, "truncated comparison")
    return 3*m-d


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    ctx.prec = 160
    m = 10000
    lag = A((m//2-2)**2)/(12*A(m).log())
    n = int(lag.floor().unique_fmpz())
    check(n < lag < n+1 and Q(9216, m**4) < Q(1, 10**12), "starting lag")
    controls = sum(ring(q, m) for q in (Q(1, 5), Q(1, 2), Q(4, 5), Q(19, 20))
                   for m in (8, 12, 16, 24))
    out = dict(first_size=m, first_lag=n, torus_faces=colors(),
               exact_filters=filters(), spin_ring_truncations=controls,
               scope="Coloring, finite filters and spin-ring controls. No Wilson simulation.")
    raw = json.dumps(out, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
