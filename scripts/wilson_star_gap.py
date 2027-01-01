#!/usr/bin/env python3
"""Directed Wilson star comparisons for WILSON_STAR_GAP.md. Integer and Arb bounds."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path

from flint import arb as A, ctx
import numpy as np
from wilson_link_diameter import tube, check, ceil_arb

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_star_gap.json"
UNIT = 10**6
SCALE = 2**42
N = 48
R = N+1
K0 = 2*R+1

# Each tuple names a center followed by its leaves, relative to transverse
# index 0 of the source slice. Only checked incidence and disjointness matter.
PLANE = (
    (-27, -33, -29), (-25, -31, -28), (-24, -30, -22), (-20, -26, -23),
    (-15, -21, -14), (-13, -19, -16), (-12, -18, -10, -9), (-11, -17),
    (-2, -8, -4), (-1, -7, -5), (0, -6, 4, 5, 6), (3, -3, 1, 9),
    (10, 8, 16), (11, 7, 17), (12, 14, 15, 18), (13, 19), (21, 22, 27),
    (23, 20, 29), (24, 26, 30), (28, 25, 34), (33, 31, 39), (35, 32, 41))
AXIAL = (
    (-27, -33), (-26, -32, -28), (-25, -31), (-24, -30, -20, -19),
    (-23, -29), (-16, -22), (-15, -21, -14, -13), (-12, -18, -8, -7),
    (-11, -17), (-4, -10, -5), (-3, -9), (0, -6, 2, 3), (4, -2, 1, 10),
    (5, -1, 11), (8, 14), (9, 7, 15), (16, 13, 22), (17, 12, 23),
    (20, 18, 19, 26), (21, 27), (25, 28, 31), (29, 24, 35), (32, 30, 38),
    (33, 39), (34, 40))


def qvector(adj, a, deleted, stars):
    available = set(range(len(adj)))-{deleted}
    q = np.zeros(len(adj), dtype=np.int64)

    def add(center, leaves):
        check(center in available and 1 <= len(leaves) <= 4, "star center")
        check(len(set(leaves)) == len(leaves) and
              set(leaves) <= available.intersection(adj[center]), "leaves")
        check(all(i not in adj[j] for i, j in combinations(leaves, 2)), "induced star")
        available.remove(center)
        available.difference_update(leaves)
        q[center] = len(leaves)

    if stars:
        for c, *leaves in stars:
            add(a+c, [a+i for i in leaves])
    else:
        front = {a}
        seen = {deleted}
        for _ in range(7):
            for c in sorted(front.intersection(available)):
                if c not in available:
                    continue
                space = sorted(available.intersection(adj[c]))
                leaves = next((sub for k in range(4, 0, -1) for sub in combinations(space, k)
                               if all(i not in adj[j] for i, j in combinations(sub, 2))), ())
                if leaves:
                    add(c, leaves)
            seen |= front
            front = {j for i in front for j in adj[i]}-seen
    check(q[a] > 0, "source is a center")
    return q


def templates():
    pos, axis, adj, faces = tube(K0)
    outside = defaultdict(list)
    for i, j, point in faces:
        outside[i, j].append(point)
        outside[j, i].append(point)
    counts = []
    cases = []

    def add(a, l, mult, interior, stars):
        points = outside[a, l]
        check(len(points) == (1 if abs(a-l) == 6 and max(a, l) < 6*K0 else 2),
              "exterior multiplicity")
        counts.append((interior, mult*len(points)))
        cases.append((a, l, mult, interior, points, qvector(adj, a, l, stars)))

    for j in range(K0):
        bulk = 6 <= j < K0-6
        add(6*j, 6*j+2, 24, j == R, PLANE if bulk else ())
        if j < K0-1:
            add(6*j, 6*j+6, 12, j == R, AXIAL if bulk else ())
    add(0, 6*K0, 12, False, ())
    add(6*K0, 0, 12, False, ())
    check(sum(m for _, m in counts) == 2*len(faces), "all directed incidences")
    check(sum(m for interior, m in counts if interior) == 60, "interior increment")
    return pos, axis, np.array(adj, dtype=np.int64), cases


def constants(beta):
    b = Q(beta)
    g = b/4
    check(Q("0.41") <= b <= Q("0.422"), "checked parameter range")
    t = 10*b*b/(8+26*b*b)
    check(t < Q(1, 7), "curvature ratio")
    d = 25*b**4/(12*(8+26*b*b)) * (1 + t/(3*(1-t)))
    c = (g*g-d/4)*UNIT
    cost = c.numerator//c.denominator
    coeff = int(g*UNIT)
    check(0 < cost and coeff == g*UNIT, "fixed point coefficients")
    for q in range(1, 5):
        E = 1/(1-q*d/4)
        center = E*((6-q)*g+5*q*g*g)
        check(max(center, 5*g+g*center, 6*g) < Q(2, 3), "star contraction")
    return coeff, cost


def histograms(beta, graph):
    pos, axis, adj, cases = graph
    coeff, cost = constants(beta)
    check(coeff*7*SCALE+UNIT+4*cost < 2**63, "signed accumulator bound")
    bins = [[Counter(), Counter()] for _ in range(2)]
    for a, l, mult, interior, points, q in cases:
        # N iterations retain paths of lengths 0,...,N-1. Round up at each step.
        denom = UNIT+cost*q
        x = np.zeros(len(pos), dtype=np.int64)
        for _ in range(N):
            rhs = x[adj].sum(axis=1)
            rhs[a] += SCALE
            x = (coeff*rhs+denom-1)//denom
            x[l] = 0
            check(x.min() >= 0 and x.max() <= SCALE, "inductive range")
        for i in np.flatnonzero(x):
            amp = mult*int(x[i])
            for point in points:
                for t in range(4):
                    diff = abs(point[t]-pos[i][t])
                    check(diff <= 2*N, "propagation")
                    bins[int(interior)][int(t != axis[i])][diff] += amp
    return coeff, cost, bins


def rows(info, k, alpha):
    check(k >= K0, "length")
    coeff, cost, bins = info
    g = A(coeff)/UNIT
    h = A(alpha)
    r = 6*g*h.exp()
    check(0 < r < 1, "weighted geometric series")
    tail = g*h.exp()*r**N/(1-r)*(30*k+18)/(7*k+1)
    out = []
    for t in (0, 1):
        hist = bins[0][t]
        middle = bins[1][t]
        weighted = sum((hist[i]+(k-2*R)*middle[i])*(i*h/2).cosh()
                       for i in range(2*N+1))
        out.append(weighted/(2*SCALE*(7*k+1)*(1 if t == 0 else 3)) + tail)
    return out, tail


# coefficient, trace comparison, longer gap, best response used, signed band
CASES = [
    ("0.413",  (100, "0.350"), (320, "0.360"),  (100, "0.350", 350),  "0.325"),
    ("0.4177", (100, "0.300"), (640, "0.314"),  (100, "0.300", 300),  "0.280"),
    ("0.420",  (100, "0.190"), (1024, "0.230"), (256, "0.220", 200),  "0.200"),
    ("0.421",  (120, "0.120"), (1024, "0.170"), (512, "0.165", 140),  "0.138"),
    ("0.4215", (200, "0.095"), (2048, "0.132"), (512, "0.120", 98),   "0.098"),
    ("0.422",  (600, "0.054"), (4096, "0.075"), (1024, "0.065", 37),  "0.034"),
]


def check_case(graph, beta, short, long, response, signed):
    info = histograms(beta, graph)
    k, alpha = short
    w, h, exponent = response
    pipes = [short, long, (w, h)]
    if beta == "0.422":
        pipes.append((512, "0.048"))
    certificates = []
    for length, rate in sorted(set(pipes)):
        values, tail = rows(info, length, rate)
        check(all(0 < v < A("0.99999") for v in values), (beta, length, rate, values))
        ceilings = [ceil_arb(v*10**9) for v in values]
        certificates.append(dict(length=length, rate=rate, temporal_up_1e9=ceilings[0],
                                 spatial_up_1e9=ceilings[1], tail_up_1e12=ceil_arb(tail*10**12)))
    m = A(10000)
    T = m/2
    check(m >= 2*(w+4) and 4/m < A(h)/4, "response sizes and monotonicity")
    check(192*m**4*(-A(h)*(m/4-(w+3)/A(2))).exp() < A("1e-"+str(exponent)), "response")
    eta = 1-Q(signed)/Q(long[1])
    frac = A(eta.numerator)/eta.denominator
    check(0 < eta < 1 and long[0]+3 <= m, "long gap")
    check(4/T < frac*A(alpha)/2, "decreasing trace")
    check(384*A(beta)*frac*T*m**3*(A(alpha)*(k+3)-(frac*T-1)*A(alpha)/2).exp() < 1,
          "signed band")
    check(2*(k+4) <= frac*T-1, "short power")
    return dict(beta=beta, penalty_millionths=info[1], certificates=certificates,
                trace_length=k, gap_length=long[0], gap=long[1], signed=signed,
                fraction=str(eta), response_length=w, response_power=exponent)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    ctx.prec = 160
    graph = templates()
    data = dict(rows=[check_case(graph, *case) for case in CASES],
                iterations=N, template_length=K0, templates=len(graph[-1]),
                scale=SCALE, minimum_signed_size=10000, precision=ctx.prec,
                scope="Integer graph responses and outward-rounded scalar comparisons.")
    raw = json.dumps(data, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
