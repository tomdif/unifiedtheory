#!/usr/bin/env python3
"""Finite row certificates and scalar checks for WILSON_LINK_DIAMETER.md."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

from flint import arb as A, ctx
import numpy as np

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_link_diameter.json"
SCALE = 2**40
CASES = ((120, "0.060"), (256, "0.105"), (512, "0.120"))
BETA = Fraction(413, 1000)
NUM, DEN = (BETA / 4).as_integer_ratio()


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def incidence(k, pos, faces, axes):
    """Independently enumerate faces from all signed pairs at each vertex."""
    labels = {point: i for i, point in enumerate(pos)}
    check(len(labels) == len(pos), "different active links")
    tree = {(2*j+1, 0, 0, 0) for j in range(k-1)}
    all_faces = set()
    for j in range(k):
        for a in range(4):
            for b in range(a+1, 4):
                for sa in (-1, 1):
                    for sb in (-1, 1):
                        center = tuple(2*j*z + sa*x + sb*y
                                       for z, x, y in zip(axes[0], axes[a], axes[b]))
                        all_faces.add(frozenset(tuple(r+t*v for r, v in zip(center, axes[u]))
                                                for u in (a, b) for t in (-1, 1)))
    outside = []
    for face in all_faces:
        legs = sorted(labels[p] for p in face if p in labels)
        check(len(legs) == 2, "two active links")
        outside.extend((*legs, p) for p in face if p not in labels and p not in tree)
    check(sorted(outside) == sorted((min(i, j), max(i, j), x) for i, j, x in faces),
          "face enumeration")


def tube(k):
    """Doubled midpoint coordinates. The tube is in direction 0."""
    axes = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    legs = [(sign, u) for u in range(1, 4) for sign in (-1, 1)]
    directions = [(j, s, u) for j in range(k) for s, u in legs]
    directions += [(0, -1, 0), (k - 1, 1, 0)]
    pos = [tuple(2*j*z + s*d for z, d in zip(axes[0], axes[u]))
           for j, s, u in directions]
    axis = [u for j, s, u in directions]
    n = len(axis)
    connections = [[] for _ in range(n)]
    faces = []

    def add(i, j, outside):
        connections[i].append(j)
        connections[j].append(i)
        for x in outside:
            faces.append((i, j, x))

    for level in range(k):
        row = list(range(6*level, 6*level+6))
        if level == 0:
            row.append(n-2)
        if level == k-1:
            row.append(n-1)
        for a, i in enumerate(row):
            for j in row[a+1:]:
                if axis[i] == axis[j]:
                    continue
                x, y = pos[i], pos[j]
                add(i, j, [tuple(2*h+l-4*level*z for h, l, z in zip(r, s, axes[0]))
                           for r, s in ((x, y), (y, x))])
        if level + 1 < k:
            for i in range(6*level, 6*level+6):
                add(i, i+6, [(2*level+1, *(2*v for v in pos[i][1:]))])
    check(all(len(set(ns)) == len(ns) == 6 for ns in connections), "regularity")
    check(len(faces) == 30*k+18, "exterior count")
    exterior = {x for i, j, x in faces}
    middle = {(2*j+1, 0, 0, 0) for j in range(k-1)}
    check(len(exterior) == len(faces) and not (exterior & (set(pos) | middle)),
          "distinct boundary")
    check(all(sum(t % 2 for t in x) == 1 for x in exterior), "link midpoints")
    incidence(k, pos, faces, axes)
    return pos, axis, connections, faces


def hit_lower(connections):
    """Store the needed entries of subsolutions, supported on small neighborhoods."""
    n = len(connections)
    scale = SCALE
    check(6*NUM*scale < 2**63 and 6*NUM < DEN, "integer range")
    lower = {}
    for start in range(0, n, 144):
        targets = list(range(start, min(start+144, n)))
        nodes = set(targets)
        for _ in range(26):
            nodes.update({j for i in nodes for j in connections[i]})
        local = sorted(nodes)
        index = {i: t for t, i in enumerate(local)}
        dummy = len(local)
        strides = np.array([[index.get(j, dummy) for j in connections[i]]
                            for i in local], dtype=np.int64).T
        h = np.zeros((dummy+1, len(targets)), dtype=np.int64)
        diag = ([index[j] for j in targets], list(range(len(targets))))
        h[diag] = scale

        def step(mat):
            check(mat.min() >= 0 and mat.max() <= scale, "input bounds")
            result = np.zeros_like(mat)
            for rows in strides:
                result[:-1] += mat[rows]
            result *= NUM
            result //= DEN
            result[diag] = scale
            return result

        for _ in range(26):
            h = step(h)
        check((h <= step(h)).all() and not h[dummy].any(), "hitting subsolution")
        for col, j in enumerate(targets):
            for i in connections[j]:
                lower[i, j] = int(h[index[i], col])
    return lower


def ceil_arb(x):
    return int(x.upper().ceil().unique_fmpz())


def upper_solution(connections, source, upper):
    """Check the supersolution using arbitrary-precision integers."""
    def step(u):
        return [v+(NUM*sum(u[j] for j in adj)+DEN-1)//DEN
                for v, adj in zip(source, connections)]

    check(all(y <= x for x, y in zip(upper, step(upper))), "initial supersolution")
    for _ in range(70):
        upper = step(upper)
    check(all(y <= x for x, y in zip(upper, step(upper))), "Green supersolution")
    return upper


def rows(K, rate):
    pos, axis, adj, faces = tube(K)
    lower = hit_lower(adj)
    alpha = A(rate)
    g = A(NUM)/DEN
    expon = {p: (alpha*p/2).exp() for p in range(-2*K-2, 2*K+3)}
    bounds = []
    for sign in (-1, 1):
        spatial, temporal = A(0), A(0)
        for tau in range(4):
            # A common origin shift cancels in each weight ratio.
            shift = 2*K if tau == 0 and sign == -1 else 0
            source = [A(0) for _ in pos]
            for i, j, x in faces:
                amp = g/2 * expon[shift+sign*x[tau]]
                source[i] += amp*(SCALE-int(lower[j, i]))
                source[j] += amp*(SCALE-int(lower[i, j]))
            initial = [ceil_arb(4*SCALE*expon[shift+sign*p[tau]]) for p in pos]
            upper = upper_solution(adj, [ceil_arb(x) for x in source], initial)
            for p, u, val in zip(pos, axis, upper):
                term = expon[-shift-sign*p[tau]]*val/SCALE
                if u == tau:
                    temporal += term
                else:
                    spatial += term
        temporal /= 7*K+1
        spatial /= 3*(7*K+1)
        check(temporal < A("0.99999") and spatial < A("0.99999"), "strict contraction")
        bounds.append(dict(sign=sign, spatial_ceil_1e9=ceil_arb(spatial*10**9),
                           temporal_ceil_1e9=ceil_arb(temporal*10**9)))
    return dict(tube_length=K, gap=rate, active_legs=len(pos), exterior_links=len(faces),
                block_links=7*K+1, rows=bounds, integer_scale=SCALE)


def consequences():
    b = A(BETA.numerator)/BETA.denominator
    m = A(10000)
    T = m/2
    rates = dict(CASES)
    for k, exponent in ((120, 45), (256, 89), (512, 98)):
        alpha = A(rates[k])
        check(4/m < alpha/4, "decreasing response")
        check(192*m**4*(-alpha*(m/4-(k+3)/A(2))).exp() < A("1e-"+str(exponent)), "response")
    bands = []
    for small, large, rate in ((120, 120, "0.041"), (256, 512, "0.089")):
        alpha = A(rates[small])
        eta = 1-Fraction(rate)/Fraction(rates[large])
        frac = A(eta.numerator)/eta.denominator
        check(4/T < frac*alpha/2, "decreasing trace")
        check(384*b*frac*T*m**3*(alpha*(small+3)-(frac*T-1)*alpha/2).exp() < 1,
              "signed band")
        check(2*(small+4) <= frac*T-1, "power sizes")
        bands.append(dict(trace_tube=small, gap_tube=large, rate=rate, eta=str(eta)))
    return dict(beta=str(BETA), signed_bands=bands, response_upper="1e-98",
                minimum_size=10000)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    ctx.prec = 160
    record = dict(precision_bits=ctx.prec, certificates=[rows(k, rate) for k, rate in CASES], bounds=consequences(),
                  scope="Integer subsolutions, supersolutions and Arb bounds. No Monte Carlo.")
    body = json.dumps(record, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(body)
    print(body, end="")


if __name__ == "__main__":
    main()
