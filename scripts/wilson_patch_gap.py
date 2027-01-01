#!/usr/bin/env python3
"""Integer certificates for WILSON_PATCH_GAP.md."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import prod
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_patch_gap.json"


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def constants(L):
    """Return B,D,O,A,J_raw in units 1/(4 L^32)."""
    raw = [2*i*(L-i)*(L*L+4*i*(L-i)) for i in range(1, L)]
    n = L-1
    u = [sum(raw[:n-i]) for i in range(3)]
    v = [sum(a*b for a, b in zip(raw, raw[i:])) for i in range(3)]

    def inner(*idx):
        return (prod(v[i] for i in idx)+2*L**15*prod(u[i] for i in idx)
                +L**30*prod(n-i for i in idx))

    t = inner(0, 0, 0, 0)
    a = inner(1, 0, 0, 0)
    b = inner(1, 1, 0, 0)
    c = inner(2, 0, 0, 0)
    B = 4*L**16*u[0]**4+4*L**31*n**4
    D = 2*(t+a)
    O = 2*(a+b)
    A = t+2*a+b
    J = t+c-2*b
    return B, D, O, A, J


def checkrow(start, threshold, cost):
    for factor in (0, 2):
        seq = []
        for L in range(start, start+76):
            B, D, O, A, J = constants(L)
            seq.append((threshold*B-cost*A)*O-L*L*A*(D-O+factor*J))
        for order in range(75):
            check(seq[0] > 0 if order <= 72 else seq[0] == 0, f"forward difference order {order} at {start}")
            seq = [y-x for x, y in zip(seq, seq[1:])]
        check(seq == [0], "degree bound")
    return dict(first_side=start, required=str(threshold), gain=str(cost))


def geometry(L):
    """Compute two representative 4-D link correlations without separability."""
    raw = [2*i*(L-i)*(L*L+4*i*(L-i)) for i in range(L)]
    weights = []
    for axis in (0, 1):
        w = {}
        for x in product(range(1, L), repeat=4):
            v = prod(raw[j] for j in x)+L**15
            y = tuple(a-(i == axis) for i, a in enumerate(x))
            for base in (x, y):
                w[base] = w.get(base, 0)+v
        weights.append(w)
    B, D, O, A, J = constants(L)
    check(2*L**16*sum(weights[0].values()) == B, "B")
    check(2*A == D+O and D > O > 0, "balancing")
    cases = 0
    for axis, w in enumerate(weights):
        corr = {}
        for x, a in weights[0].items():
            for y, b in w.items():
                r = tuple(j-i for i, j in zip(x, y))
                corr[r] = corr.get(r, 0)+a*b
        for r, value in corr.items():
            if axis:
                check(value <= A, "different axes")
                if r[0] in (0, 1) and r[1] in (-1, 0) and not any(r[2:]):
                    check(value == A, "cofacial, perpendicular")
            elif not any(r):
                check(value == D, "diagonal")
            elif sum(map(abs, r)) == 1:
                check(value == (O+J if r[0] else O), "collinear or opposite")
            else:
                check(value <= O, "parallel")
            cases += 1
    return cases


def support():
    """A spatial group may add both neighboring times at its chosen parity."""
    cases = 0
    for start in (0, 1):
        for width in range(8):
            times = set(range(start, start+width+1))
            for k in range(1, 41):
                for parity in (0, 1, 1, 0):
                    times |= {x+y for x in times if x % 2 == parity for y in (-1, 1)}
                    check(min(times) >= start-2*k-1 and max(times) <= start+width+2*k+1,
                          "propagation")
                    cases += 1
    return cases


def sweep():
    """Exact operator-norm bounds for the two incidence matrices."""
    def minors(M, cap):
        a, b, c, d, e, f = [cap*(i == j) - sum(r[i]*r[j] for r in M)
                            for i in range(3) for j in range(i, 3)]
        values = [a, a*d-b*b, a*d*f+2*b*c*e-a*e**2-d*c**2-f*b**2]
        check(min(values) > 0, "positive definite")
        return list(map(str, values))

    face = minors(((1, 1, 1), (0, 1, 1), (0, 0, 1)), Q(81, 16))
    cross = Q(49, 10)
    check(24 <= cross**2 and 18 <= Q(17, 4)**2, "block ceilings")
    block = minors(((9, cross, 2), (0, Q(17, 4), cross), (0, 0, 9)), 144)
    check(face == ["65/16", "2929/256", "1169/4096"], "face values")
    check(block == ["63", "1790649/400", "159051519/10000"], "sweep values")
    for m in range(5, 257):
        key = [(min(j, m-j), j) for j in range(m)]
        later = [[i for i in ((j-1) % m, (j+1) % m) if key[i] > key[j]]
                 for j in range(m)]
        counts = [0]*m
        for row in later:
            for i in row:
                counts[i] += len(row)
        check(max(counts) <= 2, "directed cycle")
    return dict(face_minors=face, sweep_minors=block, cycle_sizes=252)


def integrals():
    f = [0, 2, 6, -16, 8]
    df = [i*z for i, z in enumerate(f) if i]

    def norm(p):
        return sum(Q(x*y, i+j+1) for i, x in enumerate(p) for j, y in enumerate(p))
    I = sum(Q(x, i+1) for i, x in enumerate(f))
    R, S = norm(f), norm(df)
    check((I, R, S) == (Q(3, 5), Q(146, 315), Q(164, 35)), "profile integrals")
    crit = S/(2*R)*(R/I)**4
    check(Q("1.7999801") < crit < Q("1.7999802"), "critical coefficient")
    return dict(first=str(I), second=str(R), gradient=str(S), critical=str(crit))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rows = []
    for n, b, c, rate in ((64, 200, 3, 144), (96, 200, 20, 372), (128, 200, 29, 448),
                          (256, 200, 42, 540), (1000, 200, 52, 600), (2000, 200, 54, 612),
                          (2000, 195, 40, 527), (2000, 190, 25, 416),
                          (4096, 185, 13, 300), (10000, 181, 2, 117)):
        row = checkrow(n, Q(b, 100), Q(c, 100))
        lower = Q(rate, 10000)
        check(lower**2 < Q(c, 100)/(144+Q(c, 100*n*n)), "transfer conversion")
        row["lower_Lg"] = str(lower)
        rows.append(row)
    out = dict(rows=rows, sweep=sweep(), overlap_cases=sum(geometry(n) for n in (4, 5)),
               differences_per_row=152, support_checks=support(), integrals=integrals(),
               scope="Integer coefficient proof. No local Poincare rate assumed as data.")
    raw = json.dumps(out, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
