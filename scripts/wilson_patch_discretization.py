#!/usr/bin/env python3
"""Exact constants and finite Schur-complement controls for the Wilson patch."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_patch_discretization.json"


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def constants():
    a = Q(36, 256)
    eps = Q(1, 4)
    check(a/(1-a) < eps, "geometric majorant")
    relative = eps + eps**2/(1-eps)
    check(relative == Q(1, 3), "relative perturbation")
    integrand = 2*(1+eps)**2/(1-relative)
    check(integrand < 5, "scalar analytic bound")
    check(2*5/(1-eps) < 14 and 2*(1+eps)/(1-eps) < 4, "quadrature")
    qmax = Q(1, 256)
    check(4*(1-4*qmax)**3 > 1, "inverse root derivative")
    check(2+14*qmax < 3 and 14+3*4*(2+4*qmax) < 64, "denominator correction")
    check(256/(1+256*qmax) >= 64, "resolvent margin")
    check(Q(256*2*4, 2**18) == Q(1, 128), "total loss")
    check(Q(6, 2400) == Q(1, 400), "rounding")
    bound = (Q(202, 100)-Q(1, 128))*Q(199, 200)
    check(bound > 2, "margin")
    return dict(analytic_bound=str(integrand), scaled_lower_bound=str(bound))


def size(L):
    n = 4*L*(L-1)**3
    boundary = 24*L**3+8*L
    check(n+boundary == 4*L*(L+1)**3, "link count")
    p = 18+(L**6-1).bit_length()
    s = (p+2)//2
    check(2**(p-1) < 2**18*L**6 <= 2**p, "degree")
    check(2*s-1 >= p > 2*(s-1)-1, "quadrature order")
    check(Q(202, 100*L**2) <= Q(1, 4*L), "admissibility")
    loss = Q(256*n*(L+1)*L, 2**p)
    check(loss <= Q(1, 128), "sum of active losses")
    return dict(L=L, active=n, exterior=boundary, p=p, s=s, scaled_loss_limit=str(loss))


def eliminate(A, B=None):
    """Exact symmetric elimination, optionally solve A X = B for positive A."""
    n = len(A)
    M = [list(row) for row in A]
    X = [list(row) for row in B] if B is not None else None
    neg = 0
    for k in range(n):
        if M[k][k] == 0 and X is None:
            # A congruence with a coordinate swap preserves inertia.
            r = next((i for i in range(k+1, n) if M[i][i] != 0), None)
            check(r is not None, "control needs a nonzero diagonal pivot")
            M[k], M[r] = M[r], M[k]
            for row in M:
                row[k], row[r] = row[r], row[k]
        pivot = M[k][k]
        check(pivot != 0, "nonsingular pivot")
        neg += int(pivot < 0)
        for i in range(k+1, n):
            coeff = M[i][k]/pivot
            for j in range(k, n):
                M[i][j] -= coeff*M[k][j]
            if X is not None:
                X[i] = [a-coeff*b for a, b in zip(X[i], X[k])]
    if X is None:
        return neg
    check(neg == 0, "positive inverse")
    for i in reversed(range(n)):
        for j in range(len(X[i])):
            X[i][j] = (X[i][j]-sum(M[i][r]*X[r][j] for r in range(i+1, n)))/M[i][i]
    return X


def control(nx, bias, field, z):
    """One variable with nx atoms, two binary spectators. Use weighted Gram forms."""
    states = list(product(range(nx), range(2), range(2)))
    n = len(states)
    mass = [Q((1+x)*(1+field*y+2*t)*(bias if (x % 2 == y == t) else 1))
            for x, y, t in states]
    labels = [2*y+t for x, y, t in states]
    B = [[v*(j == a) for j in range(4)] for v, a in zip(mass, labels)]
    D = [sum(row) for row in zip(*B)]
    H = [[Q(0)]*n for _ in states]
    for c, rate in enumerate((Q(1), Q(4, 5), Q(7, 6))):
        for i, s in enumerate(states):
            same = [j for j, u in enumerate(states) if s[:c]+s[c+1:] == u[:c]+u[c+1:]]
            total = sum(mass[j] for j in same)
            for j in same:
                H[i][j] += rate*mass[i]*((i == j)-mass[j]/total)
    check(all(sum(row) == 0 for row in H), "kernel")
    check(all(H[i][j] == H[j][i] for i in range(n) for j in range(n)), "reversibility")

    def shifted(t, restore=False):
        return [[H[i][j]-(i == j)*t*mass[i]+
                 (mass[i]*mass[j]/D[labels[i]] if restore and labels[i] == labels[j] else 0)
                 for j in range(n)] for i in range(n)]

    def reduced(t, factor):
        X = eliminate(shifted(t, True), B)
        K = [[sum(B[i][a]*X[i][b] for i in range(n))
              for b in range(4)] for a in range(4)]
        check(all(sum(row) == d/(1-t) for row, d in zip(K, D)), "ground eigenvalue")
        return [[(i == j)*D[i]-factor*K[i][j] for j in range(4)] for i in range(4)]

    count = eliminate(shifted(z))
    check(count >= 1 and count == eliminate(reduced(z, Q(1))), "Schur inertia")
    if count == 1:
        delta = z/3
        check(eliminate(reduced(z-delta, 1+delta)) <= 1, "compression after shift")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    cases = [control(*args_) for args_ in product((2, 3), (1, 7, 73, 997), (0, 1, 4),
                                                   [Q(1, 100), Q(1, 8), Q(3, 10), Q(1, 2)])]
    check(min(cases) == 1 and max(cases) > 1, "both sides of threshold")
    out = dict(constants=constants(), sizes=list(map(size, [1000, 1024, 1025, 4096, 10000, 10**8])),
               inertia_cases=len(cases), passed_threshold=cases.count(1),
               failed_threshold=len(cases)-cases.count(1),
               scope="Exact constants and toy conditional systems. No Wilson matrix gap assumed.")
    raw = json.dumps(out, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUTPUT.write_text(raw)
    print(raw, end="")


if __name__ == "__main__":
    main()
