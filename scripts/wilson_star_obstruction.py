"""Exact signed SU(2) star witnesses. See WILSON_STAR_OBSTRUCTION.md.

The input consists of integer signs and two integer linear forms. Independent
of Monte Carlo data. Requires SymPy for the small determinant polynomials.
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
import json
from math import comb, factorial, prod
from pathlib import Path

from sympy.polys.domains import ZZ
from sympy.polys.rings import ring


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def inputs(k):
    # Entries above the diagonal in lexicographic order, oriented i -> j.
    if k == 4:
        f = [4, 3, 3, -3, -3, 0]
        return [2]*4, [(0, 1)], f, f
    check(k == 5, "number of groups")
    f = [10, 10, 9, 9, 8, 9, -2, 2, -9, -4]
    return [2, 2, 2, 1, 1], [(0, 2), (0, 3)], f, f[:-1] + [0]


def determinant(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**j * m * determinant(
        [row[:j]+row[j+1:] for row in matrix[1:]])
        for j, m in enumerate(matrix[0]) if m)


def polynomials(k):
    """Numerators over det(I-XA)^4 for radial moment extraction."""
    R, *x = ring(f"x:{k}", ZZ)
    sizes, neg, f, h = inputs(k)
    t = range(k)
    pairs = list(combinations(t, 2))

    def matrix_entry(i, j):
        if i == j:
            return R.one
        if {i, j} == {3, 4}:  # opposite single spokes
            return R.zero
        return x[i] if (min(i, j), max(i, j)) in neg else -x[i]

    M = [[matrix_entry(i, j) for j in t] for i in t]
    d = determinant(M)
    C = [[(-1)**(i+j) * determinant(
        [row[:i]+row[i+1:] for m, row in enumerate(M) if m != j])*x[j]
        for j in t] for i in t]
    for i in t:
        for j in t:
            check(C[i][j] == C[j][i], "symmetric covariance")
            check(sum(M[i][l]*C[l][j] for l in t) == (d*x[i] if i == j else 0),
                  "adjugate")

    def cov(a, b):
        return sum(4*u*v*(C[i][m]*C[j][n]-C[i][n]*C[j][m])
                   for u, (i, j) in zip(a, pairs) for v, (m, n) in zip(b, pairs))

    F = [[0]*k for i in t]
    for (i, j), w in zip(pairs, f):
        F[i][j], F[j][i] = w, -w
    XY = [[sum(C[i][m]*F[j][m] for m in t) for j in t] for i in t]
    YY = [[sum(F[i][m]*XY[m][j] for m in t) for j in t] for i in t]

    def q(i, j):
        return 12*(C[i][j]*YY[i][j]+XY[i][j]*XY[j][i])

    # 432 times the energy, with terms of degree 2 and 4 kept separate.
    energy, short = R.zero, R.zero
    radial = []
    for i, size in enumerate(sizes):
        if size == 2:
            v = 4*C[i][i]*YY[i][i] + 20*XY[i][i]**2
            energy += 27*q(i, i) - 28*(16*C[i][i]*YY[i][i]+8*XY[i][i]**2) + 4*v
            radial.append(-16*v)
            short += 28*16*d*YY[i][i]
    if k == 5:
        energy += 54*(q(3, 3)+q(4, 4)) + 9*(q(3, 3)+q(4, 4)-2*q(3, 4))
    return d, [d*d, cov(f, h), cov(f, f), energy, short]+radial


def catalan(i):
    return comb(2*i, i)//(i+1)


def table(k, N):
    """Return the first N+1 Taylor coefficients, including division by n!."""
    sizes, _, _, _ = inputs(k)
    L = N+2
    check(L < 128, "packed monomials")

    def terms(p):
        return [(sum(x << (8*j) for j, x in enumerate(m)), int(v), sum(m))
                for m, v in p.items() if v]

    d, num = polynomials(k)
    ds = [(i, v, l) for i, v, l in terms(d) if l]
    T = [terms(p) for p in num]
    # A homogeneous term of d^(-4) propagates to higher degrees via Euler's identity.
    u = [{} for _ in range(L+1)]
    u[0][0] = 1
    sums = [[0]*(L+1) for _ in T]
    scale = factorial(L+1)
    W = [[scale//factorial(j+1)*(catalan(j+1) if z == 2 else 1)
          for j in range(L+1)] for z in sizes]
    U = [scale//factorial(j+1)*catalan(j) for j in range(L+1)]
    for n in range(L+1):
        delta = [(off, w*(-n-4*l), u[n+l]) for off, w, l in ds if n+l <= L]
        items = u[n]
        for x, a in items.items():
            if n:
                check(a % n == 0, "integer Green coefficients")
                a //= n
                items[x] = a
            if a:
                for off, w, out in delta:
                    t = x+off
                    out[t] = out.get(t, 0) + w*a

        # For total order n, each group has at most n+2 legs in the
        # integrand (n-2 interactions plus four insertions at most).
        def multi(total, i):
            if i == k-1:
                if total <= (n+2)//2:
                    yield total
                return
            for z in range(min(total, (n+2)//2)+1):
                for y in multi(total-z, i+1):
                    yield z+256*y

        tx = [[(v, u[n-l].get, s) for s, v, l in poly if l <= n] for poly in T]
        for x in multi(n, 0):
            indices = [(x >> (8*j)) & 255 for j in range(k)]
            w = prod(c[z] for c, z in zip(W, indices))
            for r, P in enumerate(tx):
                wr = w
                if r >= 5:
                    z = indices[r-5]
                    wr = w//W[r-5][z]*U[z]
                # A borrow in base 256 forces a digit above the degree bound.
                sums[r][n] += wr*sum(v*get(x-s, 0) for v, get, s in P)
    z, c, v, e, t, *r = [[Q(a, (1 << n)*scale**k) for n, a in enumerate(row)]
                          for row in sums]
    energy = [(a+b+sum(y))/432 for a, b, *y in zip(e[2:], t[1:], *[x[2:] for x in r])]
    check(z[:4] == [1, 0, 3, 0], "partition at Haar")
    return [z[:N+1], c[2:], v[2:], energy]


def budget(k):
    sizes, neg, f, h = inputs(k)
    mult = [sizes[i]*sizes[j] for i, j in combinations(range(k), 2)]
    def cap(a):
        return sum(x*abs(y) for x, y in zip(mult, a))
    return cap(f), cap(h), sum(x*y*y for x, y in zip(mult, h))


def witness(k, n, T, left, right, minimum, maximum):
    l, r, alpha, lam = map(Q, (left, right, minimum, maximum))
    fmax, hmax, h2 = budget(k)
    check(n % 2 == 0 and 0 < l <= r and 24*r < n+1, "Taylor ratio")
    check(T[0][n] > 0, "even moment")
    tail = T[0][n]/(1-24*r/(n+1))
    check(T[2][0] == Q(h2, 4) + (4 if k == 5 else 0), "Haar variance")
    check(T[1][0] == Q(h2, 4), "Haar covariance")
    check(T[3][0] == Q(7*h2, 32) + (4 if k == 5 else 0), "Haar gradient")
    bounds = (1, -fmax*hmax, -fmax**2, Q(fmax**2, 3))
    pol = [p[:n]+[bound*tail] for p, bound in zip(T, bounds)]
    # Exact monomial enclosures on a partition including both endpoints.
    cells = 0
    stack = [(l, r)]
    while stack:
        x, y = stack.pop()
        xl = [x**j for j in range(n+1)]
        yh = [y**j for j in range(n+1)]
        z, c, v, e = [sum(t*(u if (t >= 0) == (i in (1, 2)) else w)
                          for t, u, w in zip(p, xl, yh)) for i, p in enumerate(pol)]
        if (min(z, c, v, e) > 0 and e < (lam or x)*v
                and x**2*c**2 > alpha*alpha*h2*z*e):
            cells += 1
        else:
            check(y-x > Q(1, 10**9), "insufficient witness")
            mid = (x+y)/2
            stack.extend([(mid, y), (x, mid)])
    return dict(interval=[left, right], alpha_lower=minimum, lambda_upper=maximum if lam else "b",
                cells=cells)


def run():
    cases = [
        (5, 34, [("0.55", "0.83", "0", ""), ("0.759", "0.83", "1", ""),
                 ("0.76", "0.76", "1.00466", "0.46693"),
                 ("0.82", "0.82", "1.15201", "0.44722")]),
        (4, 88, [("0.79", "3.56", "1", ""), ("0.82", "0.82", "1.08503", "0.48808"),
                 ("2.5", "2.5", "4.7", "0.44"), ("3.56", "3.56", "6", "")])]
    out = []
    for k, n, rows in cases:
        T = table(k, n)
        record = json.dumps([[str(q) for q in p] for p in T]).encode("ascii")
        checks = [witness(k, n, T, a, b, u, v or "0") for a, b, u, v in rows]
        out.append(dict(groups=k, order=n, witness=inputs(k), caps=budget(k),
                        coefficients_sha256=sha256(record).hexdigest(), checks=checks))
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    s = json.dumps(run(), sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data/wilson_star_obstruction.json").write_text(s)
    print(s, end="")
