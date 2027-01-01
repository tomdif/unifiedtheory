"""Exact Bernstein certificates for WILSON_SYM27_STIFFNESS.md.

Run with SymPy installed. All coefficients and principal minors use integers.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
import json
from math import comb, prod
from pathlib import Path

from sympy.polys.domains import ZZ
from sympy.polys.rings import ring


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


I = range(4)
R, *y = ring("y:4", ZZ)


def even(poly):
    """Average over signs and express in the squared variables."""
    return R.from_dict({tuple(t // 2 for t in mon): value
                        for mon, value in poly.items() if all(t % 2 == 0 for t in mon)})


def bernstein(poly, degree):
    """Coefficients on x^i (1-x)^(n-i) without positive binomial factors."""
    deg = (degree,)*4 if isinstance(degree, int) else degree
    check(all(n <= m for n, m in zip(poly.degrees(), deg)), "degree")
    terms = {mon: int(v) for mon, v in poly.items()}
    for i in I:
        new = defaultdict(int)
        for mon, value in terms.items():
            for j in range(mon[i], deg[i] + 1):
                new[mon[:i] + (j,) + mon[i+1:]] += value * comb(deg[i]-mon[i], j-mon[i])
        terms = new
    return terms


def scalar(poly, degree):
    coefs = bernstein(poly, degree)
    check(min(coefs.values()) >= 0, "scalar positivity")
    n = (degree + 1)**4
    return dict(degree=degree, checked=n, zero=n-sum(v != 0 for v in coefs.values()))


def perm(poly, i, j=None):
    order = [i] if j is None else [i, j]
    order.extend(k for k in I if k not in order)
    idx = [order.index(k) for k in I]
    return R.from_dict({tuple(m[k] for k in idx): c for m, c in poly.items()})


def matrix(diag, off, degree):
    """The symmetric matrix has zero row sums. Check all leading-block minors."""
    check(perm(diag, 0, 2) == diag and perm(diag, 0, 3) == diag, "diagonal symmetry")
    check(perm(off, 1, 0) == off, "off diagonal symmetry")
    check(all(off.get((a, b, d, c), 0) == v for (a, b, c, d), v in off.items()),
          "spectator symmetry")
    a, b = bernstein(diag, degree), bernstein(off, degree)
    count = 0
    nonsingular = 0
    for t in combinations_with_replacement(range(degree+1), 4):
        def entry(i, j):
            rest = tuple(t[k] for k in I if k != i and k != j)
            return a[(t[i], *rest)] if i == j else b[(t[i], t[j], *rest)]
        check(all(sum(entry(i, j) for j in I) == 0 for i in I), "row sum")
        h, k, l = [entry(i, i) for i in range(3)]
        x, z, w = entry(0, 1), entry(0, 2), entry(1, 2)
        det = h*k*l + 2*x*z*w - h*w*w - k*z*z - l*x*x
        check(min(h, k, l, h*k-x*x, h*l-z*z, k*l-w*w, det) >= 0, "principal minors")
        nonsingular += int(det > 0)
        count += 1
    check(count == comb(degree+4, 4), "all orbits")
    return dict(degree=degree, matrices=(degree+1)**4, orbits=count,
                rank_three_orbits=nonsingular, minors=7*count)


def run():
    # Initially y denotes cos(p). The product of the other 15 denominators
    # is evaluated at that representative. even() below changes y to cos(p)^2.
    u, w = [1-t for t in y], [1+t for t in y]
    v = [u[i]*w[i] for i in I]
    A = [prod(w[j] for j in I if i != j) for i in I]

    def b(i, j):
        if i == j:
            return R.zero
        a, c = [u[k] for k in I if k not in (i, j)]
        return 12-3*(a+c)+a*c

    def z(i, j):
        return sum(u[k]*b(k, i)*b(k, j) for k in I)

    def W(i, j):
        return 3*(A[i]+A[j])*b(i, j)+z(i, j)

    D = 9*w[0]*A[0]**2+v[0]*z(0, 0)
    F = D+v[0]*(W(1, 2)-W(0, 1)-W(0, 2))
    others = prod(4-sum(t*s for t, s in zip(y, signs))
                  for signs in product((1, -1), repeat=4) if signs != (1,)*4)
    full = others * sum(u)
    check(all(all(a % 2 == 0 for a in mon) for mon in full), "even denominator")
    denom = 2304*even(full)
    p = [1-t for t in y]  # squared variables here
    S = sum(p)
    N = 16*S*even(F*others)
    check(16*N(1, 0, 0, 0) == denom(1, 0, 0, 0) > 0, "sharp lower corner")
    check(9*N(0, 0, 0, 0) == denom(0, 0, 0, 0) > 0, "upper corner")
    cert = {
        "one_step_lower": scalar(16*N-denom, 10),
        "one_step_upper_with_slack": scalar((9-2*S)*denom-9*N, 11),
        "one_step_near_zero": scalar(N-(1-S)*denom, 11),
        "weighted_contraction": scalar(1152-16*even(F), 2),
    }
    check(16*even(F)(1, 1, 1, 1) == 1152, "sharp contraction at zero")

    # Subsolution times a common integer factor. Its constant floor is 1/65536.
    def weight(num, d):
        return 65536*prod((100*d-99*x)*(5*d-2*x) for x in num)+(500*d*d)**4

    fine = others * weight(u, 2)
    target = (2**8)*weight(p, 1)*denom
    diag = 16*even(D*fine)
    off = 16*even(W(0, 1)*fine)

    def H(i, j):
        if i == j:
            return p[i]*(S*perm(diag, i)-target)
        return S*p[i]*p[j]*perm(off, i, j)

    row = sum(H(0, j) for j in I)
    total = sum(perm(row, i) for i in I)

    def projected(i, j):
        return (S**2*H(i, j)-S*(p[j]*perm(row, i)+p[i]*perm(row, j))
                + p[i]*p[j]*total)

    cert["subsolution"] = matrix(projected(0, 0), projected(0, 1), 12)
    # Exterior square on arbitrary face inputs. Each diagonal is represented
    # by 01 and each off-diagonal by either 01,02 or 01,23 up to permutations.
    def entry(i):
        return 9*w[i]*A[i]**2+v[i]*z(i, i)

    X = 16*even(entry(0)*entry(1)-v[0]*v[1]*W(0, 1)**2)
    def envelope(poly):
        deg = tuple(map(int, poly.degrees()))
        coeffs = bernstein(poly, deg)
        return sum(abs(a)*prod(y[i]**j*p[i]**(deg[i]-j) for i, j in enumerate(t))
                   for t, a in coeffs.items())

    Y = [(p[j]+p[k])*envelope(16*even(entry(i)*W(j, k)-v[i]*W(i, j)*W(i, k)))
         for i, j in [(0, 1), (1, 0)] for k in (2, 3)]
    Y.append((p[0]*p[1]+p[2]*p[3])*envelope(16*even(W(0, 2)*W(1, 3)-W(0, 3)*W(1, 2))))
    M = 1152**2
    cert["face_gram"] = scalar(10*(M-X)-2*M*S-5*sum(Y), 2)

    g = Fraction(-1, 12)
    vals = []
    for n in range(6):
        check(g == Fraction(1, 6)-Fraction(1, 4**(n+1)), "axis recurrence")
        vals.append(str(g))
        g = g/4+Fraction(1, 8)
    cert["axis_fourth_order"] = vals
    return cert


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    output = json.dumps(run(), sort_keys=True, indent=2) + "\n"
    if args.write:
        path = Path(__file__).resolve().parents[1] / "data/wilson_sym27_stiffness.json"
        path.write_text(output)
    print(output, end="")

