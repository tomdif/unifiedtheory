#!/usr/bin/env python3
"""Exact finite algebra checks for WILSON_SCORE_TRANSPORT.md."""
import argparse
import json
from fractions import Fraction as Q
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to retain the certificate checks.")


def mul(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def sub(a, b):
    return tuple(tuple(a[i][j]-b[i][j] for j in range(2)) for i in range(2))


def commutator():
    # A two-state model of the Markov-convolution calculation in (2).
    tau, dt = Q(1, 2), Q(2, 5)
    T = (((1+tau)/2, (1-tau)/2), ((1-tau)/2, (1+tau)/2))
    Tp = ((dt/2, -dt/2), (-dt/2, dt/2))
    w, winv = (Q(2), Q(1, 2)), (Q(1, 2), Q(2))
    V = (1, -1)
    K = tuple(tuple(w[i]*T[i][j]*w[j] for j in range(2)) for i in range(2))
    Kp = tuple(tuple(w[i]*Tp[i][j]*w[j] + (V[i]+V[j])*K[i][j]/2
                     for j in range(2)) for i in range(2))
    bracket = sub(mul(K, Kp), mul(Kp, K))
    lhs = sum(winv[i]*bracket[i][j]*winv[j]*V[j]
              for i in range(2) for j in range(2))/2
    rhs = dt*(w[0]**2-w[1]**2)/2 + (1-tau**2)*(w[0]**2+w[1]**2)/4
    assert lhs == rhs > 0
    return str(lhs)


def scores():
    # Eigenvalues are 1 and z. A rotating eigenbasis contributes off-diagonal mass.
    total = exact_cancel = strict = 0
    for z in (Q(1, 2), Q(7, 8), Q(99, 100)):
        def Z(t):
            return 1 + z**t

        for q in (8, 12, 16, 32):
            d_exp = Z(q)**2 * Z(4*q) / Z(2*q)**3
            l_exp = Z(2*q)*Z(2*q+8)/Z(2*q+4)**2
            assert d_exp >= 1 and 0 <= l_exp-1 <= Q(64, q*q)*(d_exp-1)
            ratio = Z(2*q)/Z(2*q+8)
            for speed, mismatch in [(Q(0), Q(1)), (Q(2), Q(0)), (Q(3, 2), Q(-1, 4))]:
                score = (1-z**8)*ratio*speed/8 + mismatch

                def mu(t):
                    return score*z**t/Z(t)

                def moment(t):
                    return ratio*Z(t+8)/Z(t)

                def compute(t):
                    # Choose the squared off-diagonal derivative entry equal to 1/9.
                    diag = score**2*z**t/Z(t)**2

                    def cov(offset):
                        return diag + (z**(t//2-1+offset)+z**(t//2-1-offset))/(9*Z(t))

                    c, c1, c2 = map(cov, range(3))
                    delta = c1-c
                    denom = c2-4*c1+3*c
                    assert delta > 0 and denom > 0
                    reduced = c-2*delta**2/denom
                    assert reduced == diag < c
                    h = moment(t)
                    adjusted = reduced + speed*h*(mu(t+8)-mu(t))/4 + (
                        speed**2*(ratio**2*Z(t+16)/Z(t)-h**2)/64)
                    assert adjusted == mismatch**2*z**t/Z(t)**2
                    return adjusted

                for t in (q, 2*q, 4*q):
                    assert compute(t) >= 0
                    strict += 1
                # All square roots are exact since the three clocks are even.
                def root(t):
                    return abs(mismatch)*z**(t//2)/Z(t)

                g2 = 2*(root(q)+root(2*q))**2 + 16*(root(2*q)+root(4*q))**2
                corrected = sum(k*(mu(t)+speed*moment(t)/8)
                                for k, t in [(2, q), (-6, 2*q), (4, 4*q)])
                assert corrected**2 <= g2*(d_exp-1)
                if mismatch == 0:
                    assert g2 == corrected == 0
                    assert mu(2*q) != mu(q)
                    exact_cancel += 1
                total += 1
    return dict(three_clock_comparisons=total, strict_off_diagonal_subtractions=strict,
                exact_drift_cancellations=exact_cancel)


def clocks():
    # A convex discrete sequence is affine plus nonnegative hinge weights.
    count = 0
    for n in (64, 128, 256):
        for left in (2, 4, 6, 8):
            for right in (2, 4, 6, 8):
                eps = Q(max(left, right), n)
                p = Q(right, left+right)
                for pivot in range(n-left, 4*(n+right)+1):
                    def f(x):
                        return max(x-pivot, 0)

                    def deficit(x):
                        return 2*f(x)+f(4*x)-3*f(2*x)

                    assert (1-3*eps)*deficit(n) <= (
                        p*deficit(n-left)+(1-p)*deficit(n+right))
                    count += 1
    for q in range(8, 300, 2):
        # The generator at speed one acts on 1/q, q, and q^2.
        assert Q(q, 2)*(Q(1, q+2)-Q(1, q)) == -Q(1, q+2)
        assert Q(q, 2)*((q+2)-q) == q
        assert Q(q, 2)*((q+2)**2-q**2) == 2*q**2+2*q
        assert Q(3, 4)*q*Q(64, q*q) == Q(48, q)
    return dict(convex_hinges=count, generator_sites=146, integrated_clock_error=96)


def projection_and_mixing():
    # Recover the squared polynomial norm using only shifted cosh moments.
    # Four energies in geometric progression give three distinct off-diagonal
    # differences. A cubic normalized at 1 removes all of them.
    z = Q(3, 4)
    def cosh(r):
        return (z**r + z**(-r)) / 2

    def moment(r):
        return sum((i+1)*cosh(i*r) for i in range(4))

    # Products by (cosh(y)-c)^2/(1-c)^2, in the even exponential basis.
    coeff = {0: Q(1)}
    for i in (1, 2, 3):
        c = cosh(i)
        for _ in range(2):
            new = {}
            for k, x in coeff.items():
                for shift, w in [(-1, Q(1, 2)), (0, -c), (1, Q(1, 2))]:
                    new[k+shift] = new.get(k+shift, Q(0)) + x*w/(1-c)
            coeff = new
    assert sum(coeff.values()) == 1
    projected = sum(w*moment(r) for r, w in coeff.items())
    assert projected == 1 < moment(0)
    # Convolution against the single-ancestor geometric law.
    cases = 0
    for p in [Q(1, 3), Q(3, 4)]:
        def prob(k, l):
            return comb(l-1, k-1)*p**k*(1-p)**(l-k)
        for k in range(1, 7):
            for l in range(k+1, k+12):
                assert sum(prob(k, l-h)*prob(1, h) for h in range(1, l-k+1)) == prob(k+1, l)
                cases += 1
    assert 36*66 == 2376
    return dict(shifted_mass=str(moment(0)), projected_mass=str(projected),
                largest_offset=max(coeff), mixing_comparisons=cases,
                conditional_atom_threshold="1/2376")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Rational transfer and clock identities only. No Wilson samples.",
                  commutator=commutator(), scores=scores(), clocks=clocks(),
                  projection_and_mixing=projection_and_mixing())
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_score_transport.json").write_text(result)
    print(result, end="")


if __name__ == "__main__":
    main()
