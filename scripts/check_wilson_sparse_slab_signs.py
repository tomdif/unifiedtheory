"""Replay the finite tests in WILSON_SPARSE_SLAB_SIGNS.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
from math import prod
import os

from flint import arb, ctx
from check_wilson_transverse_face_bound import adjoint, mul


def val(x):
    x = F(x)
    return arb(x.numerator)/x.denominator


def zero(x):
    assert x.contains(0) and abs(x) < arb("1e-34"), x


def patterns():
    # In these graphs each vertex has degree <=3, counting repeats.
    # The eight signed quaternion units have Haar moments through degree 3.
    units = [tuple(s*int(i == j) for j in range(4)) for i, s in product(range(4), (-1, 1))]
    assert all(sum(prod(x[i] for i in indices) for x in units)
               == (2 if k == 2 and indices[0] == indices[1] else 0)
               for k in range(1, 4) for indices in product(range(4), repeat=k))
    patterns = ((0, 0, 0, 0), (1, 2, 3, 0), (1, 2, 3, 1),
                (0, 0, 0, 0, 0), (0, 0, 0, 0, 1), (1, 2, 3, 0, 1))
    aggregates = {(w, pattern): {} for w in (1, -1, F(3, 5), F(-5, 13)) for pattern in patterns}
    for a, b, c, d in product(units, repeat=4):
        left = (mul(a, adjoint(b)), mul(b, adjoint(c)), mul(c, adjoint(d)))
        v = mul(d, adjoint(a))
        u = mul(mul(d, (0, 1, 0, 0)), adjoint(a))
        for w, y in ((1, 0), (-1, 0), (F(3, 5), F(4, 5)), (F(-5, 13), F(12, 13))):
            final = tuple(w*i+y*j for i, j in zip(v, u))
            for pattern in patterns:
                values = tuple(edge[i] for edge, i in zip((*left, final, left[0]), pattern))
                table = aggregates[w, pattern]
                table[values] = table.get(values, 0)+1
    laws = {}
    outcomes = 0
    for (w, pattern), table in aggregates.items():
        k = len(pattern)
        law = {}
        for signs in product((-1, 1), repeat=k):
            s = sum(count*prod(2+x*y for x, y in zip(values, signs))
                    for values, count in table.items())
            law[signs] = F(s)/(8**4*4**k)
            assert law[signs] >= F(1, 4**5)
            outcomes += 1
        assert sum(law.values()) == 1
        laws[w, pattern] = law
    affine = responsive = 0
    for w, pattern in product((F(3, 5), F(-5, 13)), patterns):
        for signs, value in laws[w, pattern].items():
            a, b = (laws[t, pattern][signs] for t in (1, -1))
            assert value == ((1+w)*a+(1-w)*b)/2
            affine += 1
            responsive += int(a != b)
    assert 0 < responsive < affine
    return {"site_rotations_per_case": 8**4, "outcome_probabilities": outcomes,
            "affine_identities": affine, "nonconstant_identities": responsive}


def moments():
    # Two different nonuniform Perron vectors. Integrate the four slab ends.
    cases = cells = 0
    for N, q, psi in product((32, 64, 96), (F(2, 3), F(31, 32), F(199, 200)),
                              ((F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)))):
        states = range(2)
        def K(n, a, b):
            x = val(psi[a]*psi[b])
            return x+val(q)**n*(int(a == b)-x)
        def z(n):
            return 1+val(q)**n
        for L, h in product((2*N, N*N), range(1, N//32+1)):
            t, d, m = 2*h, L-N//2, N//2
            g = m-2*t
            f = [K(d, x, x).sqrt() for x in states]
            H = [sum(K(t, y, x)*f[x] for x in states) for y in states]
            norm = sum(x*x for x in H)
            # The gap to z(d) may be too small to resolve at long clocks.
            assert norm-z(d) < arb("1e-45")
            joint = {}
            aux = {}
            short = {}
            for x, y, u, w in product(states, repeat=4):
                a, b = (x, y), (u, w)
                arcs = K(t, x, y)*K(t, u, w)
                joint[a, b] = arcs*K(g, y, u)*K(d, w, x)/z(L)
                aux[a, b] = arcs*f[x]*H[y]*H[u]*f[w]/norm**2
                short[a, b] = arcs*K(g, y, u)*K(m, w, x)/z(N)
                cells += 1
            for law in (joint, aux, short):
                zero(sum(law.values())-1)
            def square(ref):
                return sum(x*x/ref[pair] for pair, x in joint.items())
            zero(square(short)-z(N)*z(2*L-N)/z(L)**2)
            budget = norm**2*z(2*g)/z(L)**2
            assert square(aux)-budget < arb("1e-45")
            rows = list(product(states, repeat=2))
            A = {a: sum(joint[a, b] for b in rows) for a in rows}
            B = {b: sum(joint[a, b] for a in rows) for b in rows}
            moment = sum(r*(r/A[a]/B[b])**(arb(1)/3) for (a, b), r in joint.items())
            assert moment**3 <= square(aux)
            cases += 1
    return {"slab_comparisons": cases, "boundary_cells": cells, "identity_tolerance": "1e-34"}


def fourier():
    # Test the transverse averaging multiplier against the singular nonzero-mode
    # majorant. Aggregate the two remaining frequencies into exact shell counts.
    checks = 0
    for N in (8, 12, 16, 28, 48, 72):
        dist = [min(k, N-k) for k in range(N)]
        s = [(arb.pi()*k/N).sin() for k in range(N//2+1)]
        counts = [0]*len(s)
        for a, b in product(dist, repeat=2):
            counts[max(a, b)] += 1
        assert sum(counts) == N*N
        assert all(counts[k] <= 8*k for k in range(1, len(s)))
        # Sum over v in the proof of (11), including v=0 unless u=0.
        budgets = [sum(counts[k]/s[max(k, r)]**2 for k in range(len(s)) if k or r)
                   for r in range(len(s))]
        harmonic = sum(val(F(1, i)) for i in range(1, len(s)))
        for R in (1, 2, N//4+1, N//2, N-1, N):
            mul2 = [arb(1) if k == 0 else ((arb.pi()*k*R/N).sin()/(R*s[k]))**2
                    for k in dist]
            zero(sum(mul2)**2/N**2-val(F(1, R**2)))
            total = sum(mul2[i]*mul2[j]*budgets[max(dist[i], dist[j])]
                        for i, j in product(range(N), repeat=2))/N**4
            assert total < 2*harmonic*(val(F(1, R**2))+val(F(1, N**2)))
            checks += 1
    return {"singular_multiplier_checks": checks}


def powers():
    tested = 0
    for u, s in product((10**4, 10**8, 10**12), (2, 3, 4, 5)):
        V, j, b = F(u**6), F(u**5*s), F(s**6)
        K = V*(j/V)**4
        R2 = u**2*b
        assert V*(j/V)**6/b**2 == 1/b
        assert R2*K**2/(b**3*V) == F(1, s**4)
        assert s*K/R2 == F(1, s)
        b, R2 = F(s**3), F(u**2)
        assert V*(j/V)**6/b**2 == 1
        assert R2*K**2/(b**3*V) == s*K/(b**2*R2) == F(1, s)
        tested += 1
    return {"parameter_pairs": tested, "new_power_of_N": "5/2",
            "previous_power_of_N": "9/4"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 256
    tests = (patterns, moments, fourier, powers)
    print(json.dumps({f.__name__: f() for f in tests}, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
