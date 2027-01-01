"""Exact transfer identities and low-degree sphere examples for WILSON_SEAM_CONTRAST.md."""

import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import log
import os

import numpy as np


def mul(a, b):
    cols = tuple(zip(*b))
    return [[sum(s*t for s, t in zip(row, col)) for col in cols] for row in a]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def seam_test(N, q, v, lam, nodes, weights):
    m = N//2
    # Unit eigenvectors proportional to (1,q) and (-q,1).
    def power(k):
        x = lam**k
        return [[(1+x*q*q)/(1+q*q), (1-x)*q/(1+q*q)],
                [(1-x)*q/(1+q*q), (x+q*q)/(1+q*q)]]
    def F(t):
        return ((1+v*q)**2+lam**(t-1)*(v-q)**2)/(1+q*q)
    def step(t):
        a = [1, v]
        return [[(1-t)*a[i]*a[j]+t*power(1)[i][j] for j in range(2)]
                for i in range(2)]
    def partition(R, g, h):
        return trace(mul(mul(mul(step(g), power(m-1)), step(h)), power(R-m-1)))
    def readings(R):
        f, u, z = (float(x) for x in (F(m)*F(R-m), F(R), 1+lam**R))
        def dlog(g, h):
            return ((1-h)*(u-f)+h*(z-u))/(
                (1-g)*(1-h)*f+(g+h-2*g*h)*u+g*h*z)
        return dlog(nodes, nodes), dlog(nodes, 1.)
    z = 1+lam**N
    p = partition(N, 0, 0)/z
    short_equal, short_mixed = readings(N)
    prior = None
    for L in (N, N+2, 2*N, N*N):
        Z = partition(L, 1, 1)
        assert Z == 1+lam**L
        r = partition(L, 0, 0)/Z
        one = partition(L, 0, 1)/Z
        assert one == F(L)/Z and r == F(m)*F(L-m)/Z
        ratio = r**2/(p*one**2)
        assert ratio == z*(F(L-m)/F(L))**2 and z <= ratio
        assert prior is None or ratio <= prior
        prior = ratio
        C = log(float((1+v*v)*(1+q*q)/(1+v*q)**2))
        assert log(float(ratio/z)) <= 2*C*m/(L-1)+1e-12
        long_equal, long_mixed = readings(L)
        val = 2*weights@(short_equal+long_mixed-2*long_equal)
        assert abs(val-log(float(ratio))) < 1e-11
        if L == N:
            assert ratio == p/one**2
            assert abs(val-2*weights@(short_mixed-short_equal)) < 1e-11


def twist_test(n, rho, start):
    # Probability quadrature at the eight signed unit vectors integrates
    # each variable exactly for these kernels of degree two per site.
    E = [[int(i == j) for j in range(4)] for i in range(4)]
    O = E
    P = [[int(i == j) for j in range(8)] for i in range(8)]
    for k in range(n):
        i, j = (k+start) % 4, (1+2*k % 3+k+start) % 4
        U = [row[:] for row in E]
        U[i], U[j] = U[j], [-x for x in U[i]]
        O = mul(O, U)
        J = [[(1+rho*(-1)**(a//4+b//4)*U[a%4][b%4])/8
              for b in range(8)] for a in range(8)]
        P = mul(P, J)
    assert trace(P) == 1+(rho/4)**n*trace(O)
    assert abs(trace(P)-1) <= 4*(rho/4)**n


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    nodes, weights = np.polynomial.legendre.leggauss(80)
    cases = list(product((4, 8, 12, 16), (Q(1,3), Q(1), Q(2)),
                         (Q(1,2), Q(1), Q(3,2)), (Q(1,4), Q(9,10), Q(99,100))))
    for case in cases:
        seam_test(*case, (1+nodes)/2, weights/2)
    twists = list(product(range(3, 13), (Q(1,5), Q(1,2), Q(1)), range(4)))
    for twist in twists:
        twist_test(*twist)
    for t, bound, budget in [(Q("1.00036306"), Q("1.097382"), Q("0.002903")),
                             (Q("1.00036241"), Q("1.09720"), Q("0.002898"))]:
        assert t**256 <= bound and 32*budget < 256*(1-1/t)
    print(json.dumps({"transfer_models": len(cases), "exact_ratios": 4*len(cases),
                      "integral_comparisons": 5*len(cases),
                      "sphere_polynomial_cycles": len(twists), "rational_thresholds": 2},
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
