"""Independent finite calculations for the two-layer exponential expansion."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import factorial, prod
import json
import os

import numpy as np


def compare(n, edges, K):
    # Signed integer labels avoid any positivity assumption in the coefficients.
    sites = frozenset(range(n))
    neighbors = {j: frozenset({j}) for j in sites}
    for i,j in edges:
        neighbors[i] |= {j}
        neighbors[j] |= {i}
    u = [(-1)**i*(i+1) for i in sites]
    def multiply(a,b):
        return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(K+1)]
    def near(A):
        return frozenset().union(*(neighbors[i] for i in A))
    def connected(A):
        visited = frozenset({min(A)})
        while True:
            updated = A & near(visited)
            if updated == visited:
                return visited == A
            visited = updated

    @lru_cache(None)
    def recurrence(L):
        if not L:
            return [1]+[0]*K
        i = min(L)
        coeff = recurrence(L-{i}).copy()
        for length in range(1,len(L)+1):
            for rest in combinations(L-{i},length-1):
                A = frozenset((i,)+rest)
                if not connected(A):
                    continue
                part = recurrence(L-near(A))
                for j in A:
                    factor = [Q(u[j]**k,factorial(k)) if k >= 1+(length == 1)
                              else Q(0) for k in range(K+1)]
                    part = multiply(part,factor)
                coeff = [a+b for a,b in zip(coeff,part)]
        return coeff

    expected = []
    for k in range(K+1):
        total = 0
        for labels in product(sites,repeat=k):
            if all(any(b != a and labels[b] in neighbors[labels[a]]
                       for b in range(k)) for a in range(k)):
                total += prod(u[i] for i in labels)
        expected.append(Q(total,factorial(k)))
    assert recurrence(sites) == expected
    assert 2*expected[2] == sum(u[i]*u[j] for i in sites for j in neighbors[i])


def fourier(R,rng):
    n = 8*R
    a = np.zeros(n)
    a[:R] = rng.integers(-12,13,size=R)
    b = np.zeros(n)
    b[-R:] = rng.integers(-12,13,size=R)
    b[:2*R] = rng.integers(-12,13,size=2*R)
    kernel = np.array([int(min(j,n-j) <= R) for j in range(n)])
    actual = sum(int(a[x])*int(b[y]) for x in range(R) for y in range(x-R,x+R+1))
    val = sum(np.fft.fft(kernel)/n*np.fft.fft(a)*np.conj(np.fft.fft(b)))
    assert abs(val-actual) < 1e-8


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    total = 0
    for n in range(1,5):
        pairs = list(combinations(range(n),2))
        for labels in product((0,1), repeat=len(pairs)):
            edges = [e for e,bit in zip(pairs,labels) if bit]
            compare(n,edges,5)
            total += 1
    rng = np.random.default_rng(43)
    for R in range(1,65):
        fourier(R,rng)
    for d in range(1,257):
        x = Q(1,64*d)
        assert 4*x/(1-16*d*x) < Q(1,4*d)
        assert (1-Q(1,4*d))**d >= Q(3,4)
    assert Q(2,80) < Q(26,1000) < Q(27,1000)
    assert -Q(3,2) + 6*Q(190,1000) + Q(3,80) == -Q(3225,10000)
    assert Q(2,80)-Q(26,1000) == -Q(1,1000)
    print(json.dumps({"graphs": total, "exact_coefficients":6*total, "pair_comparisons":total,
                      "one_axis_fourier_checks":64, "deletion_tests":256, "scale_checks":3},
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
