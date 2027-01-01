"""Checks for the forest and reflection estimates on small finite spaces."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
import os


def forests(n, radius, k):
    counts = 0
    D = 2*radius+1
    for x in product(range(n), repeat=k):
        def edge(i,j):
            return min((x[i]-x[j]) % n, (x[j]-x[i]) % n) <= radius
        if not all(any(i != j and edge(i,j) for i in range(k)) for j in range(k)):
            continue
        counts += 1
        parents = [-1]*k
        for root in range(k):
            if parents[root] >= 0:
                continue
            parents[root] = root
            queue = [root]
            for i in queue:
                for j in range(k):
                    if parents[j] == -1 and edge(i,j):
                        parents[j] = i
                        queue.append(j)
        roots = sum(i == j for i, j in enumerate(parents))
        assert 2*roots <= k
        assert n**roots*D**(k-roots) <= n**(k//2)*D**(k//2)
    assert counts <= k**k*(n*D)**(k//2)
    return counts


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def mul(A,B):
    return [[sum(u*v for u,v in zip(a,b)) for b in zip(*B)] for a in A]


def power(A,n):
    ans = [[int(i == j) for j in range(len(A))] for i in range(len(A))]
    for _ in range(n):
        ans = mul(ans,A)
    return ans


def skew(N,d,k,T):
    # A one-tick reading is antisymmetric under reversal of its two cuts.
    def psi(x):
        return (1 if x >= 0 else -1)*abs(x)**k
    F = [[0,2,1],[-2,0,3],[-1,-3,0]]
    A = [[T[i][j]*psi(F[i][j]) for j in range(3)] for i in range(3)]
    L = power(T,d-1)
    R = power(T,N-d-1)
    xy = trace(mul(mul(A,L),mul(A,R)))
    x2 = diff2 = xy_direct = 0
    for i,j,l,m in product(range(3),repeat=4):
        w = T[i][j]*L[j][l]*T[l][m]*R[m][i]
        x,y = psi(F[i][j]), psi(F[l][m])
        x2 += w*x*x
        diff2 += w*(x-y)**2
        xy_direct += w*x*y
    assert xy == xy_direct <= 0
    assert diff2 == 2*(x2-xy) >= 2*x2


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    configs = [(n,r,k) for n in (4,5,6) for r in (0,1) for k in (2,4,6)]
    count = sum(forests(*case) for case in configs)
    matrices = [[[3,1,1],[1,4,2],[1,2,5]], [[9,2,3],[2,8,5],[3,5,11]]]
    trials = 0
    for T,N,k in product(matrices,(4,6,8,10),(1,2,3,5,10)):
        for d in range(1,N):
            skew(N,d,k,T)
            trials += 1
    assert 2*28-Q(3,2)*(1000-370) == -889
    assert -889+28+1000-190 == -51 < -40
    assert 27*Q(102,100) < 28
    print(json.dumps({"forest_models": len(configs), "nonisolated_tuples": count,
                      "skew_trace_tests": trials, "exponent_checks": 3},
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
