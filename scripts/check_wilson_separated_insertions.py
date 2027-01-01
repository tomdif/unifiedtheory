"""Finite checks of the interpolation and displacement choices."""
import argparse
from fractions import Fraction as Q
import json
from math import prod
import os
import random


def lagrange(nodes, t):
    return {i: prod(Q(t-j, i-j) for j in nodes if j != i) for i in nodes}


def stencil(q, D):
    I = list(range(1-q, q, 2))
    assert D % 2 == 1 and q % 2 == 0
    a = {}
    for j in range(-(D//2), D//2+1):
        for i, w in lagrange(I, Q(-j, D)).items():
            assert abs(w*i) <= 4
            assert D*i+j not in a
            a[D*i+j] = w/D
    for order in range(q):
        assert sum(w*i**order for i, w in a.items()) == (order == 0)
    harmonic = sum(Q(1, abs(i)) for i in I)
    assert sum(map(abs, a.values())) <= 4*harmonic
    assert sum(x*x for x in a.values()) <= Q(64,D)
    total = sum(abs(a.get(i,0)-a.get(i-1,0)) for i in set(a) | {j+1 for j in a})
    assert total <= 16*harmonic/D


def dist(x, n):
    return min(x % n, (-x) % n)


def split(values, lo, hi):
    data = sorted([lo,hi]+[v for v in values if lo < v < hi])
    x, y = max(zip(data,data[1:]), key=lambda a: a[1]-a[0])
    assert (y-x)*(len(values)+1) >= hi-lo
    return (x+y)//2


def node_set(D, blocked, n, p, q):
    nodes = []
    for x in range(D, 2*D+1, D//(5*q)):
        if all(dist(x+z,n)*100*p >= D for z in blocked):
            nodes.append(x)
        if len(nodes) == q:
            break
    assert len(nodes) == q
    assert sum(abs(w) for w in lagrange(nodes,0).values()) <= 200**q
    return nodes


def test_moves(rng, scale):
    # Include a spatial half-period and marks with nearly equal clock heights.
    V, U, R, n = 10**6, 10**13, 10**20, 10**22
    points = [(0,n,0,0), (0,0,0,R), (-V,0,2*R,0), (U,-U,0,n+1),
              (-2*V,R,R,0), (0,0,R,0), (n//2,0,0,0)]
    for _ in range(5):
        x = [rng.choice([0, 1, -2*V, n, -U, rng.randint(-n,n)]) for _ in range(4)]
        x[rng.randrange(1,4)] = rng.choice([n,-R,R])
        points.append(tuple(x))
    if scale == 1:
        points = [x for x in points if max(dist(y,n) for y in x) >= R]
    p, q = len(points)+1, 12
    outside = [set() for _ in points]
    for j in (1,2,3):
        distances = [dist(x[j],scale*n) for x in points]
        cutoff = split(distances, R//4, R//2)
        heights = [x[0]+x[j] for x in points]
        nodes = node_set(U, [h for h,d in zip(heights,distances) if d > cutoff],n,p,q)
        gap = U//(100*p)
        level = split([dist(h,n) for h,d in zip(heights,distances) if d <= cutoff],
                      gap//4,gap//2)
        for i,(h,d) in enumerate(zip(heights,distances)):
            if d > cutoff or dist(h,n) > level:
                outside[i].add(j)
            for s in nodes:
                value = dist(h+s*(d > cutoff), n)
                assert (value > level) == (j in outside[i])
                assert abs(value-level) > 10*V
    times = [x[0] for x in points]
    for j in (1,2,3):
        blocked = [x for x,J in zip(times,outside) if J and j == max(J)]
        chosen = rng.choice(node_set(V, blocked, n, p, q))
        times = [x+chosen*(j in J) for x,J in zip(times,outside)]
    assert all(dist(x,n)*100*p >= V for x in times)
    return len(points)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    orders = 0
    for q in range(2, 22, 2):
        for D in range(1, 16, 2):
            stencil(q,D)
            orders += q
    rng = random.Random(41)
    count = sum(test_moves(rng,scale) for _ in range(40) for scale in (1,2))
    for a,h,v,u,r in [(26,78,107,161,190), (28,249,280,339,370)]:
        assert min(v-a-h,u-2*a-v,r-a-u) >= 2
    print(json.dumps({"stencils":80, "polynomial_identities":orders, "moving_arrays":80,
                      "final_distances":count, "scale_lists":2}, sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
