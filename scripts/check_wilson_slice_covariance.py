"""Local Eulerian seam supports and entropy splitting in positive matrices."""
import argparse
from collections import Counter
from itertools import product
import json
from math import log
import os

import numpy as np

from check_wilson_fixed_slice_marginals import balance
from check_wilson_slice_mixtures import pair

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def walks(n):
    # Every connected even multigraph is the edge multiset of a closed walk.
    origin = (0, 0, 0)
    steps = [tuple(s*int(i == j) for i in range(3))
             for j in range(3) for s in (-1, 1)]
    kinds, unique = Counter(), set()

    def enumerate_from(x, word):
        if len(word) < n:
            for d in steps:
                y = tuple(a+b for a, b in zip(x, d))
                if sum(abs(a) for a in y) < n-len(word):
                    enumerate_from(y, word+[tuple(sorted((x, y)))])
            return
        assert x == origin
        edges = Counter(word)
        vertices = {v for edge in edges for v in edge}
        rank = len(edges)-len(vertices)+1
        deg = Counter(v for edge in word for v in edge)
        assert all(d % 2 == 0 for d in deg.values())
        unique.add(tuple(sorted(word)))
        if rank == 0:
            kinds["tree"] += 1
        elif n <= 6:
            assert rank == 1
            odd = [e for e, count in edges.items() if count % 2]
            assert len(odd) in (4, 6)
            assert all(c == 2 for c in Counter(v for e in odd for v in e).values())
            assert any(edges[e] == 1 for e in odd)
            kinds[f"one_cycle_{len(odd)}"] += 1
        else:
            kinds[f"rank_{rank}"] += 1

    enumerate_from(origin, [])
    count = {4: 90, 6: 1860, 8: 44730}[n]
    assert sum(kinds.values()) == count
    return dict(length=n, closed_walks=count, rooted_multisets=len(unique), classes=dict(kinds))


def entropy(x):
    return -float(np.sum(x*np.log(x)))


def four_cuts(n, k, seed):
    rng = np.random.default_rng(n*10+seed)
    z = rng.uniform(.5, 1., n)
    R = rng.uniform(.01, .5, (n, n))
    Q = np.outer(z, z)+R@R.T+np.diag(z)
    Q /= np.linalg.eigvalsh(Q)[-1]
    B = np.exp(.7*np.outer(z, z)) + np.diag(.2*z)
    a, N = 2, 6
    A = np.linalg.matrix_power(Q, a)
    q = np.linalg.eigvalsh(Q)
    p = q**N/sum(q**N)
    second = (N*np.log(q))**2@p
    Y = log(np.sum(q**(2*a)))
    mu = np.diag(np.linalg.matrix_power(Q, N))/sum(q**N)
    f, v, _ = balance(A, B, mu, 1)
    g = balance(A, B, mu, k)[0]
    raw = np.einsum("ij,jk,kl,li->ijkl", B, A, B, A)
    P = raw*np.einsum("i,j,k,l->ijkl", v, v, v, v)
    P /= P.sum()

    def value(t):
        return np.sum(t*np.log(raw))+entropy(t)
    assert abs(value(P)-f) < 1.e-9
    assert f >= g-1.e-9
    checks = 0
    for scale in (.001, .02, .2, .8):
        weights = 1-scale*rng.uniform(.3, 1., n)
        flag = np.einsum("i,j,k,l->ijkl", weights, weights, weights, weights)
        delta = np.sum(P*(1-flag))
        good = P*flag/(1-delta)
        bad = P*(1-flag)/delta
        h = entropy(np.array([delta, 1-delta]))
        assert f <= (1-delta)*value(good)+delta*value(bad)+h+1.e-10
        lower = []
        for t in (good, bad):
            nu = t.sum(axis=(1, 2, 3))
            val = balance(A, B, nu, k)[0]
            lower.append(val)
            sigma = t.sum(axis=(0, 3))
            eta = t.sum(axis=(2, 3))
            assert np.max(abs(nu-sigma.sum(axis=0))) < 1.e-10
            factored = np.einsum("jk,li->ijkl", sigma, sigma)
            info = 2*entropy(sigma)-entropy(t)
            mixed = np.sum((eta-np.outer(nu, nu))*np.log(B))
            assert abs(value(t)-value(factored)-2*mixed+info) < 1.e-10
            assert value(factored) <= val+1.e-9
            phi = pair(A, nu)[0]
            assert value(t)-val <= Y-2*phi+1.e-8
        assert g >= (1-delta)*lower[0]+delta*lower[1]-1.e-8
        assert np.max(delta*nu-mu) <= 1.e-10
        cost = (delta*Y+2*a/N*np.sqrt(delta*second)-2*delta*log(delta))
        assert delta*(value(bad)-lower[1]) <= cost+1.e-9
        checks += 1
    return checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    checks = sum(four_cuts(n, k, seed) for n, k, seed in
                 product((2, 3, 4), (2, 4), range(3)))
    print(json.dumps(dict(soft_split_checks=checks, local=[walks(n) for n in (4, 6, 8)],
                          scope="finite diagnostics, no Wilson trace input"),
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse", "FixedSliceMarginals", "JointShiftMoments", "SliceMixtures", "SliceCovariance")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
