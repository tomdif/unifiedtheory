"""Independent checks of periodic tree coordinates and free determinants."""
import argparse
from itertools import combinations, product
from math import prod, fsum, pi, sin, sqrt, log, log1p, exp, asinh
import json
import os

import numpy as np


def vertex_after(x, i, lengths):
    y = list(x)
    y[i] = (x[i] + 1) % lengths[i]
    return tuple(y)


def root_word(x):
    return [i for i in range(4) for _ in range(x[i])]


def check_words(lengths):
    L = max(lengths)
    seams = [0]*3
    count = 0
    for x in product(*(range(n) for n in lengths)):
        for i in range(4):
            y = vertex_after(x, i, lengths)
            w = root_word(x) + [i]
            j = len(w)-1
            cost = 0
            while j and w[j-1] > i:
                w[j-1], w[j] = w[j], w[j-1]
                j -= 1
                cost += 1
            if y[i] == 0:
                pos = w.index(i)
                assert w[pos:pos+lengths[i]] == [i]*lengths[i]
                cost += pos*lengths[i]
                w = w[:pos] + w[pos+lengths[i]:]
                assert cost <= 4*L*L
            else:
                assert cost <= 4*L
            assert w == root_word(y)
            count += 1
        for i, j in combinations(range(4), 2):
            seams[int(x[i]+1 == lengths[i])+int(x[j]+1 == lengths[j])] += 1
    assert all(n <= (6, 12, 6)[d]*L**(4-d) for d, n in enumerate(seams))
    return count, seams


def jacobian(lengths):
    vertices = list(product(*(range(n) for n in lengths)))
    v = len(vertices)
    labels = {x: j for j, x in enumerate(vertices)}
    grad = np.zeros((4*v, v))
    tree = []
    for j, x in enumerate(vertices):
        for i in range(4):
            y = vertex_after(x, i, lengths)
            grad[4*j+i, j] = -1
            grad[4*j+i, labels[y]] = 1
            if y[i] and not any(x[i+1:]):
                tree.append(4*j+i)
    assert len(set(tree)) == v-1
    reduced = grad[:, 1:]
    U, _ = np.linalg.qr(reduced, mode="complete")
    restricted = np.delete(U[:, v-1:], tree, axis=0)
    assert restricted.shape == (3*v+1, 3*v+1)
    jac = np.linalg.slogdet(restricted)[1]
    minor = np.linalg.slogdet(reduced.T @ reduced)[1]
    assert abs(2*jac + minor) <= 1.e-8
    assert abs(minor + log(v) - determinant(lengths)) <= 1.e-8


def determinant(lengths):
    return fsum(log(4*sum(sin(pi*i/n)**2 for i, n in zip(k, lengths)))
                for k in product(*(range(n) for n in lengths)) if any(k))


def double_time(n):
    t = (2*n,)*3
    diff = determinant((2*n,)+t)-2*determinant((n,)+t)
    def term(p):
        omega = 2*asinh(sqrt(sum(sin(pi*k/(2*n))**2 for k in p)))
        r = exp(-n*omega)
        return 2*(log1p(r)-log1p(-r))
    separate = log(4/n**2) + fsum(term(p) for p in product(range(2*n), repeat=3)
                                  if any(p))
    assert abs(separate-diff) <= 1.e-8


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    shapes = [(3,)*4, (3, 4, 4, 3), (4,)*4, (4, 8, 8, 8), (6, 12, 12, 12)]
    counts = [check_words(s) for s in shapes]
    for s in shapes[:3]:
        jacobian(s)
    for n in range(3, 10):
        double_time(n)
    print(json.dumps({"root_words": sum(c for c, _ in counts),
                      "faces_by_crossings": [sum(a[j] for _, a in counts)
                                            for j in range(3)],
                      "numerical_jacobians": 3, "numerical_clock_ratios": 7},
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
