"""Finite checks for WILSON_SPARSE_RECORD_COMPARISON.md. No Wilson asymptotics."""

import argparse
import json
import os
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def signed_comparison():
    # A design uses k labelled trials choosing among three features. Repeated
    # positions coalesce. A feature gets one sign per occupied position.
    # The feature Gram matrix is 1. All arithmetic through degree k is exact.
    priors = [
        [(Q(1, 2), (1, -1, 1)), (Q(1, 2), (-1, 1, -1))],
        [(Q(1, 3), (-1, -1, 1)), (Q(2, 3), (1, 1, -1))],
        [(Q(1), (0, 0, 0))],
    ]
    results = []
    for a, b in ((0, 1), (0, 2), (1, 2)):
        sigma = priors[a] + [(-w, x) for w, x in priors[b]]
        sigma = [(w, tuple(Q(y, 2) for y in x)) for w, x in sigma]
        for k in range(1, 5):
            density = gram = Q(0)
            for trial in product(range(3), repeat=k):
                used = sorted(set(trial))
                for sign in product((-1, 1), repeat=len(used)):
                    change = sum(w * prod(1 + s*x[i] for i, s in zip(used, sign))
                                 for w, x in sigma)
                    density += change**2 / (3**k * 2**len(used))
                for bits in product((0, 1), repeat=len(used)):
                    selected = [i for i, flag in zip(used, bits) if flag]
                    moment = sum(w * prod(x[i] for i in selected) for w, x in sigma)
                    gram += moment**2 / 3**k
            upper = Q(0)
            for m in range(k+1):
                tensor = sum(sum(w * prod(x[i] for i in indices) for w, x in sigma)**2
                             for indices in product(range(3), repeat=m))
                two_copy = sum(w*v * sum(u*t for u, t in zip(x, y))**m
                               for w, x in sigma for v, y in sigma)
                assert tensor == two_copy >= 0
                upper += Q(k, 3)**m * two_copy / factorial(m)
            assert density == gram <= upper
            results.append((density, upper))
    assert any(0 < a < b for a, b in results)
    return {"examples": len(results), "last_exact_squared_distance": str(results[-1][0]),
            "last_exact_series_bound": str(results[-1][1])}


def stencils():
    orders = 0
    for k in range(1, 25):
        weights = [(-1 if i % 2 else 1)*comb(2*k, k+i) for i in range(-k, k+1)]
        assert weights[k] == comb(2*k, k)
        assert sum(map(abs, weights))**2 <= 4*k*weights[k]**2
        for m in range(2*k+1):
            value = sum(w*(i-k)**m for i, w in enumerate(weights))
            assert value == (0 if m < 2*k else (-1)**k*factorial(2*k))
            orders += 1
    return orders


def closures():
    checks = 0
    for i, j in product(range(33), repeat=2):
        u, v = Q(i, 32), Q(j, 32)
        assert min(u, 1-u) <= u*(1-v)+v*(1-u)
        checks += 1
    return checks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    print(json.dumps({"signed_gram": signed_comparison(), "stencil_moments": stencils(),
                      "conditional_decisions": closures()}, indent=2, sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
