"""Finite tests for WILSON_SQUARE_OVERLAP.md. These are not Wilson field samples."""

import argparse
import json
import os
from fractions import Fraction as Q
from itertools import product
from math import prod


def signs(n):
    return product((-1, 1), repeat=n)


def conditional_laws():
    # Two interiors. A noisy sign has mean x/2; the interior x given exterior e
    # has mean u*e. Blocks are independent at fixed exterior. The two observations
    # of the same interior have a correlation that survives the projection.
    records = 0
    max_tv_error = Q(0)
    for u, v in product([Q(i, 4) for i in range(-4, 5)], repeat=2):
        for e in (-1, 1):
            p, q = u*e, v*e
            total = tv = Q(0)
            for a, b, c, d in signs(4):
                raw = sum((1+p*x)*(1+q*y)/4
                          * prod((1+Q(s*t, 2))/2 for s, t in zip((a,b,c,d), (x,x,y,y)))
                          for x, y in signs(2))
                pair1 = (1 + (a+b)*p/2 + Q(a*b, 4))/4
                pair2 = (1 + (c+d)*q/2 + Q(c*d, 4))/4
                separate = prod((1+s*t/2)/2 for s, t in zip((a,b,c,d), (p,p,q,q)))
                assert raw == pair1*pair2 > 0
                tv += abs(raw-separate)/2
                total += raw
                records += 1
            assert total == 1
            if u == v == 0:
                assert tv == Q(9, 64)
            max_tv_error = max(max_tv_error, tv)
    assert max_tv_error > 0
    return {"exact_grouped_probabilities": records, "largest_independent_error": str(max_tv_error)}


def random_sign_bound():
    tests = 0
    for n in range(1, 8):
        for x in product(range(3), repeat=n):
            norm = sum(i*i for i in x)
            y = [sum(a*b for a, b in zip(s, x))**2 for s in signs(n)]
            assert sum(y) == len(y)*norm
            assert sum(t*t for t in y) <= 3*len(y)*norm**2
            assert sum(2*t >= norm for t in y)*12 >= len(y)
            tests += 1
    return tests


def costs():
    count = 0
    for a in range(2, 13):
        b = a**8
        width, side = a**3, b**4
        boundary = 1 - Q(side-2*width, side)**3
        assert boundary <= Q(6*width, side) <= Q(6, b**3)
        for v, j in product((2**24, 2**40, 2**56), (3, 17, 101)):
            lam = Q(j, v)
            frozen = (lam**4/b**2)**2 * Q(v, b**3)
            assert frozen == Q(j**8, v**7*b**7)
            assert frozen*b**3 == v*lam**8/b**4
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    print(json.dumps({"two_cells": conditional_laws(), "sign_vectors": random_sign_bound(),
                      "projected_costs": costs()}, indent=2, sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
