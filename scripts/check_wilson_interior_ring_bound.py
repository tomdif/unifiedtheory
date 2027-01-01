"""Finite checks of the Wilson interior transfer comparison."""
import argparse
from fractions import Fraction as Q
from itertools import product
from math import log
import json
import os

import numpy as np


def clipping():
    count = 0
    for a, q, r in product(range(1, 10), range(11), (1, 2, 3, 17, 101)):
        y = Q(q, 10)
        for m in (Q(0), Q(1, 2), Q(1)):
            x = m*min(1, r*y**a)
            for t in range(1, 2*a+1):
                assert (x**2)**a <= r**t*(y**t)**a
                count += 1
    return count


def spectral():
    count = comparisons = off = 0
    rng = np.random.default_rng(314159265)
    for n, a in product((2, 5, 9, 23), (1, 2, 4, 7, 11)):
        u = rng.uniform(.1, 1, (n, n))
        ordinary = u @ u.T + 4*np.eye(n)
        values, basis = np.linalg.eigh(ordinary)
        q = (values/values[-1])[::-1]
        ground = basis[:, -1]
        half = (basis * q[::-1]**(a/2)) @ basis.T
        for kind in ("identity", "rank1", "dense", "degenerate"):
            v = rng.uniform(.01, 1, (n, n))
            step = {"identity": np.eye(n), "rank1": np.outer(v[0], v[0]),
                    "dense": v @ v.T, "degenerate": np.diag([1.]*(n-1)+[.3])}[kind]
            off += int(np.linalg.norm(ordinary@step-step@ordinary) > 1.e-8)
            block = half @ step @ half
            z = np.linalg.eigvalsh(block)[::-1].clip(min=0.)
            z /= z[0]
            ratio = max(1., np.linalg.eigvalsh(step)[-1]/(ground@step@ground))
            assert np.max(z - np.minimum(1., ratio*q**a)) < 1.e-9
            p = z*z/(z@z)
            for t in range(1, 2*a+1):
                bound = log(np.sum(q**t))+(t/a)*log(ratio)
                assert log(z@z) <= bound + 1.e-9
                for k in (2, 3, 4, 10):
                    assert -log(np.sum(p**k))/k <= bound + 1.e-9
                    comparisons += 1
            count += 1
    return count, comparisons, off


def tree_factors():
    count = 0
    for n, p, q in product(range(4, 21), range(1, 9), range(1, 9)):
        b, g = Q(1, p), Q(1, q)
        s, m = n**3, n**2
        # Compare exponents, avoiding enormous rational powers.
        assert (2*(s-m)+s-m)-3*s == -3*m
        assert 2*(s-m)-(3*s-(s-m)) == -3*m
        assert (s-m)-s == -m
        if n == 4:
            assert b**(2*(s-m))*g**(s-m) / (b**(3*s)*g**s/b**(s-m)) == b**(-3*m)*g**(-m)
        count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    n, c, nc = spectral()
    print(json.dumps({"rational_power_tests": clipping(), "operator_examples": n,
                      "noncommuting_examples": nc, "numerical_contrast_checks": c,
                      "tree_factor_tests": tree_factors()}, sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
