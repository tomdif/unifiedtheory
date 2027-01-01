"""Finite checks of the integrated mean comparison and the two-state obstruction."""
import argparse
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import json
import os


def families(widths):
    # Integer heights on a common partition. For each reference, group
    # alternatives by the oscillation of their cumulative difference.
    n = len(widths)
    paths = list(combinations_with_replacement(range(6), n))
    groups = cases = 0
    for f in paths:
        budget = {}
        for u in paths:
            q = lo = hi = 0
            for x, y, h in zip(f, u, widths):
                q += (x-y)*h
                lo, hi = min(lo, q), max(hi, q)
            budget.setdefault(hi-lo, []).append(u)
            cases += 1
        upper, lower = list(f), list(f)
        for a, members in sorted(budget.items()):
            for u in members:
                for i, v in enumerate(u):
                    upper[i] = max(upper[i], v)
                    lower[i] = min(lower[i], v)
            assert sum(h*max(x-z, y-x)**2 for x, z, y, h in zip(f, lower, upper, widths)) <= 4*a*5
            assert sum(h*(y-x)**2 for x, y, h in zip(f, upper, widths)) <= 2*a*5
            assert sum(h*(x-z)**2 for x, z, h in zip(f, lower, widths)) <= 2*a*5
            # At each integer height, sum the costs of the crossing points.
            for t in range(6):
                assert sum(h*(t-x) for x, y, h in zip(f, upper, widths) if x < t <= y) <= a
                assert sum(h*(x-t) for x, z, h in zip(f, lower, widths) if z <= t < x) <= a
            groups += 1
    return cases, groups


def two_state():
    # At g = log w, all spectral factors are rational.
    count = 0
    for w in range(1, 200):
        v = (Q(w)+Q(1, w))/2
        diagonal = (v*v+1)/2
        assert (diagonal-v)/(diagonal+v) == Q(w-1, w+1)**4
        count += 1
    x = Q(24, 25)**8/3
    y = Q(2, 3)**8/2
    lower = x-x*x/2-x**4/4-y
    assert 32*Q(2903, 10**6) < Q(19, 100) < lower
    return count, int(10**9*lower)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    counts = [families(h) for h in ((1, 1, 1, 1, 1), (1, 2, 1, 3, 4))]
    spectra, bound = two_state()
    print(json.dumps({"path_pairs": sum(t[0] for t in counts),
                      "family_checks": sum(t[1] for t in counts),
                      "rational_two_state_ratios": spectra,
                      "model_lower_bound_billionths": bound}, sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
