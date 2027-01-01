"""Exact finite tests for the weak endpoints on opposite Wilson steps."""
import argparse
from fractions import Fraction as Q
from functools import reduce
from itertools import product
import json
from math import prod
import os


def quaternion(u, v):
    a, b, c, d = u
    e, f, g, h = v
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def coefficient_checks():
    # Each integration has degree two. Averaging over four coordinate axes
    # gives the same second moment as normalized area on S^3.
    basis = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    choices = list(product([-1, 1], repeat=4)) + [
        tuple(2*a for a in e) for e in basis]
    answers = set()
    for trial in range(128):
        def field(a, b):
            return [choices[(a*trial+b*i+i*i+trial//(i+1)) % len(choices)]
                    for i in range(4)]
        x, y = field(3, 5), field(7, 11)
        # All inputs have denominator 2. Each rotation has denominator 4.
        table = []
        for p, (r, i, j, k) in zip(x, y):
            table.append([quaternion(quaternion(p, v), (r, -i, -j, -k))
                          for v in basis])
        total = sum(prod(table[k][z[(k+1) % 4]][z[k]] for k in range(4))
                    for z in product(range(4), repeat=4))
        square = Q(total, 4**8)
        w = Q(reduce(quaternion, x)[0], 2**4)
        v = Q(reduce(quaternion, y)[0], 2**4)
        assert 4*square == w*v/16
        answers.add(4*square)
    assert min(answers) < 0 < max(answers) and 0 in answers
    return 128, len(answers)


def twisted_cycles():
    checks = 0
    for n, sign, t in product((4, 6, 8, 10), (-1, 1), (Q(1, 4), Q(2, 3), Q(9, 10))):
        sums = [0]*n
        for z in product((-1, 1), repeat=n):
            edges = zip(z, z[1:]+(sign*z[0],))
            mass = prod(t.denominator+t.numerator*u*v for u, v in edges)
            for d in range(n):
                sums[d] += mass*z[0]*z[d]
        assert sums[0] == 2**n*(t.denominator**n+sign*t.numerator**n)
        for d in range(n//2+1):
            c = Q(sums[d], sums[0])
            assert c == (t**d+sign*t**(n-d))/(1+sign*t**n)
            if t**(n//2) <= Q(1, 2):
                assert abs(c-t**d) <= 4*t**(n//2)
            checks += 1
    return checks


def matchings():
    count = 0
    for n in range(4, 34, 2):
        vertices = set(product(range(n), repeat=2))
        edges = set()
        for axis, parity in product((0, 1), repeat=2):
            used = set()
            for v in vertices:
                if v[axis] % 2 != parity:
                    continue
                w = list(v)
                w[axis] = (w[axis]+1) % n
                w = tuple(w)
                assert not used.intersection((v, w))
                used.update((v, w))
                edges.add(frozenset((v, w)))
            assert used == vertices
            count += 1
        assert len(edges) == 2*n*n
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    q, values = coefficient_checks()
    assert Q(48*2903, 1500000) == Q(32*2903, 1000000)
    assert Q(48*2898, 1500000) == Q(32*2898, 1000000)
    print(json.dumps({"quaternion_squares": q, "distinct_score_coefficients": values,
                      "two_state_cycle_correlations": twisted_cycles(),
                      "perfect_matchings": matchings(), "threshold_identities": 2},
                     indent=2, sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
