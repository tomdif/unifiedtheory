"""Rational checks for periodic repetition of the same Wilson step."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
import os


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def add(a, b):
    return [[x+y for x, y in zip(r, s)] for r, s in zip(a, b)]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def outer(u):
    return [[a*b for b in u] for a in u]


def cycle_checks():
    tests = noncommuting = 0
    for n, m, j in product((2, 3, 4), (2, 3, 4), range(5)):
        # T(g) = uu* + g R.  The ordinary coupling is 4.
        unit = [[int(i == k) for k in range(n)] for i in range(n)]
        open_step = outer(list(range(1, n+1)))
        r = add(unit, outer([1 + (k+1) % 3 for k in range(n)]))
        def step(g):
            return add(open_step, [[g*x for x in row] for row in r])
        t = step(4)
        arc = unit
        for _ in range(m-1):
            arc = multiply(arc, t)
        b, db = multiply(step(j), arc), multiply(r, arc)
        noncommuting += int(multiply(t, step(j)) != multiply(step(j), t))
        cur, deriv = unit, [[0]*n for _ in range(n)]
        s = (4*m)**3
        for l in range(1, 13):
            previous = cur
            cur = multiply(previous, b)
            deriv = add(multiply(deriv, b), multiply(previous, db))
            if l % 2:
                continue
            k = l//2
            z = trace(cur)
            log_deriv = Q(trace(deriv), z)
            mu = Q(trace(multiply(previous, db)), 3*s*z)
            if k == 1:
                z1, d1, mu1 = z, log_deriv, mu
            assert z <= z1**k
            if j == 0:
                assert z == z1**k
            assert d1-log_deriv/k == 48*(2*m)**3*(mu1-mu)
            tests += 1
    assert noncommuting > 0
    return tests, noncommuting


def spectra():
    count = 0
    for other in product(range(7), repeat=4):
        weights = [6, *other]
        x = Q(6, sum(weights))
        for k in (2, 3, 4, 8):
            y = Q(sum(t**k for t in weights), sum(weights)**k)
            assert x**k <= y <= min(x**(k-1), x**k+(1-x)**k)
            count += 1
    return count


def bounds():
    tests = []
    for q, two, four in ((Q(97382, 10**6), Q(18376, 10**7), Q(2903, 1500000)),
                         (Q(972, 10**4), Q(18345, 10**7), Q(2898, 1500000))):
        for k, cap in ((2, two), (4, four)):
            low = sum((-1)**(i-1)*q**i/i for i in range(1, 7))
            x = q**k
            upper = x-x*x/2+x**3/3
            slack = low-upper/k-48*cap
            assert 1/(1+q)**k > Q(1, 2)
            assert slack > Q(3, 10**6)
            tests.append({"k": k, "excess_target": str(q), "allowance": str(cap),
                          "slack_floor_billionths": int(10**9*slack)})
    return tests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    cycles, noncommuting = cycle_checks()
    print(json.dumps({"ring_derivatives": cycles, "noncommuting_settings": noncommuting,
                      "power_sum_checks": spectra(), "thresholds": bounds()},
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
