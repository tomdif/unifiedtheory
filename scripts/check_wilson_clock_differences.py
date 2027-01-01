"""Finite toy transfers and circular path counts for WILSON_CLOCK_DIFFERENCES.md."""

import argparse
import json
import os
from fractions import Fraction as Q
from itertools import combinations, product
from math import exp, log, prod


def circular_paths():
    checks = events = circles = 0
    for n in range(2, 10):
        for case in range(4):
            gaps = [1+(case*(3*i+5)+i*i*case) % 7 for i in range(n)]
            length = sum(gaps)
            u = [sum(gaps[:i]) for i in range(n)]
            edges = [[Q(0) if i == j else Q(1, min(abs(x-y), length-abs(x-y))**2)
                      for j, y in enumerate(u)] for i, x in enumerate(u)]
            K = max([Q(1)]+[sum(row) for row in edges])
            b = [Q(1+(3*i+case)%4, 8)/K for i in range(n)]
            # Check the larger sum on all walks via its endpoint recurrence.
            walk = b[:]
            for m in range(2, n+1):
                walk = [b[i]*sum(k*v for k, v in zip(edges[i], walk)) for i in range(n)]
                assert sum(walk) <= K**(m-1)*max(b)**(m-2)*sum(x*x for x in b)
                checks += 1
            total = Q(0)
            for m in range(2, n+1):
                for subset in combinations(range(n), m):
                    links = {}
                    for r, i in enumerate(subset):
                        j = max((h for h in subset if h != i), key=lambda h: edges[i][h])
                        assert j in (subset[r-1], subset[(r+1) % m])
                        links[i] = j
                    arcs = {tuple(sorted(a)) for a in links.items()}
                    assert all(1 <= sum(i in pair for pair in arcs) <= 2 for i in subset)
                    weight = prod(b[i]*edges[i][j] for i, j in links.items())
                    if len(arcs) == m:
                        arcs.remove(min(arcs))
                    assert weight <= prod(b[i] for i in subset)*prod(edges[i][j] for i,j in arcs)
                    total += weight
                    events += 1
            assert log(1+float(total)) <= float(2*K*sum(t*t for t in b)) + 1e-14
            circles += 1
    return dict(circles=circles, subsets=events, walk_bounds=checks)


def transfer():
    # Positive symmetric two-state matrix with eigenvalues 1 and rho.
    # A one-site mark reads the spin. Integer gap moments are exact ratios.
    moments = rates = 0
    largest = Q(0)
    for h, num, den, m in product((1, 2), (3, 15, 63), (4, 16, 64), (2, 3, 4, 5)):
        if num >= den:
            continue
        rho = Q(num, den)
        # Short spacings stress the same mixed-difference identities. Use
        # centered shifts, a positive seam gap, and all placements ordered.
        gaps = [h*(5+i%3) for i in range(m)]
        period = sum(gaps)
        z = 1+rho**period
        def moment(shifts):
            if m % 2:
                return Q(0)
            u = sum(gaps[i]+shifts[(i+1)%m]-shifts[i] for i in range(0,m,2))
            return (rho**u+rho**(period-u))/z
        mixed = sum(prod(Q(-1,4) if d else Q(1,2) for d in shifts)*moment(shifts)
                    for shifts in product((-h,0,h), repeat=m))
        identity = moment([0]*m)*((2-rho**h-rho**(-h))/4)**m
        assert mixed == identity
        scale = prod(Q(h, min(gaps[i-1], gaps[i]))**2 for i in range(m))
        assert abs(mixed) <= 2*128**m*scale
        largest = max(largest, abs(mixed))
        moments += 1
        # Enumerate every spin path at the 3m marked sites, integrating
        # the intervening steps by the two-state kernel recurrence.
        if m > 3:
            continue
        steps = [length for gap in gaps for length in (h, h, gap-2*h)]
        trans = [[(1+float(rho**d))/2, (1-float(rho**d))/2] for d in steps]
        for t in (0.001, 0.07, 0.5, 2.0):
            mgf = 0.
            for x in product((-1,1), repeat=len(steps)):
                pr = prod(row[int(x[i] != x[(i+1)%len(steps)])] for i,row in enumerate(trans))
                v = sum((-1)**i*(2*x[3*i+1]-x[3*i]-x[3*i+2])/4 for i in range(m))
                mgf += pr*exp(t*v)/float(z)
            assert -1e-12 <= log(mgf) <= m*t*t+1e-12
            rates += 1
    return dict(mixed_differences=moments, nonzero_example=bool(largest), exponential_checks=rates)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    print(json.dumps({"path_examples": circular_paths(), "two_state": transfer()},
                     indent=2, sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
