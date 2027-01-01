"""Finite arithmetic and finite-channel tests for WILSON_BOUNDARY_RECORD_GAIN.md.

No numerical inference about a Wilson law or its continuum limit.
"""

import argparse
import json
import os
from fractions import Fraction as Q
from itertools import product
from math import comb, exp, factorial, log, prod


def odd_nodes():
    moments = weights = 0
    for k in range(1, 33):
        nodes = tuple(range(1-2*k, 2*k, 2))
        w = {i: prod(Q(-j, i-j) for j in nodes if j != i) for i in nodes}
        numerator = prod(range(1, 2*k, 2))**2
        for i in nodes:
            s = (abs(i)+1)//2
            denominator = abs(i)*2**(2*k-1)*factorial(k-s)*factorial(k+s-1)
            assert abs(w[i]) == Q(numerator, denominator) <= Q(2, abs(i))
            weights += 1
        assert abs(w[1]) == 2*k*Q(comb(2*k,k), 4**k)**2
        for m in range(2*k):
            assert sum(w[i]*i**m for i in nodes) == int(m == 0)
            moments += 1
    return {"weights": weights, "cancellations_including_constants": moments}


def information():
    # Two interior signs and one exterior with a finite rounded label.
    # Linear source bound log E exp(t.X) <= ||t||^2 from Hoeffding, using
    # central symmetry and |t.X| <= sqrt(2)||t||. Test t=E[X|Y]/2.
    checks = 0
    for coupling, internal, bins in product((0.5, 1, 2, 4), (-0.7, 0., 0.7), (2, 4, 8)):
        xs = tuple(product((-1, 1), repeat=2))
        ys = tuple(range(16))
        label = {y: y*bins//16 for y in ys}
        unnormalized = {(x, y): exp(internal*x[0]*x[1] + coupling*(2*y-15)/16
                                    * (x[0]-x[1]/2)) for x in xs for y in ys}
        mass = sum(unnormalized.values())
        joint = {key: val/mass for key, val in unnormalized.items()}
        px = {x: sum(joint[x,y] for y in ys) for x in xs}
        py = {y: sum(joint[x,y] for x in xs) for y in ys}
        pz = {z: sum(py[y] for y in ys if label[y] == z) for z in range(bins)}
        given = {(x,z): sum(joint[x,y] for y in ys if label[y] == z)/pz[z]
                 for z in pz for x in xs}
        entropy_z = -sum(p*log(p) for p in pz.values())
        mi = sum(p*log(p/(px[x]*py[y])) for (x,y),p in joint.items())
        coarse = sum(pz[z]*p*log(p/px[x]) for (x,z),p in given.items())
        residual = sum(p*log(p/(py[y]*given[x,label[y]]))
                       for (x,y),p in joint.items())
        assert abs(mi-coarse-residual) < 1e-12
        # Same-bin exterior displacement <= 2/bins. Normalization doubles
        # the pointwise log likelihood oscillation bound.
        assert residual <= 6*coupling/bins + 1e-12
        assert mi <= entropy_z + residual + 1e-12
        prediction = 0.
        for y in ys:
            g = [sum(x[i]*joint[x,y] for x in xs)/py[y] for i in range(2)]
            source = log(sum(px[x]*exp(sum(t*r/2 for t,r in zip(g, x))) for x in xs))
            assert source <= sum(t*t for t in g)/4 + 1e-12
            prediction += py[y]*sum(t*t for t in g)
        assert prediction <= 4*mi + 1e-12
        checks += 1
    return checks


def time_shift():
    tests = 0
    for side in range(4, 44):
        # Different nonnegative layer costs for three priors, same shift.
        costs = [[(i*(i+2*k)+3*k) % 19 for i in range(4*side)] for k in range(3)]
        days = range(0, side//2)
        charges = [[sum(row[2*side+t-u] for t in days) for row in costs]
                   for u in range(side)]
        assert sum(map(sum, charges)) <= len(days)*sum(map(sum, costs))
        best = min(charges, key=sum)
        assert all(side*x <= len(days)*sum(map(sum, costs)) for x in best)
        tests += 1
    return tests


def powers():
    ell, lam, k, r, six = Q(1,18), -Q(53,144), Q(7,30), Q(8,15), Q(7,8)
    total = 3+8*lam+3*ell
    width = k+ell+k
    assert 3+8*lam == ell and total == Q(2,9)
    exponents = {
        "nine_trials": 3+9*lam+3*ell, "three_squares": 3+12*lam+6*ell,
        "six_cycles_quadratic": 3+12*lam+ell+six,
        "six_cycles_product": 3+6*lam+ell-six,
        "line_error": total-k, "stencil_to_isolation": width-r,
        "occupied_width_fraction": k+width-1, "forest_ratio": total+(r-1)/2,
        "mean_grid_shift_vs_line": 3*ell-1+k,
        "center_vs_line": 2*(4*ell-1)-(3*ell-k),
    }
    assert max(exponents.values()) == -Q(1,90)
    return {key: str(val) for key, val in exponents.items()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    print(json.dumps({"interpolation": odd_nodes(), "finite_channels": information(),
                      "common_time_shifts": time_shift(), "exponents": powers()},
                     indent=2, sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
