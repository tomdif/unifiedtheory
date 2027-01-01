"""Finite arithmetic for WILSON_DYADIC_RECORDS.md. No Wilson limit is computed."""

import argparse
import json
import os
from fractions import Fraction as Q
from itertools import product


def triangle(values, index, stride, m):
    n = len(values)
    return sum((m-abs(k))*values[(index+k*stride) % n] for k in range(1-m, m))/m**2


def dyadic():
    checks = telescopes = 0
    for n, stride in product((37, 41, 79), (1, 2, 4, 7)):
        x = [Q((i*i+2*i+8) % 11 - 5, 5) for i in range(n)]
        y = [Q((i*i*i+3*i) % 13 - 6, 6) for i in range(n)]
        for i in range(n):
            diff = Q(0)
            for m in (1, 2, 4, 8):
                a, b = (triangle(w, i, stride, m) for w in (x,y))
                c, d = (triangle(w, i, stride, 2*m) for w in (x,y))
                for w, old, new in ((x,a,c), (y,b,d)):
                    left, right = (triangle(w, i+h*m*stride, stride, m) for h in (-1,1))
                    assert old-new == (2*old-left-right)/4
                    checks += 1
                diff += (a-c)*b+c*(b-d)
            assert x[i]*y[i] == diff+c*d
            telescopes += 1
    return dict(shift_identities=checks, product_telescopes=telescopes)


def scaling():
    # b here absorbs the multiplicity s, as in the formal balance identity.
    balances = 0
    for t, c, p in product(range(2, 13), range(1, 6), range(1, 12)):
        H, B, q = Q(t), Q(c+1, 3), Q(1, 2*c)
        N = H**9*B**2/q**2
        assert p**2 * B**2 * H**7 / N == (p*q/H)**2
        balances += 1
    a, beta, r = Q(95,36), Q(1,9), Q(23,24)
    l = a-3
    exponents = dict(single_nine=3+9*l, pair_nine=3+9*l+3*beta,
                     pair_ten=3+10*l+3*beta, three_squares=3+12*l+6*beta,
                     six_linear=3+6*l+beta-r, six_quadratic=3+12*l+beta+r,
                     terminal=3+8*l+3*beta-Q(1,2),
                     grid=3*beta-1+Q(1,2), center=5*beta-2+Q(1,2))
    assert 3+8*l == beta and 2*(3+8*l+3*beta)+beta == 1
    assert exponents["pair_nine"] == Q(1,12)
    assert max(v for k, v in exponents.items() if k != "pair_nine") == Q(-1,72)
    # log exponents of the two costs at the balancing side and trial scale.
    log_checks = 0
    for gamma, slabs in product((0,1,2), (0,1)):
        j = Q(7*slabs,8)+Q(7*gamma-2-2*slabs,72)
        h = Q(-2*gamma-2-2*slabs,9)
        p = 8*j - 7*slabs
        assert p-gamma-h == 0
        assert 2*p+2+2*slabs+7*h == 0
        assert 8*Q(-7,72)+1-Q(2,9) == 0
        assert 16*Q(-7,72)+7*Q(2,9) == 0
        log_checks += 1
    return dict(balances=balances, log_balances=log_checks,
                powers={k: str(v) for k,v in exponents.items()})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    print(json.dumps({"triangular_averages": dyadic(), "scale": scaling()},
                     indent=2, sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
