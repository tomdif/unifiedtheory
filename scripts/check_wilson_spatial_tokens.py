"""Exact branch and queue checks for WILSON_SPATIAL_TOKENS.md.

The branch enumeration uses six pre-drawn signs, including any unread suffix.
The generating function only charges the actual number of signs consumed.
"""

import argparse
import json
import os
from fractions import Fraction as Q
from itertools import product
from math import prod


def branches(bits, a):
    first, second, third, fourth, fifth, sixth = bits
    if first != second:
        yield 2, 0, Q(1)
        return
    yield 2, first, 1-11*a/2
    if first == third:
        yield 3, first, 5*a
        for n, value in enumerate((fourth, fifth, sixth), start=4):
            if value != first:
                yield n, first, a/2
                return
        yield 6, -first, a/2
    else:
        yield 3, 0, 4*a
        if first == fourth:
            yield 4, first, 3*a/2
        else:
            yield 5, fifth, 3*a/2


def slot(u, a, r):
    f = r*r-1+(r-1)*(r**2*11*a*(1+u)/4+r**3*a/2+r**4*a*(1+u*u)/4
                     +r**5*a*(1+10*u+5*u*u)/32)
    g = (r*r-1)*(1-u)/2 + (r**3-1)*a*(1-u)
    return f, g


def check_tree(m, a, r):
    signed = accepted = cost = reject = Q(0)
    for bits in product((-1, 1), repeat=6):
        mass = prod((1+m*x)/2 for x in bits)
        events = tuple(branches(bits, a))
        assert all(w >= 0 for _, _, w in events) and sum(w for _, _, w in events) == 1
        for k, output, w in events:
            signed += output*w*mass
            accepted += abs(output)*w*mass
            cost += (r**k-1)*w*mass
            if not output:
                reject += (r**k-1)*w*mass
    assert signed == (1-a)*m
    assert accepted == (1+m**2)/2-a*(1-m**2)
    assert (cost, reject) == slot(m*m, a, r)
    return signed, accepted


def qmul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def path_checks(a, r, rate, rho):
    # The inputs are unit quaternions. Apply both orientations to every slot.
    fields = [tuple(map(Q, row)) for row in ((1,0,0,0), (0,-1,0,0))]
    fields += [tuple(Q(x,2) for x in row) for row in product((-1,1), repeat=4)]
    fields += [(Q(1,5),Q(2,5),Q(2,5),Q(-4,5)), (Q(3,5),Q(0),Q(-4,5),Q(0))]
    basis = [tuple(Q(i == j) for i in range(4)) for j in range(4)]
    count = 0
    table = {x: check_tree(x/2, a, r) for v in fields for x in v}
    for x in fields:
        assert sum(t*t for t in x) == 1
        assert sum(table[t][1] for t in x)/4 == rate
        mass = [table[t][0]/(4*rate) for t in x]
        for y in fields:
            for left in (True, False):
                target = qmul(x, y) if left else qmul(y, x)
                actual = [Q(0)]*4
                for i,j in product(range(4), repeat=2):
                    word = qmul(basis[i],basis[j]) if left else qmul(basis[j],basis[i])
                    for k, v in enumerate(word):
                        actual[k] += v*mass[i]*y[j]/2
                assert tuple(actual) == tuple(rho*t for t in target)
                count += 4
    return count


def record(a, r, D, L, power):
    rate = Q(17,32)-15*a/16
    rho = (1-a)/(16*rate)
    c = 8/rho**2
    temporal = 3*c*r/2
    assert temporal <= D and (1-1/r)*L == power
    spatial = []
    for u in (Q(0), Q(1,4)):
        f, g = slot(u, a, r)
        assert 4*rate > g
        value = c*f/((4*rate-g)*(1-1/r))
        assert value <= D
        spatial.append(value)
    for m in range(-8,9):
        check_tree(Q(m,16), a, r)
    for k in range(33):
        u = Q(k,128)
        f, g = slot(u, a, r)
        assert 4*rate > g and c*f <= (1-1/r)*D*(4*rate-g)
    paths = path_checks(a, r, rate, rho)
    return {"a": str(a), "r": str(r), "rate": str(rate), "rho": str(rho),
            "proposals_per_b": str(c), "b_coefficient": str(D), "log_coefficient": str(L),
            "slot_failure_power": power, "spatial_max_coefficient": str(max(spatial)),
            "temporal_coefficient": str(temporal), "path_coordinates": paths}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    out = {
        "one_fifth": record(Q(3,35), Q(512,467), Q(4096,5), Q(1024,5), 18),
        "short": record(Q(1,10), Q(21,20), Q(768), Q(84), 4),
        "double": record(Q(1,14), Q(17,16), Q(816), Q(306), 18),
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
