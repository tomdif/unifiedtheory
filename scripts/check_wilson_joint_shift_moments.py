"""Joint shifted trace certificate. Integer bounds up through the first doubling."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
from math import comb
import os
from pathlib import Path

import check_wilson_fractional_shifts as old

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

D, up, power = old.D, old.ceildiv, old.power
P, T, N0 = F(4, 3), F(8, 3), 8192
L = 10**6
# u, allowance, affinity loss, target, cap, selected rate. Multipliers in millionths.
SCHEDULES = (
    (103300, 3071, 47960, 38800, 38740, 2726,
     (114996, 234208, 391181), (50159, 82535, 159999), 11821),
    (103200, 3068, 47920, 38500, 38480, 8376,
     (114895, 233951, 390504), (50078, 82368, 159471), 11752),
    (100000, 2977, 46530, 35214, 31320, 25705,
     (111661, 267658, 369763), (47515, 77174, 143666), 9726),
    (97382, 2903, 45400, 30000, 26550, 41542,
     (109033, 260889, 354035), (45473, 73128, 132121), 8313),
)


def vertices(q, v0, rows, x):
    c = power(D+x, F(1, 2))
    v = up(c*(D+v0)**2, D*D)-D
    new = set()
    for row in rows:
        assert len(row) == q
        top = [up(c*b*b, D*D*2**h) for h, b in enumerate(row)]
        base = [-up(c*b*b, D*D*2**(h+1)) for h, b in enumerate(row)]
        top[0] += c-D
        base[0] += c-D
        for d in product(*zip(base, top)):
            g = [sum(d[i:]) for i in range(q+1)]
            offset = v-sum(comb(q, j)*t for j, t in enumerate(g))
            raw = [offset+2**q*t for t in g]
            assert sum(comb(q, j)*a for j, a in enumerate(raw)) == 2**q*v
            assert all(raw[j]-raw[j+1] == 2**q*d[j] for j in range(q))
            new.add(tuple(up(max(0, a), 2**q) for a in raw))
    return c, v, sorted(new)


def bound(rows, t, one, all_axes, ceiling):
    q = len(rows[0])-1
    assert t > P and one >= 0 and all_axes >= 0 and (not all_axes or q == 3)
    den = q*L
    best = 0
    cache = {}
    for row in rows:
        score = 0
        for h, b in enumerate(row):
            r = up(b, 2**h)
            # Signed coefficient has denominator q*L.
            a = (q-2*h)*one+(-1)**h*q*all_axes
            if (h, r) not in cache:
                xp = power(r, P)
                # The lower endpoint is required for a positive coefficient.
                rem = den*power(r, t)-a*(max(0, xp-1) if a > 0 else xp)
                cache[h, r] = comb(q, h)*2**h*max(0, rem)
            score += cache[h, r]
        best = max(best, score)
    return up(best+q*(one+all_axes)*ceiling, den)


def first(u, l2, lt, both):
    assert D % L == 0
    v = u*(D//L)
    rows = [(v,)]
    w = power(v, T)
    out = []
    for q in range(1, 4):
        x = power(D+v, F(4))-D
        for _ in range(80):
            c, next_v, new = vertices(q, v, rows, x)
            error = up(4*(next_v+v), N0**2)
            cap = up(power(c, P)*(D+w+error), D)-D
            y = bound(new, F(2), l2[q-1], 0, cap)
            if y >= x:
                break
            x = y
        # The last rows also bound the true masses if the iteration limit was reached.
        w = bound(new, T, lt[q-1], both if q == 3 else 0, cap)
        v, rows = next_v, new
        assert v < 2*D
        out.append(dict(q=q, vertices=len(rows), v=v, x=x, w=w, signed_cap=cap))
    return out


def certify(spec):
    u, a, loss, target, cap, gap, l2, lt, both = spec
    seed = F(u, L)
    assert (1-F(loss, L))**2*(1+seed) > 1
    low = sum((-1)**(i-1)*seed**i/i for i in range(1, 11))
    slack = low-seed**4/4-32*F(a, L)
    assert slack > 0 and (1+seed)**4 < 2
    table = first(u, l2, lt, both)
    assert table[-1]["w"]*L < cap*D, (u, F(table[-1]["w"], D))
    ratio = F(target, cap)-1
    assert 0 < cap < target < L
    assert sum(comb(5*N0, j)*ratio**j for j in range(32)) > F(2*L, cap)**3

    import wilson_fractional_shifts as estimates
    raw = json.loads((Path(__file__).resolve().parents[1]/
                      "data/wilson_fractional_shifts.json").read_text())
    goal = target*100
    ref, = [r for r in raw["rows"] if r["seed_e8"] == goal and
            r["aspect_min"] == "3/2" and r["new_time_min"] == "2"]
    for bits in (160, 256):
        estimates.ctx.prec = bits
        estimates.old.reserve_test()
        assert estimates.row(F(3, 2), goal, F(2)) == ref
    n, tail = old.certify(goal, F(3, 2), F(2))
    assert 2*old.K*tail < D
    rate = ref["rate_e8"]["16"]
    assert F(rate, 4*10**8) >= F(gap, 10**5)
    return dict(u=str(seed), allowance=str(F(a, L)), affinity_loss=str(F(loss, L)),
                slack_floor_billionths=int(10**9*slack), corners=table,
                multipliers_e6=[l2, lt, both], next_seed=str(F(target, L)),
                rate_e8=rate, gap_per_N=str(F(gap, 10**5)), integer_tail_step=n)


def scalar_checks():
    """Floating-point geometry checks independent of the integer certificate."""
    from math import exp, expm1, floor, ceil
    from wilson_half_shift_models import top, logexc, raw

    def project(arr, k):
        return sum((-1)**bin(i & k).count("1")*v for i, v in enumerate(arr))/len(arr)

    count = signed = moments = 0
    for n, mass, q in product((2, 4, 6), (2.5, 4., 6.), (1, 2, 3)):
        s, r = 2*n, 4/3
        new = (2*s,)*q+(s,)*(3-q)
        prev = (s,)+new[1:]
        c = exp(s*top(mass, prev)-n*top(mass, new))
        assert c >= 1-1.e-9

        def exc(side, t, mask=0):
            return expm1(logexc(mass, t, side, mask))

        shifts = [exc(new, n, i) for i in range(2**q)]
        earlier = [exc(prev, n, 2*i) for i in range(2**(q-1))]
        for mask in range(2**(q-1)):
            h = bin(mask).count("1")
            delta = project(shifts, 2*mask)-project(shifts, 2*mask+1)
            value = (delta-(mask == 0)*(c-1))/c
            limit = project(earlier, mask)**2/2**h
            assert -limit/2-1.e-8 <= value <= limit+1.e-8
            signed += 1
        for mask in range(1, 2**q):
            for t in {floor(r*n), ceil(r*n)}:
                dual = (2*t,)+new[1:]
                # Shifted axes are all of equal length. Use the last one as time.
                j = mask.bit_length()-1
                rotated = 1 | ((mask ^ (1 << j)) << 1)
                assert abs(raw(mass, t, new, mask)-raw(mass, s, dual, rotated)) < 5.e-8
                assert 1+exc(new, t, mask) <= c**(t/n)*(1+exc(prev, 2*t))+1.e-8
                count += 1
            err = 4*(exc(new, n)+exc(prev, n))/n**2
            assert 1+exc(new, r*n, mask) <= c**r*(1+exc(prev, 2*r*n)+err)+1.e-8
        for t in (2, 8/3):
            one, all_axes = .159999, .011821
            cost = one*exc(new, r*n, 1)+all_axes*exc(new, r*n, 2**q-1)
            for mask in range(2**q):
                h = bin(mask).count("1")
                a = one*(1-2*h/q)+all_axes*(-1)**h
                z = max(0, project(shifts, mask)/2**h)
                cost += 2**h*max(0, z**t-a*z**r)
            assert exc(new, t*n) <= cost+1.e-8
            moments += 1
    return dict(integer_period_swaps=count, signed_sectors=signed, moment_bounds=moments)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    print(json.dumps({"scope": "sufficient traces only, no Wilson input established",
                      "minimum_even_N": N0, "corner_scale": D,
                      "scalar_diagnostics": scalar_checks(),
                      "schedules": [certify(spec) for spec in SCHEDULES]},
                     sort_keys=True, indent=2), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse", "FixedSliceMarginals", "JointShiftMoments")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
