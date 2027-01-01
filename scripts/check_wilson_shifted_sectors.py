"""Integer outward bounds for WILSON_SHIFTED_SECTORS.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
from math import comb
import os
from pathlib import Path

import check_wilson_fractional_shifts as old

if not __debug__:
    raise RuntimeError("Run without -O")

D, ceildiv, power = old.D, old.ceildiv, old.power


def block(q, vprev, previous, x):
    C = power(D+x, F(1, 2))
    v = ceildiv((D+vprev)**2*C, D**2)-D
    rows = set()
    for prior in previous:
        assert len(prior) == q and 0 <= prior[0] <= D
        top = [ceildiv(C*b*b, D*D*2**j) for j, b in enumerate(prior)]
        bottom = [-h for h in top]
        top[0] += C-D
        bottom[0] = -ceildiv(prior[0]**2, D)
        for dif in product(*zip(bottom, top)):
            g = [sum(dif[i:]) for i in range(q+1)]
            total = sum(comb(q, i)*h for i, h in enumerate(g))
            num = [v-total+2**q*h for h in g]
            assert sum(comb(q, i)*h for i, h in enumerate(num)) == v*2**q
            assert all(num[i]-num[i+1] == dif[i]*2**q for i in range(q))
            rows.add(tuple(ceildiv(max(0, h), 2**q) for h in num))
    return v, sorted(rows)


def moment(rows, p):
    q = len(rows[0])-1
    return max(sum(comb(q, j)*2**j*power(ceildiv(h, 2**j), p)
                   for j, h in enumerate(row)) for row in rows)


def corners(seed):
    v = seed
    rows = [(seed,)]
    summary = []
    for q in range(1, 4):
        x = power(D+v, F(4))-D
        for _ in range(80):
            next_v, next_rows = block(q, v, rows, x)
            y = moment(next_rows, F(2))
            if y >= x:
                break
            x = y
        v, rows = next_v, next_rows
        summary.append(dict(doubled=q, vertices=len(rows), v=v, squared=x,
                            eight_thirds=moment(rows, F(8, 3))))
    return summary


def schedule(seed, loss, target, cap):
    assert (1-loss)**2*(1+seed) > 1
    start = seed*D
    assert start.denominator == 1
    first = corners(int(start))
    assert all(row["v"] < D for row in first[:-1])
    assert first[-1]["v"] < 2*D
    assert first[-1]["eight_thirds"] < cap*D
    # At N >= 8192, the loss of one tick is bounded by Holder.
    assert 0 < cap < target < 1
    ratio = target/cap-1
    assert sum(comb(5*8192, i)*ratio**i for i in range(32)) > (2/cap)**3

    import wilson_fractional_shifts as estimates
    data = json.loads((Path(__file__).resolve().parents[1]/
                       "data/wilson_fractional_shifts.json").read_text())
    value = int(target*10**8)
    assert F(value, 10**8) == target
    original, = [r for r in data["rows"] if r["seed_e8"] == value and
                 r["aspect_min"] == "3/2" and r["new_time_min"] == "2"]
    for bits in (160, 256):
        estimates.ctx.prec = bits
        estimates.old.reserve_test()
        assert estimates.row(F(3, 2), value, F(2)) == original
    n, bound = old.certify(value, F(3, 2), F(2))
    assert 2*old.K*bound < D
    rate = original["rate_e8"]["16"]
    return dict(seed=str(seed), loss=str(loss), first=first, cap=str(cap),
                next_target=str(target), original_rate_e8=rate,
                rate_over_N=str(F(rate, 4*10**8)), integer_tail_step=n)


def check_sectors():
    from math import exp, expm1
    from wilson_half_shift_models import raw, top, logexc
    def project(arr, j):
        return sum((-1)**bin(i & j).count("1")*h for i, h in enumerate(arr))/len(arr)
    cases = transforms = 0
    for a, m, q in product((2, 3, 4), (1.75, 2.5, 3.75), (1, 2, 3)):
        s = 2*a
        c = (2*s,)*q + (s,)*(3-q)
        oldc = (s,)+c[1:]
        C = exp(s*top(m, oldc) - a*top(m, c))
        assert C >= 1-1.e-10
        spectra = [expm1(logexc(m, a, c, mask)) for mask in range(2**q)]
        shifts = [expm1(logexc(m, s, oldc, 2*i+1)) for i in range(2**(q-1))]
        prior = [expm1(logexc(m, a, oldc, 2*i)) for i in range(2**(q-1))]
        for j in range(2**(q-1)):
            assert abs(raw(m, a, c, 2*j+1)-raw(m, s, oldc, 2*j+1)) < 1.e-8
            delta = project(spectra, 2*j)-project(spectra, 2*j+1)
            t = project(shifts, j)
            mass = project(prior, j)
            assert abs(delta-(j == 0)*(C-1)-C*t) < 1.e-8
            assert abs(t) <= mass*mass/(2**bin(j).count("1"))+1.e-9
            transforms += 1
        cases += 1
    return dict(geometries=cases, signed_comparisons=transforms, tolerance="1e-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rows = [schedule(F("0.097382"), F("0.04540"), F("0.0388"), F("0.038788")),
            schedule(F("0.09720"), F("0.04532"), F("0.0385"), F("0.03832"))]
    print(json.dumps({
        "scope": "integer first step and earlier fractional tail, no Wilson seed verified",
        "first_step_scale": D, "minimum_N_without_divisibility_by_three": 8192,
        "scalar_examples": check_sectors(), "schedules": rows
    }, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
