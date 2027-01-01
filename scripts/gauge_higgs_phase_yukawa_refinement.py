#!/usr/bin/env python3
"""POST-HOC refinement of scripts/gauge_higgs_phase_selection.py. Exploratory, not preregistered.

The preregistered principle P0-P3 failed to select the SM (13- and 14-Weyl theories
pass). They pass because "vectorlike in the Higgs phase" allows masses that need a
dimension-5 operator or a second scalar. This script tests the sharper requirement

  P1R  every fermion component that is electrically charged or coloured in the Higgs
       phase gets a Dirac mass from a RENORMALIZABLE Yukawa coupling to the single
       Higgs doublet that breaks SU(2) x U(1)_Y, with distinct partners. Neutral
       colourless components are unconstrained.

Under P1R a theory is fixed by its SU(2) doublets (colour rep r_i, hypercharge Y_i)
and the Higgs hypercharge h: each doublet component with 2hQ = Y_i +- h that is
charged or coloured has exactly one singlet partner (conj r_i, -(Y_i +- h)), and
there are no other fermions (P0 forbids total singlets). So the classification is
exhaustive with NO cap on the number of multiplets, unlike the first scan, whose
cap of 6 multiplets hides the 7-multiplet theory found here.

Every candidate is re-checked against the full anomaly and chirality conditions.
Scanned: colour group none or SU(Nc), Nc = 2..6; doublet colour reps 1, N, Nbar,
antisymmetric; integer Y_i, |Y_i| <= YMAX, 1 <= h <= YMAX; at most MAXDIM Weyl fermions.
P1R was written after the first result, so this describes what input suffices; it is
not a confirmed prediction.
"""
import itertools
import json
import os
import sys
from functools import reduce
from math import gcd

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import gauge_minimal_chiral_search as g  # noqa: E402

MAXDIM = 16
YMAX = 12


def build(Nc, doublets, h):
    """Full fermion list [(reps, Y)] for groups (Nc, 2) or (2,) when Nc is None."""
    fs = []
    for r, y in doublets:
        fs.append(((r, "F") if Nc else ("F",), y))
        for q in (y + h, y - h):
            if q != 0 or r != "1":
                rc = g.conj(Nc, r) if Nc else "1"
                fs.append(((rc, "1") if Nc else ("1",), -q))
    return fs


def anomaly_free(groups, fs):
    dims = [g._prod(g.dim(N, r) for N, r in zip(groups, t)) for t, _ in fs]
    for k, N in enumerate(groups):
        oth = [g._prod(g.dim(M, r) for j, (M, r) in enumerate(zip(groups, t)) if j != k) for t, _ in fs]
        if N >= 3 and sum(g.cubic(N, t[k]) * o for (t, _), o in zip(fs, oth)):
            return False
        if N == 2 and sum(o for (t, _), o in zip(fs, oth) if t[k] == "F") % 2:
            return False
        if sum(g.dynkin2(N, t[k]) * o * y for (t, y), o in zip(fs, oth)):
            return False
        if all(t[k] == "1" for t, _ in fs):
            return False
    if sum(d * y for d, (_, y) in zip(dims, fs)) or sum(d * y ** 3 for d, (_, y) in zip(dims, fs)):
        return False
    return any(y != 0 for _, y in fs)


def classify(Nc):
    groups = (Nc, 2) if Nc else (2,)
    creps = g.reps(Nc) if Nc else ["1"]
    found = {}
    for nd in range(1, 5):
        for rs in itertools.combinations_with_replacement(creps, nd):
            base = sum(4 * (g.dim(Nc, r) if Nc else 1) for r in rs)
            if base - sum(1 for r in rs if r == "1") > MAXDIM:
                continue
            for ys in itertools.product(range(-YMAX, YMAX + 1), repeat=nd):
                for h in range(1, YMAX + 1):
                    if reduce(gcd, [abs(y) for y in ys] + [h]) != 1:
                        continue
                    fs = build(Nc, list(zip(rs, ys)), h)
                    w = sum(g._prod(g.dim(N, r) for N, r in zip(groups, t)) for t, _ in fs)
                    if w > MAXDIM or not anomaly_free(groups, fs) or not g.chiral(groups, fs):
                        continue
                    a = sorted(fs)
                    b = sorted((tuple(g.conj(N, r) for N, r in zip(groups, t)), -y) for t, y in fs)
                    c = sorted((t, -y) for t, y in fs)
                    d = sorted((t, -y) for t, y in b)
                    key = (w, tuple(min(a, b, c, d)))
                    found.setdefault(key, h)
    rows = [{"weyl": w, "higgs_hypercharge": h, "fermions": [[list(t), y] for t, y in fs]}
            for (w, fs), h in sorted(found.items(), key=lambda kv: kv[0][0])]
    return rows


def main():
    out = {"status": "post_hoc_exploratory_not_preregistered", "MAXDIM": MAXDIM, "YMAX": YMAX,
           "per_colour_group": {}}
    for Nc in (None, 2, 3, 4, 5, 6):
        rows = classify(Nc)
        name = f"SU({Nc})" if Nc else "none"
        m = rows[0]["weyl"] if rows else None
        mins = [r for r in rows if r["weyl"] == m]
        out["per_colour_group"][name] = {"theories_found": len(rows), "min_weyl": m,
                                         "number_at_minimum": len(mins), "minimal_examples": mins[:4]}
        print(name, "theories", len(rows), "min", m, "count_at_min", len(mins), flush=True)
        for r in mins[:2]:
            print("    h =", r["higgs_hypercharge"], r["fermions"])
    with open("data/gauge_higgs_phase_yukawa_refinement.json", "w") as f:
        json.dump(out, f, indent=1)
        f.write("\n")


if __name__ == "__main__":
    main()
