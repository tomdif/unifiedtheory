#!/usr/bin/env python3
"""Attack on the gauge-selection gap: does a "QED-like Higgs phase" principle select the SM?

GAUGE_AND_ALPHA_GATES_2026-10-25.md shows that "minimal chiral anomaly-free" does
not select SU(3)xSU(2)xU(1), and names the open problem: a principle that excludes
the smaller chiral theories. This script tests one candidate principle.

PRINCIPLE (fixed before any run of this script; do not edit after seeing output)
  P0  chiral, anomaly-free (all perturbative anomalies, Witten), no gauge-invariant
      fermion bilinear, every gauge factor acts, no fermion is a total singlet.
  P1  ELECTROWEAK HIGGS PHASE WITH A PHOTON: the group has an SU(2) factor and a
      U(1)_Y, and for some doublet hypercharge y_H the breaking
      SU(2) x U(1)_Y -> U(1)_Q,  Q = T3 + Y/(2 y_H),
      leaves a spectrum that is VECTORLIKE under (unbroken factors) x U(1)_Q:
      the multiset of (reps, Q) equals its conjugate. Then every fermion can be
      massive in the Higgs phase and a massless photon survives.
  P2  at least one fermion has Q != 0.
  P3  COLOUR: an unbroken nonabelian factor exists, acts on some fermion, and is
      asymptotically free at one loop with this fermion content.
Question: among all theories in the scanned class with at most MAXDIM Weyl fermions,
which satisfy P0-P2, which satisfy P0-P3, and is the one-generation SM the minimum?

SCANNED CLASS (limits of the test, stated in the output)
  groups   SU(2) x U(1);  SU(N) x SU(2) x U(1), N = 2..6
  reps     SU(2): 1, 2;  SU(N>=3): 1, N, Nbar, antisymmetric (and its conjugate)
  charges  integers, |q| <= 12 for <= 4 multiplets, |q| <= 6 for 5 or 6 multiplets
  at most 6 distinct multiplets, at most MAXDIM = 16 Weyl fermions
  breaking pattern: only the electroweak pattern of P1. Grand-unified patterns
  (for example SU(5) -> SU(3) x U(1)) are outside the class.

A positive answer would NOT derive the SM from the causal order: P1-P3 are inputs.
It would say how much input beyond P0 suffices inside this class.
"""
import itertools
import json
import os
import sys
from collections import Counter
from functools import reduce
from math import gcd

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import gauge_minimal_chiral_search as g  # noqa: E402

MAXDIM = 16
g.MAXDIM = MAXDIM


def charge_solutions_all(groups, sk, dims):
    """All integer charge assignments (up to scale and sign) solving the U(1) anomalies."""
    n = len(sk)
    if n > 6 or n < 2:
        return []
    qmax = 12 if n <= 4 else 6
    d = np.array([dims[t] for t in sk], dtype=np.int64)
    t2 = np.array([[g.dynkin2(N, t[k]) * g._prod(g.dim(M, r) for j, (M, r) in
                                                  enumerate(zip(groups, t)) if j != k)
                    for k, N in enumerate(groups)] for t in sk], dtype=np.int64)
    axes = [np.arange(-qmax, qmax + 1, dtype=np.int64)] * (n - 1)
    head = np.stack(np.meshgrid(*axes, indexing="ij"), axis=-1).reshape(-1, n - 1)
    lin = head @ d[:-1]
    ok = lin % d[-1] == 0
    head, lin = head[ok], lin[ok]
    ql = -lin // d[-1]
    ok = np.abs(ql) <= qmax
    q = np.concatenate([head[ok], ql[ok][:, None]], axis=1)
    ok = (q ** 3 @ d) == 0
    q = q[ok]
    ok = np.all((q @ t2) == 0, axis=1) & np.any(q != 0, axis=1)
    q = q[ok]
    out = set()
    for row in q:
        row = [int(x) for x in row]
        gg = reduce(gcd, [abs(x) for x in row])
        row = [x // gg for x in row]
        fs = sorted(zip(sk, row))
        neg = sorted((t, -x) for t, x in fs)
        key = tuple(min(fs, neg))
        out.add(key)
    res = []
    for key in out:
        fs = list(key)
        if any(all(r == "1" for r in t) and x == 0 for t, x in fs):
            continue
        if g.chiral(groups, fs):
            res.append(fs)
    return res


def conj_tuple(groups, t):
    return tuple(g.conj(N, r) for N, r in zip(groups, t))


def higgs_phase(groups, fs, kbreak):
    """Return list of y_H for which the electroweak Higgs phase is vectorlike with a photon."""
    rest = [k for k in range(len(groups)) if k != kbreak]
    rgroups = tuple(groups[k] for k in rest)
    good = []
    for yH in range(1, 25):
        spec = Counter()
        for t, y in fs:
            rt = tuple(t[k] for k in rest)
            if t[kbreak] == "F":
                spec[(rt, y + yH)] += 1      # 2 y_H Q = Y +- y_H
                spec[(rt, y - yH)] += 1
            else:
                spec[(rt, y)] += 1
        conj = Counter()
        for (rt, q), m in spec.items():
            conj[(conj_tuple(rgroups, rt), -q)] += m
        if spec != conj:
            continue
        if all(q == 0 for (_, q) in spec):
            continue
        good.append(yH)
    return good


def colour(groups, fs, kbreak):
    """Unbroken nonabelian factors that act and are asymptotically free (one loop, fermions only)."""
    out = []
    for k, N in enumerate(groups):
        if k == kbreak:
            continue
        s = sum(g.dynkin2(N, t[k]) * g._prod(g.dim(M, r) for j, (M, r) in
                                              enumerate(zip(groups, t)) if j != k) for t, _ in fs)
        if s == 0:
            continue
        b = 11 * N / 3 - s / 3
        if b > 0:
            out.append({"factor": f"SU({N})", "b_one_loop": round(b, 4)})
    return out


def is_sm(groups, fs):
    if tuple(groups) != (3, 2):
        return False
    target = sorted([(("F", "F"), 1), (("Fb", "1"), -4), (("Fb", "1"), 2), (("1", "F"), -3),
                     (("1", "1"), 6)])
    neg = sorted((tuple(g.conj(N, r) for N, r in zip(groups, t)), -q) for t, q in target)
    cur = sorted((tuple(t), q) for t, q in fs)
    flip = sorted((t, -q) for t, q in cur)
    return cur in (target, neg) or flip in (target, neg)


def scan(groups):
    sks, dims = g.nonabelian_skeletons(groups)
    rows = []
    n_p0 = 0
    for sk in sks:
        for fs in charge_solutions_all(groups, sk, dims):
            n_p0 += 1
            w = sum(dims[t] for t, _ in fs)
            for kbreak, N in enumerate(groups):
                if N != 2:
                    continue
                ys = higgs_phase(groups, fs, kbreak)
                if not ys:
                    continue
                rows.append({
                    "group": " x ".join(f"SU({N})" for N in groups) + " x U(1)",
                    "weyl": w, "fermions": [[list(t), q] for t, q in fs],
                    "broken_factor_index": kbreak, "higgs_hypercharges": ys,
                    "colour": colour(groups, fs, kbreak), "is_one_generation_SM": is_sm(groups, fs),
                })
    return n_p0, rows


def main():
    out_path = sys.argv[1] if len(sys.argv) > 1 else "data/gauge_higgs_phase_selection.json"
    classes = [(2,)] + [(N, 2) for N in (2, 3, 4, 5, 6)]
    summary = {"MAXDIM": MAXDIM, "per_group": {}, "p0_p2": [], "p0_p3": []}
    for groups in classes:
        n_p0, rows = scan(groups)
        key = " x ".join(f"SU({N})" for N in groups) + " x U(1)"
        summary["per_group"][key] = {
            "chiral_anomaly_free_theories_P0": n_p0,
            "with_photon_higgs_phase_P0_P2": len(rows),
            "with_colour_P0_P3": sum(1 for r in rows if r["colour"]),
            "min_weyl_P0_P2": min((r["weyl"] for r in rows), default=None),
            "min_weyl_P0_P3": min((r["weyl"] for r in rows if r["colour"]), default=None),
        }
        summary["p0_p2"] += rows
        print(key, summary["per_group"][key], flush=True)
    summary["p0_p2"].sort(key=lambda r: r["weyl"])
    summary["p0_p3"] = [r for r in summary["p0_p2"] if r["colour"]]
    for name in ("p0_p2", "p0_p3"):
        rows = summary[name]
        if rows:
            m = rows[0]["weyl"]
            mins = [r for r in rows if r["weyl"] == m]
            summary[name + "_minimum"] = {
                "weyl": m, "count": len(mins),
                "all_are_SM": all(r["is_one_generation_SM"] for r in mins),
                "theories": mins[:12],
            }
    summary["sm_found"] = any(r["is_one_generation_SM"] for r in summary["p0_p2"])
    with open(out_path, "w") as f:
        json.dump(summary, f, indent=1)
        f.write("\n")
    for name in ("p0_p2_minimum", "p0_p3_minimum"):
        m = summary.get(name)
        print(name, m and {k: m[k] for k in ("weyl", "count", "all_are_SM")})
        if m:
            for r in m["theories"][:6]:
                print("   ", r["group"], r["fermions"], "yH", r["higgs_hypercharges"][:3], r["colour"])
    print("sm_found", summary["sm_found"])


if __name__ == "__main__":
    main()
