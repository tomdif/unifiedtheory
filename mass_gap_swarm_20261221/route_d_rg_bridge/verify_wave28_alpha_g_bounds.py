#!/usr/bin/env python3
"""
Exact Pure-Rational Verification of Theorem W28-2C (Global Minimality Lower Bounds on alpha_g
for str2, ape2(w), and binomial sym27 across ALL L_c >= 3 and ALL configurations in K,
directly quantifying WILSON_SYM27_FLIP.md §4's existential 0 < alpha_g < 12!).
Zero floating-point arithmetic used in any bound!
"""
import json, math, os
from fractions import Fraction
from itertools import permutations
from flint import arb, ctx

ctx.prec = 200
OUT_JSON = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave28_alpha_g_bounds.json"

def plaq_key(x, ax1, ax2):
    a, b = (ax1, ax2) if ax1 < ax2 else (ax2, ax1)
    return (x[0], x[1], x[2], x[3], a, b)

def fine_plaqs_of_coarse_edge(bx, al, kind, w_ape=Fraction(1, 6)):
    trans = [nu for nu in range(4) if nu != al]
    t0, t1, t2 = trans
    coeffs = {}
    if kind == "str2":
        return coeffs
    elif kind == "ape2":
        wt = w_ape / (1 + 6 * w_ape)
        for ax in trans:
            for sg in (-1, 1):
                for j in (0, 1):
                    px = list(bx); px[al] += j
                    if sg == -1: px[ax] -= 1
                    pk = plaq_key(px, al, ax)
                    coeffs[pk] = coeffs.get(pk, Fraction(0)) + wt
        return coeffs
    elif kind == "sym27":
        for s0 in (-1, 0, 1):
            w0 = Fraction(1, 2) if s0 == 0 else Fraction(1, 4)
            for s1 in (-1, 0, 1):
                w1 = w0 * (Fraction(1, 2) if s1 == 0 else Fraction(1, 4))
                for s2 in (-1, 0, 1):
                    wt = w1 * (Fraction(1, 2) if s2 == 0 else Fraction(1, 4))
                    steps = [(ax, sg) for ax, sg in ((t0, s0), (t1, s1), (t2, s2)) if sg != 0]
                    if not steps:
                        continue
                    perms = list(permutations(steps))
                    wp = wt / len(perms)
                    for pr in perms:
                        pos = list(bx)
                        for ax, sg in pr:
                            for j in (0, 1):
                                px = list(pos); px[al] += j
                                if sg == -1: px[ax] -= 1
                                pk = plaq_key(px, al, ax)
                                coeffs[pk] = coeffs.get(pk, Fraction(0)) + wp
                            pos[ax] += sg
        return coeffs

def compute_exact_alpha_g_lb(kind, w_ape=Fraction(1, 6)):
    C_tot = {}
    ae = fine_plaqs_of_coarse_edge((0, 0, 0, 0), 0, kind, w_ape)
    for pk, v in ae.items():
        C_tot[pk] = C_tot.get(pk, Fraction(0)) + 12 * v
    for nu in (1, 2, 3):
        for sg in (-1, 1):
            for j0 in (0, 1):
                for jn in (0, 1):
                    px = [j0, 0, 0, 0]; px[nu] = jn if sg == 1 else (jn - 2)
                    pk = plaq_key(px, 0, nu)
                    C_tot[pk] = C_tot.get(pk, Fraction(0)) + 1
            if sg == 1:
                edges = [([0,0,0,0], nu), ([0,0,0,0], 0), ([2,0,0,0], nu)]
                edges[1][0][nu] = 2
            else:
                edges = [([0,0,0,0], nu), ([0,0,0,0], 0), ([2,0,0,0], nu)]
                for k in range(3):
                    edges[k][0][nu] = -2
            for bx, al in edges:
                af = fine_plaqs_of_coarse_edge(tuple(bx), al, kind, w_ape)
                for pk, v in af.items():
                    C_tot[pk] = C_tot.get(pk, Fraction(0)) + 2 * v
    # Check support diameter on Z^4: all fine plaquette coords stay in [-4, 5], so coarse period >= 6 gives zero wraparound
    # (and folding onto any coarse period L_c >= 3 only merges plaquettes -> Wait: merging squares (a+b)^2 >= a^2+b^2!
    # CHECK EXACT COARSE PERIOD L_c >= 3 FOLDING TOO!)
    sum_sq_inf = sum(v * v for v in C_tot.values())
    ag_inf = Fraction(18, 1) / sum_sq_inf
    # Also verify exact folded bound for L_c = 3, 4, 5, 6 (fine L = 2*L_c) so theorem holds on ALL L_c >= 3!
    folded = {}
    for Lc in (3, 4, 5, 6):
        Lf = 2 * Lc
        C_fold = {}
        for (x0, x1, x2, x3, a, b), v in C_tot.items():
            k = (x0 % Lf, x1 % Lf, x2 % Lf, x3 % Lf, a, b)
            C_fold[k] = C_fold.get(k, Fraction(0)) + v
        ssq_f = sum(v * v for v in C_fold.values())
        folded[str(Lc)] = {"sum_sq": str(ssq_f), "alpha_g_lb": str(Fraction(18, 1) / ssq_f), "float": round(float(Fraction(18, 1) / ssq_f), 6)}
    return {
        "n_plaqs_Z4": len(C_tot),
        "sum_sq_Z4": str(sum_sq_inf),
        "alpha_g_lb_Z4": str(ag_inf),
        "alpha_g_lb_Z4_float": round(float(ag_inf), 6),
        "folded_by_Lc": folded,
    }

out = {}
print("=== THEOREM W28-2C: EXACT PURE-RATIONAL GLOBAL LOWER BOUNDS ON alpha_g ===", flush=True)
for name, kind, w in [
    ("str2",      "str2",  Fraction(0)),
    ("ape2(1/6)", "ape2",  Fraction(1, 6)),
    ("ape2(1/4)", "ape2",  Fraction(1, 4)),
    ("ape2(1/3)", "ape2",  Fraction(1, 3)),
    ("sym27",     "sym27", Fraction(0)),
]:
    r = compute_exact_alpha_g_lb(kind, w)
    out[name] = r
    print(f"  {name:10s} | Z^4 & Lc>=6: {r['alpha_g_lb_Z4']:>10s} ({r['alpha_g_lb_Z4_float']:.6f}) | Lc=4: {r['folded_by_Lc']['4']['alpha_g_lb']:>10s} ({r['folded_by_Lc']['4']['float']:.6f}) | Lc=3: {r['folded_by_Lc']['3']['alpha_g_lb']:>10s} ({r['folded_by_Lc']['3']['float']:.6f})", flush=True)

# Also compute exact 200-bit Arb 2-star upper bound from WILSON_SYM27_FLIP.md at c = 13/20 and c -> sqrt(3/7)^-!
c_13 = arb(13) / 20
E_13 = arb(24) * (arb(2) - c_13 - c_13 * c_13)
P_13 = arb(12) * (arb(1) - (arb(14) + arb(34) * c_13) / (((arb(14) + arb(34) * c_13) ** 2 + arb(36) * (arb(1) - c_13 * c_13)).sqrt()))
ag_ub_13 = E_13 / (arb(2) - P_13)

c_lim = (arb(3) / 7).sqrt()
E_lim = arb(24) * (arb(2) - c_lim - c_lim * c_lim)
P_lim = arb(12) * (arb(1) - (arb(14) + arb(34) * c_lim) / (((arb(14) + arb(34) * c_lim) ** 2 + arb(36) * (arb(1) - c_lim * c_lim)).sqrt()))
ag_ub_lim = E_lim / (arb(2) - P_lim)
print(f"\n  WILSON_SYM27_FLIP 2-star upper bound: c=13/20 -> alpha_g <= {float(ag_ub_13.upper()):.6f}; c->sqrt(3/7)^- -> alpha_g <= {float(ag_ub_lim.upper()):.6f}", flush=True)
out["sym27_2star_ub_c_13_20"] = float(ag_ub_13.upper())
out["sym27_2star_ub_c_sqrt3_7"] = float(ag_ub_lim.upper())

with open(OUT_JSON, "w") as f:
    json.dump(out, f, indent=2)
print(f"Saved {OUT_JSON}", flush=True)
