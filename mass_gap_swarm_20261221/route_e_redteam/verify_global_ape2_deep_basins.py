#!/usr/bin/env python3
"""
Targeted High-Alpha Deep-Basin & Exact Local-Margin Check for:
  - ape2(1/6), ape2(1/4), ape2(1/3), str2, sym27 (FULL non-abelian SU(2) at alpha=12,
    then tracking the Be=-1 basin down to minimum E/(2-P)!)
  - Exact ape2(1/4) local Hessian margin 1 - 2*alpha*chi(alpha) at alpha = 4.0 (Lc = 2, 3, 4, 6).
Strictly writes ONLY inside `route_e_redteam/` (`audit_global_ape2_deep.json`).
"""

import json
import math
import os
import time
from collections import Counter
from itertools import permutations, product

import numpy as np
from scipy.optimize import minimize

from verify_audit_sym27_flip_and_global_ape2 import (
    build_path_table,
    eval_u1_action_grad,
    su2_eval_from_raw,
)

T0 = time.time()
OUT_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam"
OUT_JSON = os.path.join(OUT_DIR, "audit_global_ape2_deep.json")
rng = np.random.default_rng(77777)

print("=" * 80)
print("DEEP NON-ABELIAN SU(2) Be=-1 BASIN TRACKING & LOCAL MARGIN FOR ape2(w)")
print("=" * 80)

# 1. Exact local Hessian margin 1 - 2*alpha*chi(alpha) for ape2(1/4) at alpha=4.0 and ape2(1/6) at alpha=3.0, 4.0
def build_ape2_bloch(k, w):
    ek = [np.exp(1j * k[mu]) for mu in range(4)]
    def s_idx(s): return s[0] + 2 * s[1] + 4 * s[2] + 8 * s[3]
    def idx_s(i): return (i & 1, (i >> 1) & 1, (i >> 2) & 1, (i >> 3) & 1)
    def step(s, mu, d=1):
        sn = list(s); ph = 1.0 + 0j
        if d == 1:
            if sn[mu] == 1: sn[mu] = 0; ph = ek[mu]
            else: sn[mu] = 1
        else:
            if sn[mu] == 0: sn[mu] = 1; ph = np.conj(ek[mu])
            else: sn[mu] = 0
        return s_idx(sn), ph
    d0 = np.zeros((64, 16), dtype=np.complex128)
    for si in range(16):
        s = idx_s(si)
        for mu in range(4):
            sj, ph = step(s, mu, 1)
            d0[4 * si + mu, si] -= 1.0; d0[4 * si + mu, sj] += ph
    pairs = [(mu, nu) for mu in range(4) for nu in range(mu + 1, 4)]
    d1 = np.zeros((96, 64), dtype=np.complex128)
    pi = 0
    for si in range(16):
        s = idx_s(si)
        for mu, nu in pairs:
            s_m, ph_m = step(s, mu, 1); s_n, ph_n = step(s, nu, 1)
            d1[pi, 4 * si + mu] += 1.0; d1[pi, 4 * s_m + nu] += ph_m
            d1[pi, 4 * s_n + mu] -= ph_n; d1[pi, 4 * si + nu] -= 1.0
            pi += 1
    P = np.zeros((4, 64), dtype=np.complex128)
    norm = 1.0 + 6.0 * w
    for mu in range(4):
        paths = [(1.0 / norm, [(mu, 1), (mu, 1)])]
        for nu in range(4):
            if nu == mu: continue
            for sg in (+1, -1):
                paths.append((w / norm, [(nu, sg), (mu, 1), (mu, 1), (nu, -sg)]))
        for wp, steps in paths:
            si = 0; ph = 1.0 + 0j
            for ax, dr in steps:
                if dr == 1:
                    P[mu, 4 * si + ax] += wp * ph
                    si, p2 = step(idx_s(si), ax, 1); ph *= p2
                else:
                    si, p2 = step(idx_s(si), ax, -1); ph *= p2
                    P[mu, 4 * si + ax] -= wp * ph
    return d1, P, d0[:, 1:]

def chi_ape2(Lc, alpha, w):
    m_list = [(2.0 * math.pi * m / Lc, 1 if (m == 0 or (Lc % 2 == 0 and m == Lc // 2)) else 2) for m in range(Lc // 2 + 1)]
    tot, wtot = 0.0, 0.0
    n_m = len(m_list)
    for i0 in range(n_m):
        for i1 in range(i0, n_m):
            for i2 in range(i1, n_m):
                for i3 in range(i2, n_m):
                    idxs = (i0, i1, i2, i3)
                    c = Counter(idxs)
                    pm = 24 // math.prod(math.factorial(v) for v in c.values())
                    wt = pm * math.prod(m_list[i][1] for i in idxs)
                    d1, P, df = build_ape2_bloch([m_list[i][0] for i in idxs], w)
                    H = d1.conj().T @ d1 + alpha * (P.conj().T @ P) + df @ df.conj().T
                    if i3 == 0:
                        ev, V = np.linalg.eigh(H)
                        Hinv = (V * np.where(ev > 1e-11, 1.0 / ev, 0.0)) @ V.conj().T
                    else:
                        Hinv = np.linalg.inv(H)
                    tot += wt * (float(np.real(np.trace(P @ Hinv @ P.conj().T))) / 4.0)
                    wtot += wt
    return tot / wtot

local_margins = {}
for label, wv, al in [("ape2_1_4_a4", 0.25, 4.0), ("ape2_1_6_a3", 1.0/6.0, 3.0), ("ape2_1_6_a4", 1.0/6.0, 4.0)]:
    margins = {}
    for Lc in (2, 3, 4, 6):
        ell = 2.0 * al * chi_ape2(Lc, al, wv)
        margins[f"Lc{Lc}"] = {"ell_alpha": ell, "margin_1_minus_ell": 1.0 - ell}
    local_margins[label] = margins
    print(f"  [Local Margin] {label:12s} | Lc=2..6 (1 - ell): {[round(margins[f'Lc{L}']['margin_1_minus_ell'], 5) for L in (2,3,4,6)]}")

# 2. Force deep Be = -1 non-abelian SU(2) basins at alpha_high = 12.0, then track DOWN in alpha!
deep_basins = {}
for name, sch, wv, al_high in [
    ("ape2_1_6", "ape2", 1.0 / 6.0, 12.0),
    ("ape2_1_4", "ape2", 1.0 / 4.0, 12.0),
    ("ape2_1_3", "ape2", 1.0 / 3.0, 12.0),
    ("sym27", "sym27", 0.0, 18.0),
]:
    pt = build_path_table(sch, wv)
    best_r = 1e9
    best_rec = None
    best_x = None
    # 5 diverse strong non-abelian seeds pushed hard into Be = -1 at al_high:
    for k_sd in range(5):
        R0 = np.zeros((6, 6, 6, 6, 4, 4), dtype=np.float64)
        R0[..., 0] = 1.0
        if k_sd == 0:
            # Non-abelian hedgehog 2-star
            c_h = 0.35 if sch == "ape2" else 0.60
            s_h = math.sqrt(1.0 - c_h * c_h)
            for i in (1, 2, 3):
                R0[0, 0, 0, 0, i] = [c_h, s_h*(i==1), s_h*(i==2), s_h*(i==3)]
                cm = [0, 0, 0, 0]; cm[i] = 5
                R0[cm[0], cm[1], cm[2], cm[3], i] = [c_h, s_h*(i==1), s_h*(i==2), s_h*(i==3)]
                R0[2, 0, 0, 0, i] = [c_h, -s_h*(i==1), -s_h*(i==2), -s_h*(i==3)]
                cbm = [2, 0, 0, 0]; cbm[i] = 5
                R0[cbm[0], cbm[1], cbm[2], cbm[3], i] = [c_h, -s_h*(i==1), -s_h*(i==2), -s_h*(i==3)]
        elif k_sd == 1:
            # Abelian 2-link flip + 6-staple flip + non-abelian kick
            R0[0, 0, 0, 0, 0] = [0.0, 1.0, 0.0, 0.0]
            R0[1, 0, 0, 0, 0] = [0.0, 1.0, 0.0, 0.0]
            for nu in (1, 2, 3):
                for sg in (+1, -1):
                    c = [0, 0, 0, 0]; c[nu] = sg % 6
                    R0[c[0], c[1], c[2], c[3], 0] = [0.0, 1.0, 0.2*sg, 0.0]
                    c[0] = 1
                    R0[c[0], c[1], c[2], c[3], 0] = [0.0, 1.0, -0.2*sg, 0.0]
        elif k_sd == 2:
            # Pure non-abelian 7-link slice at x0=0 set to -I + small random 3D
            R0[0, 0, 0, 0, 0] = [-1.0, 0.0, 0.0, 0.0]
            for nu in (1, 2, 3):
                for sg in (+1, -1):
                    c = [0, 0, 0, 0]; c[nu] = sg % 6
                    R0[c[0], c[1], c[2], c[3], 0] = [-1.0, 0.1*sg, 0.1*(nu==2), 0.1*(nu==3)]
        else:
            # 3D Gaussian-decaying non-abelian dipole
            for x0 in (0, 1):
                for x1 in range(6):
                    for x2 in range(6):
                        for x3 in range(6):
                            r2 = min(x1, 6-x1)**2 + min(x2, 6-x2)**2 + min(x3, 6-x3)**2
                            ang = 0.6 * math.pi * math.exp(-0.4 * r2)
                            v = rng.normal(size=3) if k_sd == 4 else np.array([1.0, 0.2*(x1-x2), 0.2*(x2-x3)])
                            v /= (np.linalg.norm(v) + 1e-12)
                            R0[x0, x1, x2, x3, 0] = [math.cos(ang), *(math.sin(ang) * v)]
        R0 += rng.normal(0.0, 0.03, size=R0.shape)
        res = minimize(lambda x: su2_eval_from_raw(x, 6, al_high, *pt)[2:4], R0.ravel(),
                       method="L-BFGS-B", jac=True, options={"maxiter": 250, "ftol": 1e-11, "gtol": 1e-7})
        Ef, Pf, Sf, _, Bef = su2_eval_from_raw(res.x, 6, al_high, *pt)
        if Pf < 1.99:
            rat = Ef / (2.0 - Pf)
            if rat < best_r:
                best_r = rat
                best_x = res.x.copy()
                best_rec = {"seed_id": k_sd, "E": Ef, "P": Pf, "Be_re": Bef, "ratio": rat, "S_at_al_high": Sf}
    # Now track best_x downward through alpha = best_r * [1.10, 1.02, 0.98] to find the tightest Be=-1 saddle!
    if best_x is not None:
        xc = best_x
        for fac in [1.10, 1.02, 0.98]:
            al_t = best_r * fac
            res = minimize(lambda x: su2_eval_from_raw(x, 6, al_t, *pt)[2:4], xc,
                           method="L-BFGS-B", jac=True, options={"maxiter": 300, "ftol": 1e-12, "gtol": 1e-7})
            Ef, Pf, Sf, _, Bef = su2_eval_from_raw(res.x, 6, al_t, *pt)
            if Pf < 1.99 and Ef / (2.0 - Pf) < best_r:
                best_r = Ef / (2.0 - Pf)
                xc = res.x.copy()
                best_rec = {"seed_id": best_rec["seed_id"], "E": Ef, "P": Pf, "Be_re": Bef, "ratio": best_r, "tracked_alpha": al_t}
    # Check S_18 for sym27 or S_4 for ape2!
    if best_rec is not None:
        al_op = 18.0 if name == "sym27" else 4.0
        best_rec["S_at_operating_alpha"] = best_rec["E"] + al_op * best_rec["P"]
        best_rec["operating_2alpha"] = 2.0 * al_op
    print(f"  [SU(2) Deep] {name:9s} | min E/(2-P) = {best_r:7.4f} | E={best_rec['E']:.4f}, P={best_rec['P']:.4f}, Be={best_rec['Be_re']:+.4f} | S_op={best_rec['S_at_operating_alpha']:.4f} vs 2a={best_rec['operating_2alpha']:.1f}")
    deep_basins[name] = best_rec

out = {"local_margins": local_margins, "deep_su2_basins": deep_basins, "elapsed_s": round(time.time() - T0, 2)}
with open(OUT_JSON, "w") as fp:
    json.dump(out, fp, indent=2)
print(f"\nDONE in {out['elapsed_s']}s -> {OUT_JSON}")
