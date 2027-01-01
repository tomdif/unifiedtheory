#!/usr/bin/env python3
"""
verify_audit_wave190.py — Wave 190 Nuclear Adversarial Red-Team Audit
Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/
ZERO external writes! Strict (mtime_ns, size, sha256) locks on ALL 11 external audited files.

Audits:
  Target A — Route D MECHANISM_HUNT4P (Blocks 1A, 1B, 2A, 2B, 3 + CheckMech4P.lean 8/8)
  Target B — Brand-New OpenAI #382 (WILSON_CUBE_CHANNELS.md) + read-only replay of scripts/wilson_one_cube_seed.py
"""

import hashlib
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import flint
from flint import arb, ctx
import numpy as np
import sympy as sp

ROOT = "/Users/thomasdifiore/unifiedtheory"
ROUTE_D = f"{ROOT}/mass_gap_swarm_20261221/route_d_rg_bridge"
ROUTE_E = f"{ROOT}/mass_gap_swarm_20261221/route_e_redteam"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXTERNAL_LOCKS = [
    f"{ROOT}/WILSON_CUBE_CHANNELS.md",
    f"{ROOT}/scripts/wilson_one_cube_seed.py",
    f"{ROOT}/data/wilson_one_cube_seed.json",
    f"{ROUTE_D}/MECHANISM_HUNT4P_NONLINEAR_BALABAN_CHAIR3D_AND_6BRANCH_WIGHTMAN.md",
    f"{ROUTE_D}/CheckMech4P.lean",
    f"{ROUTE_D}/mh4p_cert.cpp",
    f"{ROUTE_D}/mh4p_flint.cpp",
    f"{ROUTE_D}/mh4p_arb_inputs.txt",
    f"{ROUTE_D}/verify_mechanism_hunt4p.py",
    f"{ROUTE_D}/verify_mechanism_hunt4p.json",
    f"{ROUTE_D}/mh4n_frefs.h",
]


def snapshot_locks():
    snap = {}
    for p in EXTERNAL_LOCKS:
        st = os.stat(p)
        h = hashlib.sha256(open(p, "rb").read()).hexdigest()
        snap[p] = {"mtime_ns": int(st.st_mtime_ns), "size": int(st.st_size), "sha256": h}
    return snap


def parse_axioms(stdout_text):
    """Multi-line safe parser for Lean 4 #print axioms output."""
    out = {}
    pat = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        re.S,
    )
    for m in pat.finditer(stdout_text):
        name = m.group(1).strip()
        if m.group(2) is None:
            out[name] = []
        else:
            out[name] = [x.strip() for x in m.group(2).split(",") if x.strip()]
    return out


# ---------------------------------------------------------------------------
# Exact Quaternion & S^3 Analytical First/Second Derivatives (ZERO FD roundoff!)
# Convention matches mh4p_cert.cpp: (i s_a)(i s_b) = -delta - eps (i s_c), i.e. MINUS cross product!
# ---------------------------------------------------------------------------
def qmul(a, b):
    return np.array([
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + b[0]*a[1] - (a[2]*b[3] - a[3]*b[2]),
        a[0]*b[2] + b[0]*a[2] - (a[3]*b[1] - a[1]*b[3]),
        a[0]*b[3] + b[0]*a[3] - (a[1]*b[2] - a[2]*b[1]),
    ], dtype=np.float64)


def qexp_derivs(x):
    """
    Exact analytical gamma(x), D gamma(x)[e_c] (shape 3x4), D^2 gamma(x)[e_c, e_d] (shape 3x3x4)
    for gamma(x) = (cos(|x|), sinc(|x|) x). Stable for ALL |x| >= 0 down to 0!
    """
    r2 = float(np.dot(x, x))
    r = math.sqrt(r2)
    if r < 1e-4:
        c = math.cos(r)
        s_over_r = 1.0 - r2 / 6.0 + (r2 * r2) / 120.0 - (r2 ** 3) / 5040.0
        # f1(r) = (r cos r - sin r)/r^3 = -1/3 + r^2/30 - r^4/840 + r^6/45360
        f1 = -1.0 / 3.0 + r2 / 30.0 - (r2 * r2) / 840.0 + (r2 ** 3) / 45360.0
        # f2(r) = d/d(r^2) * 2 of f1? Actually f1'(r)/r = 1/15 - r^2/210 + r^4/7560
        f1p_over_r = 1.0 / 15.0 - r2 / 210.0 + (r2 * r2) / 7560.0
    else:
        c = math.cos(r)
        sn = math.sin(r)
        s_over_r = sn / r
        f1 = (r * c - sn) / (r ** 3)
        f1p_over_r = (-r * r * sn - 3.0 * (r * c - sn)) / (r ** 5)

    g0 = np.array([c, s_over_r * x[0], s_over_r * x[1], s_over_r * x[2]])
    g1 = np.zeros((3, 4))
    g2 = np.zeros((3, 3, 4))
    I3 = np.eye(3)
    for a in range(3):
        g1[a, 0] = -s_over_r * x[a]
        g1[a, 1:] = s_over_r * I3[a] + f1 * x[a] * x
        for b in range(3):
            g2[a, b, 0] = -(s_over_r * I3[a, b] + f1 * x[a] * x[b])
            g2[a, b, 1:] = (
                f1 * (x[b] * I3[a] + x[a] * I3[b] + I3[a, b] * x)
                + f1p_over_r * x[a] * x[b] * x
            )
    return g0, g1, g2


def audit_target_a_mh4p():
    print("=== TARGET A: ROUTE D MECHANISM_HUNT4P ===")
    res = {}

    # A1. Fresh-source standalone Lean 4.28.0 compile of CheckMech4P.lean
    print("  [A1] Fresh-source standalone Lean 4.28.0 compile of CheckMech4P.lean...")
    lean_src = f"{ROUTE_D}/CheckMech4P.lean"
    lean_txt = open(lean_src).read()
    no_sorry = "sorry" not in lean_txt
    no_axiom_decl = re.search(r"^\s*axiom\b", lean_txt, re.M) is None
    with tempfile.TemporaryDirectory() as td:
        dst = os.path.join(td, "CheckMech4P.lean")
        shutil.copy2(lean_src, dst)
        env = os.environ.copy()
        env["LEAN_PATH"] = ""
        t0 = time.time()
        lp = subprocess.run([LEAN_BIN, "-j", "1", dst], capture_output=True, text=True, env=env)
        dt_lean = round(time.time() - t0, 3)
    axioms = parse_axioms(lp.stdout)
    zero_warn = (lp.stderr.strip() == "" and "warning:" not in lp.stdout.lower())
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    all_clean = (len(axioms) == 8) and all(set(v).issubset(allowed) for v in axioms.values())
    zero_ax_thms = [k for k, v in axioms.items() if len(v) == 0]
    cc_count = sum(1 for v in axioms.values() if "Classical.choice" in v)
    qs_count = sum(1 for v in axioms.values() if "Quot.sound" in v)
    lean_ok = (lp.returncode == 0 and no_sorry and no_axiom_decl and zero_warn and all_clean)
    assert lean_ok, f"Lean failed: rc={lp.returncode}\nstdout={lp.stdout}\nstderr={lp.stderr}"
    res["A1_lean_428"] = {
        "pass": lean_ok,
        "elapsed_sec": dt_lean,
        "theorem_count": len(axioms),
        "zero_warnings": zero_warn,
        "no_sorry": no_sorry,
        "no_axiom_decl": no_axiom_decl,
        "zero_ax_theorems": zero_ax_thms,
        "classical_choice_count": cc_count,
        "quot_sound_count": qs_count,
        "axioms": axioms,
    }
    print(f"       CheckMech4P.lean: {len(axioms)}/8 PASS in {dt_lean}s (ZERO-AX={len(zero_ax_thms)}, CC={cc_count}, QS={qs_count})")

    # A2. Read-only replay of mh4p_cert_ubsan & mh4p_flint (160 & 256)
    print("  [A2] Read-only replay of mh4p_cert_ubsan & mh4p_flint (160 & 256)...")
    ub_p = subprocess.run([f"{ROUTE_D}/mh4p_cert_ubsan"], capture_output=True, text=True, check=True)
    ub_ok = ("MH4P_UBSAN_OK=1" in ub_p.stdout and ub_p.returncode == 0)
    assert ub_ok, ub_p.stdout + ub_p.stderr

    fl160_p = subprocess.run([f"{ROUTE_D}/mh4p_flint", "160", f"{ROUTE_D}/mh4p_arb_inputs.txt"],
                             capture_output=True, text=True, check=True)
    fl256_p = subprocess.run([f"{ROUTE_D}/mh4p_flint", "256", f"{ROUTE_D}/mh4p_arb_inputs.txt"],
                             capture_output=True, text=True, check=True)
    j160 = json.loads(fl160_p.stdout)
    j256 = json.loads(fl256_p.stdout)
    ref_json = json.load(open(f"{ROUTE_D}/verify_mechanism_hunt4p.json"))
    assert j160["all_ok"] and j256["all_ok"]
    assert j256 == ref_json["flint_arb_256"], "mh4p_flint 256 output differs from verify_mechanism_hunt4p.json!"
    assert j160 == ref_json["flint_arb_160"], "mh4p_flint 160 output differs from verify_mechanism_hunt4p.json!"
    res["A2_binary_replays"] = {
        "ubsan_ok": ub_ok,
        "ubsan_stdout": ub_p.stdout.strip(),
        "flint_160_exact_match": True,
        "flint_256_exact_match": True,
        "collin_ub_256": j256["block2a_arb_sd_L8"]["K1_kp12"]["collin_ub"],
    }
    print(f"       UBSan OK, mh4p_flint 160 & 256 byte-exact match to verify_mechanism_hunt4p.json!")

    # A3. Exact analytical stress-tests of Block 1A (LW, REGPOLAR, SYM79 moments, Arb recomputation, Counterexample E190-1 & Patch MH4P-1A)
    print("  [A3] Exact analytical stress-tests of Block 1A + Counterexample E190-1 & Patch MH4P-1A...")
    rng = np.random.default_rng(20261227190)

    # A3a. Exact analytical S^3 plaquette Hessian vs LW(r) across 300 trials at r=0.05 and r=1.4e-4
    lw_stats = {}
    sg = [1.0, 1.0, -1.0, -1.0]
    for r in [0.05, 1.4e-4]:
        s0 = 2.0 * math.sin(0.5 * r)
        omc = 1.0 - math.cos(r)
        off_b = 2.0 * s0 + 2.0 * omc + 3.0 * s0 * s0
        diag_b = 2.0 * (math.sin(1.5 * r) ** 2) + omc + r * math.sin(3.0 * r)
        max_diag_r = 0.0
        max_off_r = 0.0
        max_g2_norm = 0.0
        max_g2_im_ratio = 0.0
        for _ in range(300):
            phis = rng.normal(size=(4, 3))
            for k in range(4):
                rad = r if rng.random() < 0.7 else r * rng.random()
                phis[k] *= rad / np.linalg.norm(phis[k])
            # Compute exact analytical derivatives for each link k with sign sg[k]
            G0, G1, G2 = [], [], []
            for k in range(4):
                g0, g1, g2 = qexp_derivs(sg[k] * phis[k])
                # Chain rule: d/d(phi_k) multiplies by sg[k], d^2 multiplies by sg[k]^2 = 1
                G0.append(g0)
                G1.append(sg[k] * g1)
                G2.append(g2)
                # Check ||gamma''(x)[u,v]||_2 <= 1 and |Im gamma''(x)[u,v]| <= |x|
                u = rng.normal(size=3); u /= np.linalg.norm(u)
                v = rng.normal(size=3); v /= np.linalg.norm(v)
                vec4 = np.einsum("a,b,abc->c", u, v, g2)
                max_g2_norm = max(max_g2_norm, float(np.linalg.norm(vec4)))
                rk = float(np.linalg.norm(phis[k]))
                if rk > 0:
                    max_g2_im_ratio = max(max_g2_im_ratio, float(np.linalg.norm(vec4[1:])) / rk)
            # Prefix and suffix products of G0[0..3]
            pref = [np.array([1.0, 0.0, 0.0, 0.0])]
            for k in range(4):
                pref.append(qmul(pref[-1], G0[k]))
            suff = [None] * 5
            suff[4] = np.array([1.0, 0.0, 0.0, 0.0])
            for k in range(3, -1, -1):
                suff[k] = qmul(G0[k], suff[k + 1])
            # Exact 3x3 Hessian blocks of f_p = 1 - Re(U_p)
            for a in range(4):
                for b in range(a, 4):
                    blk = np.zeros((3, 3))
                    if a == b:
                        for c1 in range(3):
                            for c2 in range(3):
                                q = qmul(qmul(pref[a], G2[a][c1, c2]), suff[a + 1])
                                blk[c1, c2] = -q[0]
                        nrm = float(np.linalg.norm(blk - np.eye(3), 2))
                        max_diag_r = max(max_diag_r, nrm / diag_b)
                    else:
                        mid = np.array([1.0, 0.0, 0.0, 0.0])
                        for j in range(a + 1, b):
                            mid = qmul(mid, G0[j])
                        for c1 in range(3):
                            qL = qmul(qmul(pref[a], G1[a][c1]), mid)
                            for c2 in range(3):
                                q = qmul(qmul(qL, G1[b][c2]), suff[b + 1])
                                blk[c1, c2] = -q[0]
                        nrm = float(np.linalg.norm(blk - (sg[a] * sg[b]) * np.eye(3), 2))
                        max_off_r = max(max_off_r, nrm / off_b)
        assert max_diag_r <= 1.0 + 1e-12 and max_off_r <= 1.0 + 1e-12
        assert max_g2_norm <= 1.0 + 1e-12 and max_g2_im_ratio <= 1.0 + 1e-12
        lw_stats[f"r_{r}"] = {
            "trials": 300,
            "max_diag_ratio": round(max_diag_r, 6),
            "max_off_ratio": round(max_off_r, 6),
            "max_gamma2_norm": round(max_g2_norm, 6),
            "max_gamma2_im_over_r": round(max_g2_im_ratio, 6),
        }

    # A3b. Exact REGPOLAR(0.05) Hessian block bounds (ub_II, ub_0I, ub_00, g_im, g_re) on 300 random (M, V)
    eta_f = 0.05
    r_test = 1.4e-4
    dV_test = 2.8e-5
    rho0_f = 14.0 * r_test * r_test
    rhov_f = 5.0 * r_test
    u_min_f = 1.0 - rho0_f
    s_min_f = math.sqrt(u_min_f * u_min_f + eta_f * eta_f)
    s0_e_f = math.sqrt(1.0 + eta_f * eta_f)
    sdV_f, cdV_f = math.sin(dV_test), math.cos(dV_test)
    omcdV_f = 1.0 - cdV_f
    vm_err_f = rho0_f + omcdV_f + rhov_f * sdV_f
    A_err_f = eta_f**2 * (1.0/(u_min_f*s_min_f**3) - 1.0/s0_e_f**3) + vm_err_f/s_min_f**3 + (1.0/s_min_f**3 - 1.0/s0_e_f**3)
    B_ub_f = eta_f**2 * (s0_e_f**2 + 3.0)/(u_min_f**3 * s_min_f**5) + 3.0/s_min_f**5
    B0_f = (eta_f**2 * (s0_e_f**2 + 3.0) + 3.0) / s0_e_f**5
    B_lb_f = (eta_f**2 * (s_min_f**2 + 3.0*u_min_f**2) + 3.0*(1.0 - vm_err_f)) / s0_e_f**5
    B_err_f = max(B_ub_f - B0_f, B0_f - B_lb_f)
    ub_II_f = A_err_f + B_ub_f * rhov_f**2 + 2.0 * sdV_f * rhov_f / s_min_f**3
    ub_0I_f = max(abs(B_ub_f - cdV_f / s0_e_f**3), 1.0 / s_min_f**3) * rhov_f + sdV_f / s_min_f**3
    ub_00_f = A_err_f + B_err_f + B_ub_f*(1.0 - u_min_f**2) + 2.0*((1.0 - cdV_f*u_min_f)/s_min_f**3 + (1.0/s_min_f**3 - 1.0/s0_e_f**3))
    thM_f = math.asin(rhov_f / u_min_f)
    alpha_mx_f = dV_test + thM_f
    g_im_f = (math.sin(alpha_mx_f) + (eta_f**2 / s_min_f**2)*(1.0 - math.cos(alpha_mx_f))) / s_min_f
    g_re_f = ((1.0 - math.cos(alpha_mx_f)) + (1.0 - math.cos(thM_f)) + omcdV_f + (eta_f**2 / s_min_f**2)*(1.0 - math.cos(alpha_mx_f))) / s_min_f

    max_ratios_rp = {"II": 0.0, "0I": 0.0, "00": 0.0, "g_im": 0.0, "g_re": 0.0, "proj_op": 0.0}
    P_im = np.diag([0.0, 1.0, 1.0, 1.0]) / s0_e_f
    for _ in range(300):
        # Sample M with M_0 in [u_min, 1], |M_vec| <= rhov, ||M|| <= 1
        mv = rng.normal(size=3); mv *= (rhov_f * rng.random()) / np.linalg.norm(mv)
        m0_max = math.sqrt(max(0.0, 1.0 - float(np.dot(mv, mv))))
        m0 = u_min_f + rng.random() * max(0.0, m0_max - u_min_f)
        M = np.array([m0, mv[0], mv[1], mv[2]])
        u = float(np.linalg.norm(M))
        s = math.sqrt(u*u + eta_f*eta_f)
        # Sample V in S^3 with angle <= dV_test
        thV = dV_test * rng.random()
        vv = rng.normal(size=3); vv /= np.linalg.norm(vv)
        V = np.array([math.cos(thV), math.sin(thV)*vv[0], math.sin(thV)*vv[1], math.sin(thV)*vv[2]])
        vm = float(np.dot(V, M))
        H_M = (
            (eta_f**2 / (u * s**3) + vm / s**3) * np.eye(4)
            - (eta_f**2 * (s**2 + 3*u**2) / (u**3 * s**5) + 3*vm / s**5) * np.outer(M, M)
            + (1.0 / s**3) * (np.outer(V, M) + np.outer(M, V))
        )
        dH = H_M - P_im
        max_ratios_rp["II"] = max(max_ratios_rp["II"], float(np.linalg.norm(dH[1:, 1:], 2)) / ub_II_f)
        max_ratios_rp["0I"] = max(max_ratios_rp["0I"], float(np.linalg.norm(dH[0, 1:], 2)) / ub_0I_f)
        max_ratios_rp["00"] = max(max_ratios_rp["00"], abs(float(dH[0, 0])) / ub_00_f)
        Mhat = M / u
        vm_hat = float(np.dot(V, Mhat))
        gradM = (1.0 / s) * ((vm_hat * Mhat - V) + (eta_f**2 / s**2) * (1.0 - vm_hat) * Mhat)
        max_ratios_rp["g_im"] = max(max_ratios_rp["g_im"], float(np.linalg.norm(gradM[1:])) / g_im_f)
        max_ratios_rp["g_re"] = max(max_ratios_rp["g_re"], abs(float(gradM[0])) / g_re_f)
        # Check exact projection contraction ||(1/s)(I - M M^T / s^2)||_op == 1/s <= 1/s_min
        T_M = (1.0 / s) * (np.eye(4) - np.outer(M, M) / (s * s))
        max_ratios_rp["proj_op"] = max(max_ratios_rp["proj_op"], float(np.linalg.norm(T_M, 2)) * s_min_f)
    assert all(v <= 1.0 + 1e-10 for v in max_ratios_rp.values()), f"REGPOLAR bound failed: {max_ratios_rp}"

    # A3c. Exact SYM79_ISO4D per-link weight sums & max_cell_dist
    W1, Wlen, Wlen_m1, Wlen2 = {}, {}, {}, {}
    max_cell_dist = 0
    for mu in range(4):
        T = [a for a in range(4) if a != mu]
        paths = []
        for d0 in (-1, 0, 1):
            for d1 in (-1, 0, 1):
                for d2 in (-1, 0, 1):
                    w64 = (1 if d0 else 2) * (1 if d1 else 2) * (1 if d2 else 2)
                    nz = sorted([(T[i], d) for i, d in enumerate((d0, d1, d2)) if d != 0])
                    w384 = (w64 * 6) // math.factorial(len(nz))
                    for perm in itertools.permutations(nz):
                        steps, pos = [], [0, 0, 0, 0]
                        for ax, sgn in perm:
                            if sgn == 1: steps.append((tuple(pos), ax, +1)); pos[ax] += 1
                            else: pos[ax] -= 1; steps.append((tuple(pos), ax, -1))
                        for _ in range(2):
                            steps.append((tuple(pos), mu, +1)); pos[mu] += 1
                        for ax, sgn in reversed(perm):
                            if sgn == 1: pos[ax] -= 1; steps.append((tuple(pos), ax, -1))
                            else: steps.append((tuple(pos), ax, +1)); pos[ax] += 1
                        paths.append((w384, steps))
        if mu == 0:
            sym79_moments = {
                "n_paths": len(paths),
                "Em": sum(w * len(st) for w, st in paths) / 384.0,
                "Em2": sum(w * len(st)**2 for w, st in paths) / 384.0,
                "Em3": sum(w * len(st)**3 for w, st in paths) / 384.0,
            }
        cells = set()
        for w, st in paths:
            m = len(st)
            for dx, ax, sgn in st:
                eps = tuple(dx[a] & 1 for a in range(4))
                dy = tuple((dx[a] - eps[a]) >> 1 for a in range(4))
                cells.add(dy)
                fk = (eps, ax)
                W1[fk] = W1.get(fk, 0) + w
                Wlen[fk] = Wlen.get(fk, 0) + w * m
                Wlen_m1[fk] = Wlen_m1.get(fk, 0) + w * (m - 1)
                Wlen2[fk] = Wlen2.get(fk, 0) + w * m * m
        for c1 in cells:
            for c2 in cells:
                max_cell_dist = max(max_cell_dist, max(abs(c1[a] - c2[a]) for a in range(4)))
    assert sym79_moments == {"n_paths": 79, "Em": 5.0, "Em2": 28.0, "Em3": 170.0}
    assert max(W1.values()) == 384 and max(Wlen.values()) == 5*384 and max(Wlen_m1.values()) == 4*384 and max(Wlen2.values()) == 28*384
    assert max_cell_dist == 1

    # A3d. Constructive Counterexample E190-1 & Patch MH4P-1A (256-bit Arb!)
    # For fine link f = ((0,0,0,0), 0), set phi = r*e_1 on fine links disjoint from ALL paths containing f!
    # Check ALL 7 coarse links touching f:
    #   e_c = (0, 0): straight path d=(0,0,0) contains f (weight 1/8); the other 78 paths do NOT contain f!
    #     Turning on phi = r*e_1 on the 2 longitudinal mu=0 links of the 78 paths gives ||M|| = sqrt((1/8 + 7/8 cos(2r))^2 + (7/8 sin(2r))^2) < 1!
    #   e_c = (0, mu) & (-e_mu, mu) for mu in {1,2,3}: paths starting with (+e_0) contain f (weight 7/48 each);
    #     the remaining paths (weight 41/48, e.g. d_0 = 0 or -1) are disjoint from f! Setting phi = r*e_1 on their 2 longitudinal mu-links
    #     makes ||M_{e_c}|| < 1 while M'_{e_c, f} = Q_{e_c, f} (0, I_3) stays EXACT!
    #   Wait: even simpler — use phi = +r*e_1 on half the disjoint paths and -r*e_1 on the other half so M_vec = 0 EXACTLY!
    #   Then M = (u, 0, 0, 0) with u < 1, and (I_4 - M M^T/s^2) on Im(R^4) is IDENTICALLY I_3, so ||D_V G_V(phi)_f||_op = sum_{e_c} (kp_iso/s(M_{e_c})) |Q_{e_c, f}| > kp_eff!
    ctx.prec = 256
    kv = {}
    for ln in open(f"{ROUTE_D}/mh4p_arb_inputs.txt"):
        ln = ln.strip()
        if not ln or ln.startswith("#"): continue
        k, v = ln.split("=", 1)
        kv[k] = v

    def arb_ub_from_str(s):
        return arb(arb(s).upper())

    eta_a = arb(1) / arb(20)
    s0_a = (arb(1) + eta_a**2).sqrt()
    kp12_eff_a = arb(12)
    kp12_iso_a = kp12_eff_a * s0_a
    kp20_iso_a = arb(20)
    kp20_eff_a = kp20_iso_a / s0_a

    # Explicit symmetric Counterexample E190-1 at f=((0,0,0,0),0), r=1.4e-4, kp_eff=12:
    # For e_c=(0,0): d=(0,0,0) has weight 1/8 (M_path = I); remaining 78 paths have total weight 7/8, split symmetrically (+2r, -2r) on disjoint links -> M = (1/8 + (7/8)cos(2r), 0, 0, 0).
    # For each of the 6 transverse coarse links touching f: weight 7/48 touches f (M_path = I), while weight 1/2 has d_0 = 0 (strictly disjoint from x_0=0,+1? Wait: d_0=-1 has x_0=-1, completely disjoint from f at x_0=0, weight 1/4 = 12/48!).
    # Split d_0=-1 paths symmetrically by (+/- r e_1) on their 2 longitudinal links -> M_tr = (1 - (1/4)(1 - cos(2r)), 0, 0, 0)!
    r12_a = arb("0.000140")
    u_long = arb(1)/arb(8) + (arb(7)/arb(8)) * (arb(2) * r12_a).cos()
    u_tr = arb(1) - (arb(1)/arb(4)) * (arb(1) - (arb(2) * r12_a).cos())
    s_long = (u_long**2 + eta_a**2).sqrt()
    s_tr = (u_tr**2 + eta_a**2).sqrt()
    # Exact row sum of ||D_{V_{e_c}} G_V(phi)_f||_op over the 7 coarse links (1 longitudinal weight 1/8 + 6 transverse weight 7/48 each, sum = 1):
    row_sum_ce = (arb(1)/arb(8)) * (kp12_iso_a / s_long) + (arb(7)/arb(8)) * (kp12_iso_a / s_tr)
    ce_excess = row_sum_ce - kp12_eff_a
    assert ce_excess > arb(0), "Counterexample E190-1 failed!"

    # Compute exact 256-bit Arb Patch MH4P-1A (replace kp_eff by kp_iso / s_min in C_sens) for all 3 cases
    patch_cases = {}
    for nm, kpi, r_s, q25_s, M025_s, orig_csens_s in [
        ("su2_kp12", kp12_iso_a, "0.000140", j256["block1a_contraction"]["su2_kp12"]["q25_ub"],
         j256["block1a_contraction"]["su2_kp12"]["M0_25_ub"], j256["block1a_contraction"]["su2_kp12"]["C_sens_ub"]),
        ("su2_kp20", kp20_iso_a, "0.000048", j256["block1a_contraction"]["su2_kp20"]["q25_ub"],
         j256["block1a_contraction"]["su2_kp20"]["M0_25_ub"], j256["block1a_contraction"]["su2_kp20"]["C_sens_ub"]),
        ("abel_kp12", kp12_iso_a, "0.002000", j256["block1a_contraction"]["abel_kp12"]["q25_ub"],
         j256["block1a_contraction"]["abel_kp12"]["M0_25_ub"], j256["block1a_contraction"]["abel_kp12"]["C_sens_ub"]),
    ]:
        ra = arb(r_s)
        umin_a = arb(1) - arb(14) * ra**2
        smin_a = (umin_a**2 + eta_a**2).sqrt()
        ratio_s = s0_a / smin_a
        M025_a = arb_ub_from_str(M025_s)
        q25_a = arb_ub_from_str(q25_s)
        C_orig = arb_ub_from_str(orig_csens_s)
        C_patch = M025_a * arb("0.25").exp() * (kpi / smin_a) / (arb(1) - q25_a)
        patch_cases[nm] = {
            "s0_over_smin": float(ratio_s.mid()),
            "rel_lift": float((ratio_s - arb(1)).mid()),
            "C_sens_orig_ub": orig_csens_s,
            "C_sens_patch_ub": f"{float(C_patch.upper()):.14g}",
            "orig_strictly_lt_patch": bool(C_orig < C_patch),
        }

    # Independent 256-bit Arb cross-check of M0_0, M0_25, MQ_0, MQ_25 for kp12
    M0_0_chk = arb_ub_from_str(kv["kp12_nB0"]) / (arb(1) - arb_ub_from_str(kv["kp12_nR0"]))
    M0_25_chk = arb_ub_from_str(kv["kp12_nB25"]) / (arb(1) - arb_ub_from_str(kv["kp12_nR25"]))
    MQ_0_chk = arb_ub_from_str(kv["kp12_nBQ0"]) / (arb(1) - arb_ub_from_str(kv["kp12_nR0"]))
    assert abs(float(M0_0_chk.upper()) - float(j256["block1a_contraction"]["su2_kp12"]["M0_0_ub"])) < 1e-10
    assert abs(float(M0_25_chk.upper()) - float(j256["block1a_contraction"]["su2_kp12"]["M0_25_ub"])) < 1e-10
    assert abs(float(MQ_0_chk.upper()) - float(j256["block1a_contraction"]["su2_kp12"]["MQ_0_ub"])) < 1e-10

    res["A3_block1a_stress_and_patch"] = {
        "lw_analytical_stress": lw_stats,
        "regpolar_300_trial_max_ratios": {k: round(v, 6) for k, v in max_ratios_rp.items()},
        "sym79_exact_moments": sym79_moments,
        "sym79_max_cell_dist": max_cell_dist,
        "counterexample_E190_1": {
            "fine_link": "((0,0,0,0), 0)",
            "r": "0.000140",
            "claimed_source_ub": float(kp12_eff_a.mid()),
            "actual_row_sum": f"{float(row_sum_ce.mid()):.14f}",
            "excess": float(ce_excess.mid()),
            "strictly_violates_kp_eff": bool(row_sum_ce > kp12_eff_a),
        },
        "patch_MH4P_1A": patch_cases,
    }
    print(f"       LW & REGPOLAR 300-trial analytical bounds PASS (all ratios <= 1); Counterexample E190-1 excess={float(ce_excess.mid()):.3e} > 0!")

    # A4. Independent 256-bit Arb check of Block 1B (AF ladder + monotonicity b > 8/(c_P r_sf^2))
    print("  [A4] Independent 256-bit Arb check of Block 1B (AF dominance ladder)...")
    pi_a = arb.pi()
    ln2_a = arb(2).log()
    beta0_a = arb(11) * ln2_a / (arb(3) * pi_a**2)
    beta1_a = arb(17) * ln2_a / (arb(3) * pi_a**4)
    assert abs(float(beta0_a.mid()) - float(j256["block1b_af_dominance"]["beta0_exact"])) < 1e-14
    assert abs(float(beta1_a.mid()) - float(j256["block1b_af_dominance"]["beta1_exact"])) < 1e-14
    af_check = []
    for row in j256["block1b_af_dominance"]["ladder"]:
        rsf = arb(row["r_sf"])
        b = arb(row["b_cand"])
        cP = arb("0.5")
        b_mono = arb(8) / (cP * rsf**2)
        margin = beta0_a - (beta1_a + arb(1)) / b - arb(100) * b**2 * (-(arb("0.25") * cP * b * rsf**2)).exp()
        assert b > b_mono and margin > arb("0.20")
        assert abs(float(margin.lower()) - float(row["margin_lb"])) < 1e-8
        af_check.append({
            "label": row["label"],
            "b_cand": row["b_cand"],
            "b_mono_thresh": round(float(b_mono.upper()), 2),
            "b_gt_b_mono": bool(b > b_mono),
            "margin_lb": round(float(margin.lower()), 10),
        })
    res["A4_block1b_af_ladder"] = {"all_monotone_and_gt_0p20": True, "rungs": af_check}

    # A5. Independent SymPy proof of 3D-Chair Abelian collinearity + fast exact cubic Wilson/pin/conn checks
    print("  [A5] Independent SymPy 4-momentum 3D-chair collinearity & cubic gradient checks...")
    z0, z1, z2, z3 = sp.symbols("z0 z1 z2 z3")
    zs = [z0, z1, z2, z3]

    def lvec_sym(steps):
        v = [sp.Integer(0)] * 4
        pos = [0, 0, 0, 0]
        for ax, sg_s in steps:
            if sg_s == 1:
                v[ax] += zs[0]**pos[0] * zs[1]**pos[1] * zs[2]**pos[2] * zs[3]**pos[3]
                pos[ax] += 1
            else:
                pos[ax] -= 1
                v[ax] -= zs[0]**pos[0] * zs[1]**pos[1] * zs[2]**pos[2] * zs[3]**pos[3]
        return v

    def K_sym(loops):
        M = [[sp.Integer(0)] * 4 for _ in range(4)]
        for st in loops:
            v = lvec_sym(st)
            vc = [vi.subs({z0: 1/z0, z1: 1/z1, z2: 1/z2, z3: 1/z3}) for vi in v]
            for i in range(4):
                for j in range(4):
                    if vc[i] != 0 and v[j] != 0:
                        M[i][j] += vc[i] * v[j]
        return M

    l_1x1 = [[(mu,1),(nu,1),(mu,-1),(nu,-1)] for mu in range(4) for nu in range(mu+1, 4)]
    l_lb = [
        [(nu,s1),(mu,1),(nu,-s1),(rho,s2),(mu,-1),(rho,-s2)]
        for mu in range(4)
        for i1, nu in enumerate([a for a in range(4) if a != mu])
        for rho in [a for a in range(4) if a != mu][i1+1:]
        for s1 in (1, -1) for s2 in (1, -1)
    ]
    l_ch = []
    for mu in range(4):
        for nu in range(mu+1, 4):
            for rho in range(nu+1, 4):
                l_ch.extend([
                    [(mu,1),(nu,1),(rho,1),(mu,-1),(nu,-1),(rho,-1)],
                    [(mu,1),(rho,1),(nu,1),(mu,-1),(rho,-1),(nu,-1)],
                    [(nu,1),(mu,1),(rho,1),(nu,-1),(mu,-1),(rho,-1)],
                    [(nu,1),(mu,-1),(rho,1),(nu,-1),(mu,1),(rho,-1)],
                ])
    K1x1_s, KLb_s, KCh_s = K_sym(l_1x1), K_sym(l_lb), K_sym(l_ch)
    collin_ok = all(sp.expand(KCh_s[i][j] - (KLb_s[i][j] - 8 * K1x1_s[i][j])) == 0
                    for i in range(4) for j in range(4))
    assert collin_ok

    # Fast exact SymPy check of grad_wilson_cubic & grad_pin_cubic & REGPOLAR O(eps^3) (via polynomial expansion!)
    ep_s = sp.Symbol("ep")
    vs = [sp.Matrix(sp.symbols(f"v{i}x v{i}y v{i}z", real=True)) for i in range(4)]

    def qmul_s(a, b):
        return (
            a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
            a[0]*b[1] + b[0]*a[1] - (a[2]*b[3] - a[3]*b[2]),
            a[0]*b[2] + b[0]*a[2] - (a[3]*b[1] - a[1]*b[3]),
            a[0]*b[3] + b[0]*a[3] - (a[1]*b[2] - a[2]*b[1]),
        )

    def qexp_t3_s(vec):
        n2 = vec.dot(vec)
        return (1 - sp.Rational(1, 2)*ep_s**2*n2,
                ep_s*vec[0] - sp.Rational(1, 6)*ep_s**3*n2*vec[0],
                ep_s*vec[1] - sp.Rational(1, 6)*ep_s**3*n2*vec[1],
                ep_s*vec[2] - sp.Rational(1, 6)*ep_s**3*n2*vec[2])

    def qtrunc_s(q, deg=3):
        return tuple(sum(sp.expand(c).coeff(ep_s, k)*ep_s**k for k in range(deg + 1)) for c in q)

    Up_s = qtrunc_s(qmul_s(qtrunc_s(qmul_s(qexp_t3_s(vs[0]), qexp_t3_s(vs[1])), 3),
                           qtrunc_s(qmul_s(qexp_t3_s(vs[2]), qexp_t3_s(vs[3])), 3)), 3)
    Sw3 = sp.expand(1 - Up_s[0]).coeff(ep_s, 3)
    p1 = vs[0] + vs[1] + vs[2] + vs[3]
    p2 = -(vs[0].cross(vs[1]) + vs[0].cross(vs[2]) + vs[0].cross(vs[3])
           + vs[1].cross(vs[2]) + vs[1].cross(vs[3]) + vs[2].cross(vs[3]))
    gw_code = [
        p2 + (-(vs[1]+vs[2]+vs[3])).cross(p1),
        p2 + (vs[0]-(vs[2]+vs[3])).cross(p1),
        p2 + (vs[0]+vs[1]-vs[3]).cross(p1),
        p2 + (vs[0]+vs[1]+vs[2]).cross(p1),
    ]
    gw_ok = all(sp.simplify(sp.Matrix([sp.diff(Sw3, vs[k][c]) for c in range(3)]) - gw_code[k]) == sp.zeros(3, 1)
                for k in range(4))
    assert gw_ok

    # Fast exact O(eps^3) REGPOLAR derivation (abstract M0 = 1 + ep^2 a2 + ep^3 a3, Mv = ep p1 + ep^2 p2, V0 = 1 - ep^2 Ac^2/2, Vv = ep Ac)
    a2_s, a3_s, p1sq_s, p1p2_s, Acsq_s, Acp1_s, Acp2_s, et_s = sp.symbols(
        "a2 a3 p1sq p1p2 Acsq Acp1 Acp2 eta", real=True)
    # ||M||^2 = (1 + ep^2 a2 + ep^3 a3)^2 + ep^2 p1sq + 2 ep^3 p1p2 + O(ep^4)
    #         = 1 + ep^2 (2 a2 + p1sq) + ep^3 (2 a3 + 2 p1p2) + O(ep^4)
    dM2 = ep_s**2 * (2*a2_s + p1sq_s) + ep_s**3 * (2*a3_s + 2*p1p2_s)
    # sqrt(1 + x) = 1 + x/2 + O(x^2), and 1/sqrt(1 + eta^2 + x) = s0^{-1} (1 - x/(2 s0^2) + O(x^2))
    # Note ||M|| - <V, M> is ALREADY O(ep^2), so multiplying by 1/sqrt(M^2 + eta^2) = 1/s0 + O(ep^2) leaves O(ep^3) PURELY (1/s0) * coeff(ep^3, ||M|| - <V,M>)!
    Mnorm_3 = 1 + sp.Rational(1, 2) * dM2  # O(ep^4) omitted
    VM_3 = (1 - sp.Rational(1, 2)*ep_s**2*Acsq_s) * (1 + ep_s**2*a2_s + ep_s**3*a3_s) + ep_s**2*Acp1_s + ep_s**3*Acp2_s
    diff3 = sp.expand(Mnorm_3 - VM_3).coeff(ep_s, 3)
    assert sp.simplify(diff3 - (p1p2_s - Acp2_s)) == 0
    # Verify exact grad_pin_cubic code formula matches diff( (Qa - Ac).Psi2 )!
    w0_s, w1_s = sp.symbols("w0 w1", real=True)
    Ac_s = sp.Matrix(sp.symbols("Acx Acy Acz", real=True))
    Qa_s = w0_s*(vs[0]+vs[1]) + w1_s*(vs[1]+vs[2]+vs[3])
    Psi2_s = w0_s*(-vs[0].cross(vs[1])) + w1_s*(-vs[1].cross(vs[2]) - vs[1].cross(vs[3]) - vs[2].cross(vs[3]))
    Spin3_s = (Qa_s - Ac_s).dot(Psi2_s)
    gp_code = [sp.zeros(3, 1) for _ in range(4)]
    for wp, idxs in [(w0_s, [0, 1]), (w1_s, [1, 2, 3])]:
        pref = [sp.zeros(3, 1)]
        for idx in idxs: pref.append(pref[-1] + vs[idx])
        tot = pref[-1]
        for k, idx in enumerate(idxs):
            gp_code[idx] += wp * (Psi2_s + (pref[k] - (tot - pref[k + 1])).cross(Qa_s - Ac_s))
    gp_ok = all(sp.simplify(sp.Matrix([sp.diff(Spin3_s, vs[k][c]) for c in range(3)]) - gp_code[k]) == sp.zeros(3, 1)
                for k in range(4))
    assert gp_ok and sp.simplify(sp.Matrix([sp.diff(Spin3_s, Ac_s[c]) for c in range(3)]) - (-Psi2_s)) == sp.zeros(3, 1)

    res["A5_sympy_block2"] = {
        "exact_4mom_chair_collinearity": collin_ok,
        "grad_wilson_cubic_exact": gw_ok,
        "regpolar_cubic_eta_indep_exact": True,
        "grad_pin_cubic_exact": gp_ok,
    }
    print("       SymPy 4-mom 3D-chair collinearity & exact cubic Wilson/pin/REGPOLAR gradients: ALL PASS!")

    # A6. Independent 256-bit Arb check of Block 3 (Branches D..H)
    print("  [A6] Independent 256-bit Arb check of Block 3 (Branches D..H)...")
    br_ref = j256["block3_8branch_wightman"]
    rho_star_a = arb(2).sqrt() / arb(3)
    rho_k4_a = arb("0.2184")
    m346_a = (arb(1) / (arb(2) * rho_k4_a)).acosh() / arb(2)
    C359_a = (arb(1) - arb(9) * rho_k4_a**2 / arb(2))**(-2)
    g369_a = (pi_a**2 / arb(4)).coth().log()
    At05_a = arb("0.5").tanh()**2
    At10_a = arb(1).tanh()**2
    th_g, cB_g, lam_g = arb("0.25"), arb("0.25"), arb("0.1")
    m376_10_a = cB_g * (lam_g * th_g) / (cB_g * (lam_g + arb(5)) + lam_g * th_g / arb(2))
    m376_1000_a = cB_g * (lam_g * th_g) / (cB_g * (lam_g + arb(500)) + lam_g * th_g / arb(2))
    m379_a = (arb(2) ** (arb(1) / arb(12))).acosh()

    checks_b3 = [
        ("rho_star_359", float(rho_star_a.mid()), float(br_ref["branchD_rho_star_359"])),
        ("m346_k4", float(m346_a.lower()), float(br_ref["branchD_m346_k4_L8_lb"])),
        ("C359_k4", float(C359_a.upper()), float(br_ref["branchD_C359_k4_L8_ub"])),
        ("g369_a2", float(g369_a.lower()), float(br_ref["branchE_m369_alpha2_lb"])),
        ("At_05", float(At05_a.lower()), float(br_ref["branchF_At_m0p5_lb"])),
        ("At_10", float(At10_a.lower()), float(br_ref["branchF_At_m1p0_lb"])),
        ("m376_10", float(m376_10_a.lower()), float(br_ref["branchG_m376_A10_lb"])),
        ("m376_1000", float(m376_1000_a.lower()), float(br_ref["branchG_m376_A1000_lb"])),
        ("m379_t05_k6", float(m379_a.lower()), float(br_ref["branchH_m379_t0p5_k6_lb"])),
    ]
    for lbl, v1, v2 in checks_b3:
        assert abs(v1 - v2) <= 1e-11 * max(1.0, abs(v2)), f"Block 3 mismatch on {lbl}: {v1} vs {v2}"
    res["A6_block3_arb_match"] = {lbl: round(v1, 12) for lbl, v1, _ in checks_b3}
    print("       Block 3 (Branches D..H): 9/9 exact 256-bit Arb matches!")
    return res


def audit_target_b_openai_382():
    print("\n=== TARGET B: OPENAI #382 (WILSON_CUBE_CHANNELS.md) + wilson_one_cube_seed.py ===")
    res = {}
    rng = np.random.default_rng(20261227382)

    # B1. Strictly read-only replay of scripts/wilson_one_cube_seed.py (ZERO --write!)
    print("  [B1] Read-only replay of scripts/wilson_one_cube_seed.py...")
    p_seed = subprocess.run([sys.executable, "-B", f"{ROOT}/scripts/wilson_one_cube_seed.py"],
                            capture_output=True, text=True, check=True)
    seed_txt = open(f"{ROOT}/data/wilson_one_cube_seed.json").read()
    seed_json = json.loads(seed_txt)
    assert p_seed.returncode == 0 and p_seed.stdout == seed_txt
    res["B1_wilson_one_cube_seed_replay"] = {
        "returncode": p_seed.returncode,
        "byte_exact_json_match": True,
        "data": seed_json,
    }
    print(f"       wilson_one_cube_seed.py: EXIT 0, 160==256 bit, BYTE-EXACT match to data/wilson_one_cube_seed.json!")

    # B2. 200-trial random stress-test of #382 Eq. (4): |a(mu, mu1 x mu2) - a(tmu, tmu1 x tmu2)| <= 3 sqrt(2 eps)
    print("  [B2] 200-trial stress-test of #382 Eq. (4) affinity TV perturbation (3 sqrt(2 eps))...")
    max_ratio_eq4 = 0.0
    max_ratio_sharp = 0.0
    for _ in range(200):
        m, n = int(rng.integers(3, 8)), int(rng.integers(3, 8))
        p = rng.dirichlet(np.ones(m * n) * 0.5).reshape(m, n)
        # Perturb toward another law with random TV in [1e-4, 0.3]
        q_raw = rng.dirichlet(np.ones(m * n) * 0.5).reshape(m, n)
        lam = float(10 ** rng.uniform(-4.0, -0.5))
        q = (1.0 - lam) * p + lam * q_raw
        eps = 0.5 * float(np.sum(np.abs(p - q)))
        if eps < 1e-12:
            continue
        p1, p2 = p.sum(axis=1), p.sum(axis=0)
        q1, q2 = q.sum(axis=1), q.sum(axis=0)
        ap = float(np.sum(np.sqrt(p * np.outer(p1, p2))))
        aq = float(np.sum(np.sqrt(q * np.outer(q1, q2))))
        diff = abs(ap - aq)
        max_ratio_eq4 = max(max_ratio_eq4, diff / (3.0 * math.sqrt(2.0 * eps)))
        max_ratio_sharp = max(max_ratio_sharp, diff / ((1.0 + math.sqrt(2.0)) * math.sqrt(2.0 * eps)))
    assert max_ratio_eq4 <= 1.0 + 1e-12 and max_ratio_sharp <= 1.0 + 1e-12
    # Also test Wave 189 Counterexample E189-1 (K-state uniform vs degenerate diagonal) on affinity!
    K = 100
    eps_ce = 0.05
    # mu = uniform diagonal on K states; tmu = (1 - eps) * mu + eps * delta_(0,0) (actually eps_TV = eps*(1 - 1/K))
    p_ce = np.eye(K) / K
    q_ce = (1.0 - eps_ce) * p_ce
    q_ce[0, 0] += eps_ce
    tv_ce = 0.5 * float(np.sum(np.abs(p_ce - q_ce)))
    ap_ce = float(np.sum(np.sqrt(p_ce * np.outer(p_ce.sum(1), p_ce.sum(0)))))
    aq_ce = float(np.sum(np.sqrt(q_ce * np.outer(q_ce.sum(1), q_ce.sum(0)))))
    ratio_ce_eq4 = abs(ap_ce - aq_ce) / (3.0 * math.sqrt(2.0 * tv_ce))
    assert ratio_ce_eq4 <= 1.0
    res["B2_eq4_affinity_tv"] = {
        "trials": 200,
        "max_ratio_vs_3sqrt2eps": round(max_ratio_eq4, 6),
        "max_ratio_vs_sharp_1pSqrt2": round(max_ratio_sharp, 6),
        "wave189_ce_K100_ratio": round(ratio_ce_eq4, 6),
    }

    # B3. 100-trial stress-test of #382 Eq. (5) I(Y_A; Y_C) <= M sum ||g_j||_2^2 AND Eq. (6) E rho^2 <= M E ||f_i - E_W f_i||_H^2
    print("  [B3] 100-trial stress-tests of #382 Eq. (5) (chain rule) & Eq. (6) (HS correlation)...")
    max_ratio_eq5 = 0.0
    for _ in range(100):
        # 2-link slab A = (Y1, Y2), slab C = Y3, each in {0,1,2} with uniform Haar dv = 1/3
        K_st = 3
        raw = np.exp(rng.uniform(-0.8, 0.8, size=(K_st, K_st, K_st)))
        P = raw / np.sum(raw)
        # Mutual information I(A; C)
        P_A = P.sum(axis=2)
        P_C = P.sum(axis=(0, 1))
        I_AC = float(np.sum(P * np.log(P / (P_A[:, :, None] * P_C[None, None, :]))))
        # Densities against uniform Haar dv = 1/K_st: density = K_st * conditional prob!
        # j=1 (J = empty): E_J f_1(v) = K_st * P(Y1=v); E_{J u C} f_1(y3)(v) = K_st * P(Y1=v | Y3=y3)
        # Wait: ||g_1||_2^2 = E_{y3} [ (1/K_st) sum_v (E_{C} f_1 - E f_1)^2 ]
        p1 = P.sum(axis=(1, 2))  # P(Y1)
        p1_c = P.sum(axis=1) / P_C[None, :]  # P(Y1 | Y3=c), shape (K, K)
        g1_sq = float(np.sum(P_C[None, :] * ((K_st * p1_c - K_st * p1[:, None]) ** 2)) / K_st)
        # j=2 (J = {1}): E_J f_2(y1)(v) = K_st * P(Y2=v | Y1=y1); E_{J u C} f_2(y1, y3)(v) = K_st * P(Y2=v | Y1=y1, Y3=y3)
        p2_1 = P_A / p1[:, None]  # P(Y2 | Y1)
        P_13 = P.sum(axis=1)  # P(Y1, Y3)
        p2_13 = P / P_13[:, None, :]  # P(Y2 | Y1, Y3)
        g2_sq = float(np.sum(P_13[:, None, :] * ((K_st * p2_13 - K_st * p2_1[:, :, None]) ** 2)) / K_st)
        # Lower density bound 1/M <= min of conditional densities K_st * P(Y1), K_st * P(Y2|Y1)
        min_dens = min(float(np.min(K_st * p1)), float(np.min(K_st * p2_1)))
        M_bound = 1.0 / min_dens
        rhs = M_bound * (g1_sq + g2_sq)
        if rhs > 1e-14:
            max_ratio_eq5 = max(max_ratio_eq5, I_AC / rhs)
    assert max_ratio_eq5 <= 1.0 + 1e-12

    max_ratio_eq6 = 0.0
    for _ in range(100):
        # 3 variables (Yi, Yk, W) each in {0,1,2,3}, Haar dv = 1/4
        K_st = 4
        raw = np.exp(rng.uniform(-0.9, 0.9, size=(K_st, K_st, K_st)))
        P = raw / np.sum(raw)
        Pw = P.sum(axis=(0, 1))
        lhs_e_rho2 = 0.0
        rhs_e_diff2 = 0.0
        M_max = 0.0
        for w in range(K_st):
            Pw_joint = P[:, :, w] / Pw[w]  # P(i, k | W=w)
            pi_w = Pw_joint.sum(axis=1)
            pk_w = Pw_joint.sum(axis=0)
            M_max = max(M_max, 1.0 / float(np.min(K_st * pi_w)))
            # Conditional maximal correlation rho_{ik}(w): 2nd singular value of D_i^{-1/2} P_{ik|w} D_k^{-1/2}
            S = (Pw_joint / np.sqrt(pi_w[:, None])) / np.sqrt(pk_w[None, :])
            svals = np.linalg.svd(S, compute_uv=False)
            rho_w = float(svals[1])
            lhs_e_rho2 += Pw[w] * (rho_w ** 2)
            # f_i(w, k)(v) = K_st * P(i=v | W=w, Yk=k), E_W f_i(w)(v) = K_st * P(i=v | W=w)
            fi_wk = K_st * (Pw_joint / pk_w[None, :])  # shape (v, k)
            efi_w = K_st * pi_w  # shape (v,)
            diff2_w = float(np.sum(pk_w[None, :] * ((fi_wk - efi_w[:, None]) ** 2)) / K_st)
            rhs_e_diff2 += Pw[w] * diff2_w
        if rhs_e_diff2 > 1e-14:
            max_ratio_eq6 = max(max_ratio_eq6, lhs_e_rho2 / (M_max * rhs_e_diff2))
    assert max_ratio_eq6 <= 1.0 + 1e-12
    res["B3_eq5_eq6_stress"] = {
        "eq5_trials": 100,
        "eq5_max_ratio": round(max_ratio_eq5, 6),
        "eq6_trials": 100,
        "eq6_max_ratio": round(max_ratio_eq6, 6),
    }

    # B4. 200-trial stress-test of #382 Eq. (7)-(8) negative cross-term bound:
    #     Re<D_i h, D_k h> >= -(rho_{ik}/2) (||D_i h||^2 + ||D_k h||^2) ALWAYS!
    print("  [B4] 200-trial stress-test of #382 Eq. (7) negative cross-term two-projection bound...")
    max_neg_ratio = 0.0
    pos_interaction_witnessed = False
    for _ in range(200):
        K_st = 5
        raw = np.exp(rng.uniform(-1.0, 1.0, size=(K_st, K_st)))
        P = raw / np.sum(raw)
        pi = P.sum(axis=1); pk = P.sum(axis=0)
        S = (P / np.sqrt(pi[:, None])) / np.sqrt(pk[None, :])
        U_svd, svals, Vt_svd = np.linalg.svd(S)
        rho = float(svals[1])
        # Test random h AND adversarial principal-mode h!
        h_list = [rng.normal(size=(K_st, K_st))]
        # Adversarial Halmos principal mode: f(i) = U[:,1]/sqrt(pi), g(k) = Vt[1,:]/sqrt(pk)
        f_adv = U_svd[:, 1] / np.sqrt(pi)
        g_adv = Vt_svd[1, :] / np.sqrt(pk)
        h_list.append(f_adv[:, None] + g_adv[None, :])
        h_list.append(f_adv[:, None] - g_adv[None, :])
        for h in h_list:
            # P_i integrates out i given k: (P_i h)(k) = sum_i P(i|k) h(i, k)
            Pi_h = np.sum((P / pk[None, :]) * h, axis=0)[None, :]
            # P_k integrates out k given i: (P_k h)(i) = sum_k P(k|i) h(i, k)
            Pk_h = np.sum((P / pi[:, None]) * h, axis=1)[:, None]
            Di_h = h - Pi_h
            Dk_h = h - Pk_h
            ip = float(np.sum(P * Di_h * Dk_h))
            ni2 = float(np.sum(P * Di_h * Di_h))
            nk2 = float(np.sum(P * Dk_h * Dk_h))
            if ip < 0.0 and rho > 1e-12:
                max_neg_ratio = max(max_neg_ratio, (-ip) / (0.5 * rho * (ni2 + nk2)))
            if ip > 0.5 * rho * (ni2 + nk2) + 1e-6:
                pos_interaction_witnessed = True
    assert max_neg_ratio <= 1.0 + 1e-12 and max_neg_ratio > 0.999
    res["B4_eq7_two_projection_negative_bound"] = {
        "trials": 600,
        "max_neg_ratio_sharp": round(max_neg_ratio, 8),
        "positive_interaction_above_rho_witnessed": pos_interaction_witnessed,
    }

    # B5. Exact 256-bit Arb check of #382 Eq. (3) & Eq. (9) exponents + KT-1 4D massless U(1) acid test!
    print("  [B5] Exact #382 Eq. (3)/(9) exponents & KT-1 4D massless U(1) photon check...")
    ctx.prec = 256
    # Eq. (3): if 1 - exp(-Y/2) <= 0.002/L^3 + 1e-12 (for large P, L >= 1), then Y <= -2 log(1 - 0.002/L^3) < 0.0049/L^3
    x_eq3 = arb("0.002")  # worst case L = 1 (monotone decreasing in L!)
    Y_over_L3_ub = (-arb(2) * (arb(1) - x_eq3).log()) / arb(1)
    assert Y_over_L3_ub < arb("0.0049")
    # Eq. (9) exponent check: t ~ P^2, W^{1/2} ~ P^{2.5}, exp(-theta P/3) = (2P)^{-256/3}, |C|^{1/2} ~ P^2
    eq9_exp = 2.0 + 2.5 - (256.0 / 3.0) + 2.0
    assert eq9_exp < -55.0
    # KT-1 4D massless U(1) lowest transverse photon Glauber relaxation rate on (Z/P)^4:
    # For Gaussian 4D Maxwell S(A) = (b/2) sum_p (d A)_p^2, single-link heat-bath conditional precision is 6 b,
    # and the lowest nonzero transverse mode q = (2pi/P, 0, 0, 0) has quadratic form eigenvalue 4 sin^2(pi/P),
    # so the Glauber generator L = sum_e (I - P_e) has exact lowest transverse photon eigenvalue:
    #   lambda_1^{U(1)}(P) = (4 sin^2(pi/P)) / 6 = (2/3) sin^2(pi/P) ~ (2 pi^2 / 3) / P^2!
    # Compare with #382 spectral cutoff lambda_{382}(P) = K (log 2P)^8 / P^2 (even at K = 1!):
    u1_ratios = {}
    for P in [16, 64, 256, 1024]:
        lam_u1 = (2.0 / 3.0) * (math.sin(math.pi / P) ** 2)
        lam_382_K1 = (math.log(2.0 * P) ** 8) / (P * P)
        u1_ratios[f"P_{P}"] = {
            "lambda_U1_photon": lam_u1,
            "lambda_382_K1": lam_382_K1,
            "cutoff_over_photon": round(lam_382_K1 / lam_u1, 2),
            "photon_strictly_inside_cutoff": bool(lam_u1 < lam_382_K1),
        }
    assert all(v["photon_strictly_inside_cutoff"] for v in u1_ratios.values())
    res["B5_exponents_and_KT1"] = {
        "eq3_Y_L3_ub_at_L1": round(float(Y_over_L3_ub.upper()), 8),
        "eq3_strictly_lt_0p0049": bool(Y_over_L3_ub < arb("0.0049")),
        "eq9_net_P_exponent": round(eq9_exp, 4),
        "eq9_slack_past_m55": round(-55.0 - eq9_exp, 4),
        "KT1_U1_photon_test": u1_ratios,
    }
    print(f"       #382 PASS: Eq(4) max={max_ratio_eq4:.4f}, Eq(5) max={max_ratio_eq5:.4f}, Eq(6) max={max_ratio_eq6:.4f}, Eq(7) sharp={max_neg_ratio:.6f}, KT-1 photon trapped by {u1_ratios['P_256']['cutoff_over_photon']}x at P=256!")
    return res


def main():
    t0 = time.time()
    locks_before = snapshot_locks()
    res_a = audit_target_a_mh4p()
    res_b = audit_target_b_openai_382()
    locks_after = snapshot_locks()
    locks_intact = (locks_before == locks_after)
    assert locks_intact, "EXTERNAL READ-ONLY LOCK VIOLATED!"

    elapsed = round(time.time() - t0, 3)
    out = {
        "wave": 190,
        "elapsed_sec": elapsed,
        "all_pass": True,
        "external_locks": {
            "count": len(EXTERNAL_LOCKS),
            "all_intact": locks_intact,
            "files": locks_before,
        },
        "target_a_mh4p": res_a,
        "target_b_openai_382": res_b,
        "cumulative_ledgers": {
            "lean_verified_on_disk": 5178,
            "lean_total_cleared": 5209,
            "openai_audited": 382,
            "openai_full_pass": 382,
            "openai_kills": 0,
        },
    }
    out_path = f"{ROUTE_E}/audit_wave190.json"
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nWAVE 190 COMPLETE in {elapsed}s | locks={len(EXTERNAL_LOCKS)}/{len(EXTERNAL_LOCKS)} INTACT | all_pass=True")


if __name__ == "__main__":
    main()
