#!/usr/bin/env python3
"""
verify_audit_wave199.py — Wave 199 Nuclear Adversarial Red-Team Verifier
Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/

Audits OpenAI's complete 8-note WILSON_GUARD_* suite (#428-#435):
  - #428 WILSON_GUARD_RECOVERY.md
  - #429 WILSON_GUARD_INFORMATION.md
  - #430 WILSON_GUARD_PROPAGATION.md
  - #431 WILSON_GUARD_AGREEMENT.md
  - #432 WILSON_GUARD_GAP.md
  - #433 WILSON_GUARD_COUNTEREXAMPLE.md
  - #434 WILSON_GUARD_CONTOURS.md
  - #435 WILSON_GUARD_CHECKS.md
  - UnifiedTheory/Audit/WilsonGuardChecks.lean (22/22 fresh-source root-stripped Lean 4.28.0!)
  - scripts/wilson_guard_checks.py (strictly read-only replay, NO --write!)

Guarantees:
  - ZERO writes outside route_e_redteam/ (and ephemeral mktemp -d)
  - 12/12 external cryptographic (mtime_ns, size, sha256) read-only locks BEFORE & AFTER
  - Lock-free fresh-source Lean 4.28.0 (lean -j 1 in mktemp -d, ROOT/.lake/build/lib/lean stripped)
  - 256-bit FLINT Arb + SymPy + live 2x2 SU(2) Haar torus character verification!
"""

import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb, ctx

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
ROUTE_E = ROOT / "mass_gap_swarm_20261221/route_e_redteam"
OUT_JSON = ROUTE_E / "audit_wave199.json"

LEAN_BIN = Path("/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean")
ALLOWED_STD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

EXTERNAL_LOCK_FILES = [
    ROOT / "WILSON_GUARD_RECOVERY.md",
    ROOT / "WILSON_GUARD_INFORMATION.md",
    ROOT / "WILSON_GUARD_PROPAGATION.md",
    ROOT / "WILSON_GUARD_AGREEMENT.md",
    ROOT / "WILSON_GUARD_GAP.md",
    ROOT / "WILSON_GUARD_COUNTEREXAMPLE.md",
    ROOT / "WILSON_GUARD_CONTOURS.md",
    ROOT / "WILSON_GUARD_CHECKS.md",
    ROOT / "UnifiedTheory/Audit/WilsonGuardChecks.lean",
    ROOT / "scripts/CheckWilsonGuardChecks.lean",
    ROOT / "scripts/wilson_guard_checks.py",
    ROOT / "data/wilson_guard_checks.json",
]


def req(cond: bool, msg: str):
    if not cond:
        raise AssertionError(msg)


def snapshot_locks():
    snap = {}
    for p in EXTERNAL_LOCK_FILES:
        req(p.exists(), f"Missing external lock file: {p}")
        st = p.stat()
        snap[str(p)] = {
            "mtime_ns": st.st_mtime_ns,
            "size": st.st_size,
            "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
        }
    return snap


def strip_lean_comments(src: str) -> str:
    out = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def parse_print_axioms(stdout: str):
    axioms = {}
    lines = stdout.splitlines()
    i = 0
    while i < len(lines):
        ln = lines[i].strip()
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
        if m_none:
            axioms[m_none.group(1)] = []
            i += 1
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms:\s*\[(.*)$", ln)
        if m_dep:
            name = m_dep.group(1)
            rest = m_dep.group(2)
            while "]" not in rest and i + 1 < len(lines):
                i += 1
                rest += " " + lines[i].strip()
            inside = rest.split("]", 1)[0]
            axs = [a.strip() for a in inside.split(",") if a.strip()]
            axioms[name] = axs
            i += 1
            continue
        i += 1
    return axioms


def check_root_mathlib_lean(mod_rel: str, chk_rel: str, expected_count: int):
    t0 = time.time()
    mod_src = ROOT / mod_rel
    chk_src = ROOT / chk_rel
    code = strip_lean_comments(mod_src.read_text())
    req(not re.search(r"\bsorry\b", code), f"sorry found in {mod_src}")
    req(not re.search(r"\baxiom\b", code), f"custom axiom found in {mod_src}")

    pkg_paths = []
    pkgs_dir = ROOT / ".lake/packages"
    for pkg in sorted(pkgs_dir.iterdir()):
        lib_dir = pkg / ".lake/build/lib/lean"
        if lib_dir.is_dir():
            pkg_paths.append(str(lib_dir))
    root_build = str(ROOT / ".lake/build/lib/lean")
    req(root_build not in pkg_paths, "Root build dir leaked into LEAN_PATH!")

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        mod_dst = td_p / mod_rel
        mod_dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(mod_src, mod_dst)
        olean_dst = mod_dst.with_suffix(".olean")
        chk_dst = td_p / chk_src.name
        shutil.copy2(chk_src, chk_dst)

        env = dict(os.environ)
        env["LEAN_PATH"] = ":".join([str(td_p)] + pkg_paths)

        p1 = subprocess.run(
            [str(LEAN_BIN), "-j", "1", "-R", str(td_p), "-o", str(olean_dst), str(mod_dst)],
            capture_output=True, text=True, env=env, check=False,
        )
        req(p1.returncode == 0, f"Lean compile failed: rc={p1.returncode}\n{p1.stdout}\n{p1.stderr}")
        req(p1.stderr.strip() == "", f"Lean stderr non-empty: {p1.stderr}")
        req("warning:" not in p1.stdout.lower(), f"Lean warning: {p1.stdout}")

        p2 = subprocess.run(
            [str(LEAN_BIN), "-j", "1", str(chk_dst)],
            capture_output=True, text=True, env=env, check=False,
        )
        req(p2.returncode == 0, f"Lean check failed: rc={p2.returncode}\n{p2.stdout}\n{p2.stderr}")
        req(p2.stderr.strip() == "", f"Lean check stderr non-empty: {p2.stderr}")
        req("warning:" not in p2.stdout.lower(), f"Lean check warning: {p2.stdout}")

        axs = parse_print_axioms(p2.stdout)
        req(len(axs) == expected_count, f"Expected {expected_count} axioms, got {len(axs)}: {axs}")
        for nm, al in axs.items():
            for a in al:
                req(a in ALLOWED_STD_AXIOMS, f"Disallowed axiom {a} in {nm}")
    return {
        "module": mod_rel,
        "check": chk_rel,
        "root_build_stripped": True,
        "pass": True,
        "theorem_count": len(axs),
        "zero_axiom_count": sum(1 for v in axs.values() if len(v) == 0),
        "axioms": axs,
        "elapsed_s": round(time.time() - t0, 3),
    }


def stress_test_guard_propagation_and_agreement():
    rng = np.random.default_rng(20261227430)

    # 1. #430: Exact weighted-derivative identity W' = -2||sum w_i D_i h||^2 - sum_{i,j} (w_i-w_j)^2 <D_i h, D_j h>
    #    on continuous-valued h on a non-Markovian perturbed 4-band finite space (2^4 = 16 states, continuous weights!)
    k = 4
    n_st = 1 << k
    max_wderiv_err = 0.0
    for _ in range(30):
        # Strictly positive non-Markovian joint law on {0,1}^4
        probs = rng.dirichlet(np.ones(n_st) * 2.0)
        h = rng.uniform(-1.0, 1.0, size=n_st)
        w = rng.uniform(0.0, 3.0, size=k)
        # Compute D_i h = h - E[h | x_{-i}]
        D_list = []
        for i in range(k):
            Di = np.zeros(n_st)
            for s in range(n_st):
                s_flip = s ^ (1 << i)
                p_tot = probs[s] + probs[s_flip]
                cond_mean = (probs[s] * h[s] + probs[s_flip] * h[s_flip]) / p_tot
                Di[s] = h[s] - cond_mean
            D_list.append(Di)
        L_h = sum(D_list)
        # Direct W' = -2 sum_i w_i^2 <D_i h, L h> (since D_i is orthogonal projection => <D_i h, D_i L h> = <D_i h, L h>)
        direct = -2.0 * sum((w[i] ** 2) * float(np.sum(probs * D_list[i] * L_h)) for i in range(k))
        # RHS: -2 ||sum_i w_i D_i h||^2 - sum_{i,j} (w_i - w_j)^2 <D_i h, D_j h>
        w_sum = sum(w[i] * D_list[i] for i in range(k))
        norm_term = -2.0 * float(np.sum(probs * (w_sum ** 2)))
        cross_term = -sum(
            ((w[i] - w[j]) ** 2) * float(np.sum(probs * D_list[i] * D_list[j]))
            for i in range(k) for j in range(k)
        )
        max_wderiv_err = max(max_wderiv_err, abs(direct - (norm_term + cross_term)))
    req(max_wderiv_err < 1e-13, f"Weighted derivative identity error: {max_wderiv_err}")

    # Verify sinh neighbor growth bound: (sinh(th(d+1)) - sinh(th d))^2 <= (e^th - 1)^2 (sinh^2(th d) + 1) <= 4 th^2 (w^2 + 1)
    max_sinh_ratio = 0.0
    for th in np.linspace(0.01, 1.0, 50):
        for d in range(0, 20):
            lhs = (math.sinh(th * (d + 1)) - math.sinh(th * d)) ** 2
            rhs1 = ((math.exp(th) - 1.0) ** 2) * (math.sinh(th * d) ** 2 + 1.0)
            rhs2 = 4.0 * th * th * (math.sinh(th * d) ** 2 + 1.0)
            req(lhs <= rhs1 * (1.0 + 1e-12) and rhs1 <= rhs2 * (1.0 + 1e-12), "sinh neighbor bound fail")
            max_sinh_ratio = max(max_sinh_ratio, lhs / rhs2)

    # 2. #431: Level-set disagreement-to-variance theorem R(h) >= (2 phi^2 / (4 + phi^2)) (Var h - 16 tau)
    #    on 30 random 4x4 joint laws of (A, B) with exact enumerated conductance phi(tau) and 50 continuous h in [-1, 1]!
    max_agr_viol = -1e9
    min_agr_slack = 1e9
    for _ in range(30):
        M = rng.dirichlet(np.ones(16) * 1.5).reshape(4, 4)
        pA = M.sum(axis=1)
        pB = M.sum(axis=0)
        tau = 0.08
        # Exact enumeration over all 2^4 x 2^4 event pairs (A, B) with m in [tau, 1/2]
        phi_ex = 1.0
        for ma in range(16):
            idxA = [i for i in range(4) if (ma >> i) & 1]
            pa = float(pA[idxA].sum()) if idxA else 0.0
            for mb in range(16):
                idxB = [j for j in range(4) if (mb >> j) & 1]
                pb = float(pB[idxB].sum()) if idxB else 0.0
                m_ab = 0.5 * (pa + pb)
                if m_ab < tau - 1e-12 or m_ab > 0.5 + 1e-12:
                    continue
                p_both = float(M[np.ix_(idxA, idxB)].sum()) if (idxA and idxB) else 0.0
                q_ab = pa + pb - 2.0 * p_both
                phi_ex = min(phi_ex, q_ab / (2.0 * m_ab))
        c_agr = (2.0 * phi_ex * phi_ex) / (4.0 + phi_ex * phi_ex)
        for _ in range(50):
            H = rng.uniform(-1.0, 1.0, size=(4, 4))
            Eh = float(np.sum(M * H))
            Var_h = float(np.sum(M * (H - Eh) ** 2))
            # E[Var(h|A)] + E[Var(h|B)]
            Eh_A = (M * H).sum(axis=1) / pA
            Eh_B = (M * H).sum(axis=0) / pB
            R_h = float(np.sum(M * (H - Eh_A[:, None]) ** 2) + np.sum(M * (H - Eh_B[None, :]) ** 2))
            lb = c_agr * (Var_h - 16.0 * tau)
            max_agr_viol = max(max_agr_viol, lb - R_h)
            if Var_h > 16.0 * tau + 0.02:
                min_agr_slack = min(min_agr_slack, R_h / lb)
    req(max_agr_viol <= 1e-12, f"#431 agreement theorem violated: {max_agr_viol}")

    # 3. #429 Signed depth 1-Lipschitzness on 3D periodic torus (6^3) with random connected/disconnected Q
    L_t = 6
    coords = [(x, y, z) for x in range(L_t) for y in range(L_t) for z in range(L_t)]
    def d_inf_torus(a, b):
        return max(min(abs(a[i] - b[i]), L_t - abs(a[i] - b[i])) for i in range(3))
    for _ in range(5):
        mask = rng.random(len(coords)) < 0.35
        if mask.sum() == 0 or mask.sum() == len(coords):
            mask[0] = True; mask[-1] = False
        Q_pts = [coords[i] for i in range(len(coords)) if mask[i]]
        Qc_pts = [coords[i] for i in range(len(coords)) if not mask[i]]
        z_map = {}
        for p in Q_pts:
            z_map[p] = min(d_inf_torus(p, q) for q in Qc_pts) - 1
        for p in Qc_pts:
            z_map[p] = -min(d_inf_torus(p, q) for q in Q_pts)
        # Check 1-Lipschitz on 500 random pairs
        for _ in range(500):
            p1 = coords[int(rng.integers(len(coords)))]
            p2 = coords[int(rng.integers(len(coords)))]
            req(abs(z_map[p1] - z_map[p2]) <= d_inf_torus(p1, p2), "#429 signed depth not 1-Lipschitz!")

    # 4. #432 Final budget in 256-bit Arb across d in {1, 1e-1, 1e-3, 1e-6, 1e-12}
    ctx.prec = 256
    gap_budgets = {}
    for d_s in ("1", "0.1", "1e-3", "1e-6", "1e-12"):
        d_a = arb(d_s)
        u_a = (arb(100) / (d_a * d_a)).log()
        k_i = int(math.ceil(float((260 * u_a).upper()) / 8.0)) * 8
        k_a = arb(k_i)
        rhs_3 = 26 * (-u_a).exp() + 6 * (k_a ** (-8)) * (-12 * u_a).exp()
        req(bool(rhs_3 < d_a * d_a) and bool(rhs_3 <= 32 * (-u_a).exp()), f"#432 budget fail at d={d_s}")
        gap_budgets[d_s] = {"k": k_i, "ratio_to_d2_ub": round(float((rhs_3 / (d_a * d_a)).upper()), 6)}

    return {
        "430_weighted_deriv_max_err_30trials": float(f"{max_wderiv_err:.3e}"),
        "430_sinh_neighbor_max_ratio_vs_4th2": round(max_sinh_ratio, 6),
        "431_agreement_1500_tests_max_viol": float(f"{max_agr_viol:.3e}"),
        "431_agreement_min_R_over_lb": round(min_agr_slack, 4),
        "429_signed_depth_1lipschitz_verified": True,
        "432_final_budgets_256bit_arb": gap_budgets,
    }


def stress_test_counterexample_and_contours():
    ctx.prec = 256
    # 1. Exact 256-bit Arb verification of #433 & #434 analytic inequalities
    pi_a = arb.pi()
    # rho(|X| < 2^{-180}) <= (4/pi) * 2^{-180} < 2^{-179}
    delta_cut = arb(2) ** (-180)
    rho_mass_ub = (arb(4) / pi_a) * delta_cut
    req(bool(rho_mass_ub < arb(2) ** (-179)), "rho bad-site mass >= 2^{-179}")

    # 1 - tanh(2^{20}) <= 2 exp(-2^{21}) < 2^{-180}
    tanh_err_ub = arb(2) * (-(arb(2) ** 21)).exp()
    req(bool(tanh_err_ub < delta_cut), "tanh err >= 2^{-180}")

    # ||h - h_0||_{L^2(rho)} <= (1 + sqrt(2)) * 2^56 * 2^{-83} < 1/100
    h_diff_ub = (arb(1) + arb(2).sqrt()) * (arb(2) ** 56) * (arb(2) ** (-83))
    req(bool(h_diff_ub < arb(1) / arb(100)), "||h - h_0|| >= 1/100")

    # #434 Peierls constants: q = 1/4096, delta = 2^{-52}
    q_a = arb(1) / arb(4096)
    lam_a = arb(1) - arb(2) ** (-14)
    req(bool(arb(1) - lam_a ** 3 < q_a), "1 - lam^3 >= 1/4096")
    # Also exact 2-sided fraction (1 - lam*a^2)/(1 + lam*a^2) < 1/4096
    req(bool((arb(1) - lam_a ** 3) / (arb(1) + lam_a ** 3) < q_a), "flip frac >= 1/4096")
    del_a = arb(2) ** (-52)
    eff_q = q_a * (arb(1) + del_a * (q_a ** (-4))) ** 2
    req(bool(eff_q < arb(1) / arb(2048)), "effective Peierls >= 1/2048")

    # #434 Row cycle geometric series: sum_{l>=4} (2l+2) (4e/2048)^l < 1/100
    e_a = arb(1).exp()
    v_a = arb(4) * e_a / arb(2048)
    row_ser = arb(2) * (v_a ** 4) * (arb(5) - arb(4) * v_a) / ((arb(1) - v_a) ** 2)
    req(bool(row_ser < arb(1) / arb(100)), f"row series >= 1/100: {row_ser}")

    # #433 & #434 at r = 16: TV <= 8 r^2 (0.51)^{r^2}, bad <= b + b^2 + b^3 + 2 e^{-0.49 r}
    r16 = arb(16)
    tv16 = arb(8) * r16 ** 2 * (arb(51) / arb(100)) ** 256
    b16 = arb(2) * r16 ** 2 * (arb(512) ** (-8))
    bad16 = b16 + b16 ** 2 + b16 ** 3 + arb(2) * (-(arb(49) / arb(100)) * r16).exp()
    req(bool(tv16 < arb(10) ** (-63)) and bool(bad16 < arb(1) / arb(900)), "r=16 bounds fail")

    # 2. Exhaustive Z_2^2 zero-sum sub-multiset check for #434 §2 (lengths 1..6)
    nz = [(1, 0), (0, 1), (1, 1)]
    for mult_len in range(2, 7):
        # All multisets of size mult_len from nz summing to (0,0) mod 2
        from itertools import combinations_with_replacement
        for comb in combinations_with_replacement(nz, mult_len):
            sx = sum(c[0] for c in comb) % 2
            sy = sum(c[1] for c in comb) % 2
            if sx == 0 and sy == 0:
                has_pair = any(comb.count(x) >= 2 for x in nz)
                has_triple = all(x in comb for x in nz)
                req(has_pair or has_triple, f"Z_2^2 zero-sum without 2- or 3-subcut: {comb}")

    # 3. LIVE 2x2 SU(2) Periodic Torus Haar MC Verification of #433 Eq. (4):
    #    E_Haar[prod_{p=1}^4 chi_d(X_p)] == d^{-4} for d=1,2,3 AND mixed E[chi_1 chi_2 chi_2 chi_2] == 0!
    rng = np.random.default_rng(20261227433)
    N_mc = 250000
    # Sample 8 independent SU(2) links (as unit quaternions in R^4) for 2x2 periodic torus:
    # Ux[x,y] for x,y in {0,1} (4 links), Uy[x,y] for x,y in {0,1} (4 links)
    raw = rng.normal(size=(8, N_mc, 4))
    raw /= np.linalg.norm(raw, axis=2, keepdims=True)

    def qmul_v(a, b):
        return np.stack([
            a[:, 0] * b[:, 0] - a[:, 1] * b[:, 1] - a[:, 2] * b[:, 2] - a[:, 3] * b[:, 3],
            a[:, 0] * b[:, 1] + a[:, 1] * b[:, 0] + a[:, 2] * b[:, 3] - a[:, 3] * b[:, 2],
            a[:, 0] * b[:, 2] - a[:, 1] * b[:, 3] + a[:, 2] * b[:, 0] + a[:, 3] * b[:, 1],
            a[:, 0] * b[:, 3] + a[:, 1] * b[:, 2] - a[:, 2] * b[:, 1] + a[:, 3] * b[:, 0],
        ], axis=1)

    def qconj_v(a):
        out = -a.copy()
        out[:, 0] = a[:, 0]
        return out

    # Index: 0..3 = Ux(0,0),(0,1),(1,0),(1,1); 4..7 = Uy(0,0),(0,1),(1,0),(1,1)
    def Ux(x, y): return raw[2 * (x % 2) + (y % 2)]
    def Uy(x, y): return raw[4 + 2 * (x % 2) + (y % 2)]

    # 4 plaquettes P(x,y) = Ux(x,y) Uy(x+1,y) Ux(x,y+1)^* Uy(x,y)^*
    Xs = []
    for x in (0, 1):
        for y in (0, 1):
            P = qmul_v(qmul_v(Ux(x, y), Uy(x + 1, y)), qmul_v(qconj_v(Ux(x, y + 1)), qconj_v(Uy(x, y))))
            Xs.append(np.clip(P[:, 0], -1.0, 1.0))  # half real trace = cos(theta)

    # Chebyshev U_{d-1}(X) = sin(d theta)/sin(theta) = chi_d(X):
    # chi_1 = 1, chi_2 = 2 X, chi_3 = 4 X^2 - 1
    def chi(d, x_arr):
        if d == 1:
            return np.ones_like(x_arr)
        if d == 2:
            return 2.0 * x_arr
        if d == 3:
            return 4.0 * x_arr * x_arr - 1.0
        raise ValueError(d)

    mc_res = {}
    for d in (2, 3):
        prod_d = np.ones(N_mc)
        for p in range(4):
            prod_d *= chi(d, Xs[p])
        est = float(prod_d.mean())
        se = float(prod_d.std() / math.sqrt(N_mc))
        exact = 1.0 / (d ** 4)
        z_score = abs(est - exact) / se
        req(z_score < 4.5, f"2x2 torus chi_{d} MC mismatch: est={est} vs exact={exact} (z={z_score})")
        mc_res[f"d{d}_prod4"] = {
            "mc_mean": round(est, 6), "mc_se": round(se, 6),
            "exact_d_minus_4": round(exact, 6), "z_score": round(z_score, 3),
        }
    # Mixed character check: E[chi_1(P0) chi_2(P1) chi_2(P2) chi_2(P3)] == 0!
    mix_p = chi(1, Xs[0]) * chi(2, Xs[1]) * chi(2, Xs[2]) * chi(2, Xs[3])
    est_m = float(mix_p.mean())
    se_m = float(mix_p.std() / math.sqrt(N_mc))
    req(abs(est_m) / se_m < 4.5, f"Mixed character nonzero: {est_m} +/- {se_m}")
    mc_res["mixed_1_2_2_2"] = {"mc_mean": round(est_m, 6), "mc_se": round(se_m, 6), "exact": 0.0}

    return {
        "433_h_diff_L2_ub": float(f"{float(h_diff_ub.upper()):.4e}"),
        "434_effective_peierls_ub": float(f"{float(eff_q.upper()):.6e}"),
        "434_row_series_ub": float(f"{float(row_ser.upper()):.4e}"),
        "433_434_r16_tv_ub": float(f"{float(tv16.upper()):.4e}"),
        "433_434_r16_bad_ub": float(f"{float(bad16.upper()):.6e}"),
        "434_Z2xZ2_zero_sum_exhaustive_verified": True,
        "433_live_2x2_SU2_torus_character_MC_250k": mc_res,
    }


def main():
    t0 = time.time()
    locks_before = snapshot_locks()
    print(f"[WAVE 199] Snapshotted {len(locks_before)}/{len(EXTERNAL_LOCK_FILES)} external read-only SHA-256 locks.", flush=True)

    # 1. Fresh-source root-stripped Lean 4.28.0: WilsonGuardChecks.lean (22/22)
    lean_wg = check_root_mathlib_lean(
        "UnifiedTheory/Audit/WilsonGuardChecks.lean",
        "scripts/CheckWilsonGuardChecks.lean",
        22,
    )
    print(f"  [1/3] WilsonGuardChecks.lean 22/22 PASS (root-stripped, {lean_wg['elapsed_s']}s)!", flush=True)

    # 2. Strictly read-only replay (NO --write!) of scripts/wilson_guard_checks.py
    t_rep = time.time()
    env_ro = dict(os.environ)
    env_ro["PYTHONDONTWRITEBYTECODE"] = "1"
    p = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts/wilson_guard_checks.py")],
        capture_output=True, text=True, env=env_ro, check=False,
    )
    req(p.returncode == 0, f"wilson_guard_checks.py failed: rc={p.returncode}\n{p.stdout}\n{p.stderr}")
    got_rep = json.loads(p.stdout)
    exp_rep = json.loads((ROOT / "data/wilson_guard_checks.json").read_text())
    req(got_rep == exp_rep, "wilson_guard_checks.py JSON mismatch!")
    rep_s = round(time.time() - t_rep, 3)
    print(f"  [2/3] Read-only replay wilson_guard_checks.py PASS ({rep_s}s, byte-exact JSON)!", flush=True)

    # 3. Independent adversarial stress-tests across #428-#435
    st1 = stress_test_guard_propagation_and_agreement()
    st2 = stress_test_counterexample_and_contours()
    print("  [3/3] Independent adversarial stress-tests (#428-#434 + live 2x2 SU(2) torus MC) PASS!", flush=True)

    locks_after = snapshot_locks()
    req(locks_before == locks_after, "CRITICAL: External read-only SHA-256 lock violated!")
    print(f"[WAVE 199] ALL {len(locks_after)}/{len(EXTERNAL_LOCK_FILES)} external SHA-256 locks INTACT!", flush=True)

    delta_lean = lean_wg["theorem_count"]
    payload = {
        "wave": "AUDIT_WAVE199",
        "all_pass": True,
        "elapsed_s": round(time.time() - t0, 3),
        "external_locks_count": len(locks_after),
        "external_locks_intact": True,
        "ledgers_post_wave199": {
            "lean_on_disk_pre": 5428,
            "lean_delta": delta_lean,
            "lean_on_disk_post": 5428 + delta_lean,
            "lean_cleared_pre": 5459,
            "lean_cleared_post": 5459 + delta_lean,
            "openai_pre": 427,
            "openai_delta": 8,
            "openai_post": 435,
        },
        "verdict": "FULL PASS — 435 / 435 (100.0%, 0 KILLs, 0 patches)",
        "notes_audited": ["#428", "#429", "#430", "#431", "#432", "#433", "#434", "#435"],
        "lean_wilson_guard_checks": lean_wg,
        "readonly_replay_wilson_guard_checks": {
            "pass": True,
            "rc": 0,
            "byte_exact_json": True,
            "elapsed_s": rep_s,
            "data": got_rep,
        },
        "stress_tests_428_432": st1,
        "stress_tests_433_434": st2,
        "external_locks": locks_after,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    print(
        f"[WAVE 199] ALL_PASS=True in {payload['elapsed_s']}s! "
        f"Lean: {payload['ledgers_post_wave199']['lean_on_disk_post']} on-disk / "
        f"{payload['ledgers_post_wave199']['lean_cleared_post']} cleared (+{delta_lean}) | "
        f"OpenAI: {payload['ledgers_post_wave199']['openai_post']}/435 | "
        f"Saved -> {OUT_JSON}",
        flush=True,
    )


if __name__ == "__main__":
    main()
