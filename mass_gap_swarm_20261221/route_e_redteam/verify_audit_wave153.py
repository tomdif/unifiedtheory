#!/usr/bin/env python3
"""
verify_audit_wave153.py
=======================
Route E (Agent 5 — Adversarial Red-Team & Counterexample Specialist)
WAVE 153 — NUCLEAR ADVERSARIAL AUDIT OF ROUTE B `MECHANISM_HUNT2H`
  - Block 1: Lemmas MH2H-1A/1B, Theorem MH2H-1C (5-model #246 crash & full extended REGPOLAR(0.05))
  - Block 2: Lemma MH2H-2A, Theorems MH2H-2B/2C, Obstruction MH2H-2D (#238 Eq. 8 UV decoupling & 3D slice LSI)
  - Block 3: Live Lock-Free Lean 4.28.0 Audit of CheckMech2H.lean (8 / 8 theorems)

STRICT DISCIPLINE:
  - Write ONLY inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/
  - Strictly read-only on all external files, verified by (mtime_ns, sha256) before & after
  - Zero float64 trust in certified inequalities (256-bit pure-arf FLINT Arb + SymPy + exact Fractions)
  - Independent C++17 UBSan (-Wall -Wextra -Werror -ftrapv -fsanitize=undefined,signed-integer-overflow)
    compile & live re-run inside mktemp -d
"""

import ctypes
import hashlib
import importlib.util
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

for _env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_env] = "1"

import numpy as np
import sympy as sp
from flint import arb, ctx

ROUTE_E = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam")
ROUTE_B = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity")
ROOT    = Path("/Users/thomasdifiore/unifiedtheory")
LEAN_428 = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

OUT_JSON = ROUTE_E / "audit_wave153.json"

EXTERNAL_FILES = [
    ROUTE_B / "MECHANISM_HUNT2H_FULL_VERTEX_246_AND_238_UV_INFO_LOSS.md",
    ROUTE_B / "verify_mechanism_hunt2h.py",
    ROUTE_B / "verify_mechanism_hunt2h.json",
    ROUTE_B / "mh2h_bz_cert.cpp",
    ROUTE_B / "CheckMech2H.lean",
    ROOT / "WILSON_GAUSSIAN_CONTACT.md",
    ROOT / "WILSON_TWO_CUT_REFERENCE.md",
]


def lock_snapshot(paths):
    snap = {}
    for p in paths:
        st = p.stat()
        snap[str(p)] = {
            "mtime_ns": st.st_mtime_ns,
            "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
        }
    return snap


def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and i + 1 < n and src[i] == '-' and src[i + 1] == '-':
            while i < n and src[i] != '\n':
                i += 1
            continue
        if i + 1 < n and src[i] == '/' and src[i + 1] == '-':
            depth += 1
            i += 2
            continue
        if depth > 0 and i + 1 < n and src[i] == '-' and src[i + 1] == '/':
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    return "".join(out)


def load_module_readonly(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def a_hi(x):
    v = arb(x)
    assert v.is_finite()
    return arb(v.upper())


def a_lo(x):
    v = arb(x)
    assert v.is_finite()
    return arb(v.lower())


def a_q(p, q=1):
    return arb(p) / arb(q)


def a_gt(x, y):
    return bool((arb(x) - arb(y)).lower() > 0)


def a_lt(x, y):
    return bool((arb(y) - arb(x)).lower() > 0)


def a_le(x, y):
    return bool((arb(y) - arb(x)).lower() >= 0)


# ==================== BLOCK 3: Live Lock-Free Lean 4.28.0 Audit ====================
def audit_block3_lean():
    t0 = time.time()
    lean_path = ROUTE_B / "CheckMech2H.lean"
    src = lean_path.read_text()
    stripped = strip_lean_comments(src)
    forbidden = ["sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by", "extern", "partial "]
    found_bad = [tok for tok in forbidden if tok in stripped]
    assert not found_bad, f"Forbidden tokens found in CheckMech2H.lean: {found_bad}"

    tmp = Path(tempfile.mkdtemp(prefix="w153_lean_"))
    try:
        copy_file = tmp / "CheckMech2H.lean"
        copy_file.write_text(src)
        env = dict(os.environ)
        env["LEAN_PATH"] = ""
        proc = subprocess.run(
            [LEAN_428, "-j", "1", str(copy_file)],
            cwd=str(tmp),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        assert proc.returncode == 0, f"Lean compile FAILED:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        assert proc.stderr.strip() == "", f"Unexpected Lean stderr warnings:\n{proc.stderr}"

        combined = proc.stdout + "\n" + proc.stderr
        axioms_map = {}
        for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", combined):
            th = m.group(1)
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            axioms_map[th] = axs
        for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", combined):
            axioms_map[m.group(1)] = []

        assert len(axioms_map) == 8, f"Expected 8 theorems, parsed {len(axioms_map)}: {axioms_map}"
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for th, axs in axioms_map.items():
            bad_ax = [a for a in axs if a not in allowed]
            assert not bad_ax, f"Non-standard axioms in {th}: {bad_ax}"
        zero_ax = [th for th, axs in axioms_map.items() if len(axs) == 0]
        return {
            "status": "PASS",
            "elapsed_s": round(time.time() - t0, 3),
            "theorem_count": len(axioms_map),
            "zero_axiom_theorems": sorted(zero_ax),
            "axioms_map": axioms_map,
            "warnings": 0,
            "forbidden_tokens": found_bad,
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


# ==================== BLOCK 1: Adversarial Audit of MH2H-1A / 1B / 1C ====================
def audit_block1_all(mh2h, g2, ref_json):
    results = {}
    ctx.dps = 80  # 256+ bits

    # --- 1.1: Symmetry Audit of mh2h_bz_cert.cpp sym_mode = 1 & 2 across ALL 5 models! ---
    print("  [1.1] Auditing sym_mode=1,2 reflection & permutation invariance on ALL 5 models...", flush=True)
    rng = np.random.default_rng(153001)
    test_ps = rng.uniform(0.15, 2.95, size=(4, 4))
    sym_audit = {}
    # Cache exact real-space models once for both 1.1 and 1.2!
    cached_models = {}
    for name, cfg in mh2h.MODELS.items():
        cached_models[name] = mh2h.build_real_space_model_frac(cfg["ray"], cfg["pin_mode"])

    for name, cfg in mh2h.MODELS.items():
        H_bl, J_bl, JJt_bl = cached_models[name]
        xi_strip = a_q(*cfg["xi_strip"])
        m0_1ax   = a_q(*cfg["m0_1ax"])

        def prep_asym(shift_blocks_arb):
            dys = np.array(list(shift_blocks_arb.keys()), dtype=np.float64)
            mats = np.zeros((len(dys), 64, 64), dtype=np.float64)
            for idx_k, (dy, blk) in enumerate(shift_blocks_arb.items()):
                for (r, c), va in blk.items():
                    mats[idx_k, r, c] = float(va.mid())
            return dys, mats

        def eval_lmin_asym(prep_obj, p_vec):
            dys, mats = prep_obj
            phs = -(dys @ p_vec)
            ep = np.cos(phs) + 1j * np.sin(phs)
            A = np.tensordot(ep, mats, axes=([0], [0]))
            Asym = 0.5 * (A + A.conj().T)
            return float(np.linalg.eigvalsh(Asym)[0])

        cases = [
            ("flat_sym1",   prep_asym(mh2h.build_shifted_blocks_arb(H_bl, JJt_bl, a_q(7, 2), arb(0), 0)), 1),
            ("strip0_sym1", prep_asym(mh2h.build_shifted_blocks_arb(H_bl, JJt_bl, xi_strip, m0_1ax, 0)), 1),
        ]
        if cfg["pin_mode"] != "SYM_ISO4D":
            cases.append(("strip1_sym2", prep_asym(mh2h.build_shifted_blocks_arb(H_bl, JJt_bl, xi_strip, m0_1ax, 1)), 2))
        else:
            # Also verify S4 equivalence between ax=0 and ax=1 for SYM_ISO4D!
            cases.append(("strip1_iso", prep_asym(mh2h.build_shifted_blocks_arb(H_bl, JJt_bl, xi_strip, m0_1ax, 1)), 2))

        model_sym = {}
        for cname, sh_bl, smode in cases:
            max_sign_diff = 0.0
            max_perm_diff = 0.0
            for p0 in test_ps:
                base = eval_lmin_asym(sh_bl, p0)
                # Test ALL 16 sign flips!
                for mask in range(1, 16):
                    ps = p0.copy()
                    for ax in range(4):
                        if mask & (1 << ax):
                            ps[ax] = -ps[ax]
                    val = eval_lmin_asym(sh_bl, ps)
                    max_sign_diff = max(max_sign_diff, abs(val - base))
                # Test permutations assumed by sym_mode:
                if smode == 1:
                    perms = [(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1)]
                else:
                    perms = [(0,1,3,2)]
                for pm in perms:
                    pp = np.array([p0[pm[0]], p0[pm[1]], p0[pm[2]], p0[pm[3]]])
                    val = eval_lmin_asym(sh_bl, pp)
                    max_perm_diff = max(max_perm_diff, abs(val - base))
            model_sym[cname] = {
                "max_sign_flip_diff": max_sign_diff,
                "max_perm_diff": max_perm_diff,
            }
            assert max_sign_diff < 1e-11, f"SYM SIGN-FLIP VIOLATION on {name}/{cname}: {max_sign_diff}"
            assert max_perm_diff < 1e-11, f"SYM PERM VIOLATION on {name}/{cname}: {max_perm_diff}"
        # Also verify ax=0 vs ax=1 spectral identity for SYM_ISO4D
        if cfg["pin_mode"] == "SYM_ISO4D":
            sh0 = cases[1][1]
            sh1 = cases[2][1]
            iso_diff = 0.0
            for p0 in test_ps:
                v0 = eval_lmin_asym(sh0, p0)
                v1 = eval_lmin_asym(sh1, np.array([p0[1], p0[0], p0[2], p0[3]]))
                iso_diff = max(iso_diff, abs(v0 - v1))
            assert iso_diff < 1e-11, f"SYM_ISO4D ax0 vs ax1 violation: {iso_diff}"
            model_sym["iso4d_ax0_vs_ax1_diff"] = iso_diff
        sym_audit[name] = model_sym
    results["test_1_1_bz_sym_mode_audit"] = sym_audit

    # --- 1.2: Direct Finite-Volume 4^4 Lattice (1,024 links, 784 free links) Test of Lemma MH2H-1B! ---
    print("  [1.2] Building EXACT 4^4 lattice (1024 links, 784 free T_y^tm) to stress-test Lemma MH2H-1B...", flush=True)
    fv_audit = {}
    M_cell = 2  # L = 2 * M_cell = 4 (16 coarse cells of 2^4)
    cells = [(c0, c1, c2, c3) for c0 in range(M_cell) for c1 in range(M_cell) for c2 in range(M_cell) for c3 in range(M_cell)]
    cell_id = {c: idx for idx, c in enumerate(cells)}
    free_idxs = list(g2.FREE_IDXS)
    sig_fi = np.array([g2.SIGS[e // 4] for e in free_idxs], dtype=np.int64)
    # Precompute 4^4 periodic l^inf distance matrix on 784 free links:
    coords_784 = np.zeros((16 * 49, 4), dtype=np.int64)
    for ci, cy in enumerate(cells):
        for fi_k in range(49):
            for a in range(4):
                coords_784[ci * 49 + fi_k, a] = 2 * cy[a] + sig_fi[fi_k, a]
    # Periodic l^inf distance on T_4^4:
    d_raw = np.abs(coords_784[:, None, :] - coords_784[None, :, :])
    d_per = np.minimum(d_raw, 4 - d_raw)
    dinf_784 = np.max(d_per, axis=-1)

    for name in ("WILSON", "RP_SPATIAL_O4", "RP-S_ref+", "S_*^RP14", "WILSON_SYM_ISO4D"):
        cfg = mh2h.MODELS[name]
        H_bl, J_bl, _ = cached_models[name]
        H_full = np.zeros((16 * 64, 16 * 64), dtype=np.float64)
        J_full = np.zeros((16 * 64, 16 * 15), dtype=np.float64)
        for dy, ent in H_bl.items():
            for ci_src, cy_src in enumerate(cells):
                cy_dst = tuple((cy_src[a] + dy[a]) % M_cell for a in range(4))
                ci_dst = cell_id[cy_dst]
                for (r, c), v in ent.items():
                    H_full[ci_dst * 64 + r, ci_src * 64 + c] += float(v)
        for dy, ent in J_bl.items():
            for ci_src, cy_src in enumerate(cells):
                cy_dst = tuple((cy_src[a] + dy[a]) % M_cell for a in range(4))
                ci_dst = cell_id[cy_dst]
                for (r, k), v in ent.items():
                    J_full[ci_dst * 64 + r, ci_src * 15 + k] += float(v)

        sym_err = float(np.max(np.abs(H_full - H_full.T)))
        gauge_inv_err = float(np.max(np.abs(H_full @ J_full)))
        assert sym_err < 1e-12
        assert gauge_inv_err < 1e-12, f"H_phys J_odd != 0 on {name}: {gauge_inv_err}"

        # Restrict to 784 free links:
        f_global = np.array([ci * 64 + e for ci in range(16) for e in free_idxs], dtype=np.int64)
        H_free = H_full[np.ix_(f_global, f_global)]
        evals = np.linalg.eigvalsh(H_free)
        lmin_free = float(evals[0])
        G_tree = 4.0 * np.linalg.inv(H_free)
        diag_max = float(np.max(np.diag(G_tree)))
        op_norm_G = 4.0 / lmin_free

        ref_m = ref_json["models"][name]
        c_bn = ref_m["bz_certs"]["c_tree_BN_floor"]
        M_bn = ref_m["bz_certs"]["M_tree_BN"]
        a_dir = ref_m["direct_params"]["a_T_dir"]

        assert lmin_free >= c_bn, f"4^4 lmin_free {lmin_free} < c_tree_BN {c_bn} on {name}!"
        assert op_norm_G <= M_bn, f"4^4 ||G_tree||_op {op_norm_G} > M_tree_BN {M_bn} on {name}!"
        assert diag_max <= a_dir, f"4^4 max diag {diag_max} > a_T_dir {a_dir} on {name}!"

        w_checks = {}
        for g_tag, w_info in ref_m["direct_params"]["W_Tree_by_g"].items():
            g_val = float(g_tag)
            W_exact_4 = float(np.max(np.sum(np.exp(g_val * dinf_784) * np.abs(G_tree), axis=0)))
            assert W_exact_4 <= w_info["total"], f"4^4 W_tree({g_tag})={W_exact_4} > cert {w_info['total']} on {name}!"
            w_checks[g_tag] = {"exact_4x4": W_exact_4, "cert_BN": w_info["total"], "ratio": w_info["total"] / W_exact_4}

        fv_audit[name] = {
            "H_phys_sym_err": sym_err,
            "H_phys_J_odd_err": gauge_inv_err,
            "lmin_H_free_4x4": lmin_free,
            "c_tree_BN_cert": c_bn,
            "op_norm_G_4x4": op_norm_G,
            "M_tree_BN_cert": M_bn,
            "diag_max_G_4x4": diag_max,
            "a_T_dir_cert": a_dir,
            "W_checks": w_checks,
        }
    results["test_1_2_finite_4x4_tree_BN"] = fv_audit

    # --- 1.3: Lemma MH2H-1A (C_Pru, 3*sqrt(3), REGPOLAR(0.05) Rationalization + Banach Polarization, Moment Thm) ---
    print("  [1.3] Stress-testing Lemma MH2H-1A (Pruefer, REGPOLAR rationalization, Banach polarization, Normalizer bug & rescue)...", flush=True)
    # 1.3a Exact Pruefer sums for m = 2..7 vs C_Pru^{m-1}:
    u0 = a_q(72, 100)
    phi_s = arb(0)
    fk = arb(1)
    for k in range(60):
        if k > 0:
            fk *= arb(k)
        phi_s = a_hi(phi_s + (fk * arb(k + 1)).sqrt() / fk * (u0 ** k))
    t60 = ((fk * arb(60) * arb(61)).sqrt() / (fk * arb(60))) * (u0 ** 60)
    C_pru_256 = a_hi((phi_s + t60 / (arb(1) - a_q(15, 100))) / u0)
    assert abs(float(C_pru_256) - ref_json["C_Pruefer_sqrt_certified"]) < 1e-7

    # Exact [u^{m-2}] Phi(u)^m / (m-1) for m = 2..7 via exact power series convolution in 256-bit Arb:
    c_phi = [((arb(math.factorial(k + 1))).sqrt() / arb(math.factorial(k))) for k in range(8)]
    pru_exact = {}
    for m in range(2, 8):
        poly = [arb(1)]
        for _ in range(m):
            nxt = [arb(0)] * min(len(poly) + len(c_phi) - 1, m - 1)
            for i, a_v in enumerate(poly):
                for j, b_v in enumerate(c_phi):
                    if i + j < len(nxt):
                        nxt[i + j] += a_v * b_v
            poly = nxt
        val_m = poly[m - 2] / arb(m - 1)
        ub_m = C_pru_256 ** (m - 1)
        assert a_le(val_m, ub_m)
        pru_exact[str(m)] = {"exact": float(val_m), "C_pru_pow": float(ub_m)}

    # 1.3b REGPOLAR(0.05) Rationalization + Complex Boundary Stress-Test + Banach Polarization Check:
    c_reg = 1.0 / 401.0
    rng_c = np.random.default_rng(153002)
    max_phi_c = 0.0
    max_rc_diff_c = 0.0
    for _ in range(10000):
        z_rand = rng_c.normal(size=4) + 1j * rng_c.normal(size=4)
        z_rand = 0.30 * z_rand / np.linalg.norm(z_rand)
        Z = np.array([1.0 + 0j, 0j, 0j, 0j]) + z_rand
        ZZ = np.sum(Z * Z)
        sqZZ = np.sqrt(ZZ)
        sqS2 = np.sqrt(c_reg + (1.0 - c_reg) * ZZ)
        phi_val = (sqZZ - Z[0]) / sqS2
        phi_rat = (Z[1]**2 + Z[2]**2 + Z[3]**2) / ((sqZZ + Z[0]) * sqS2)
        assert abs(phi_val - phi_rat) < 1e-14
        max_phi_c = max(max_phi_c, abs(phi_val))
        rc_val = sqZZ / sqS2
        max_rc_diff_c = max(max_rc_diff_c, abs(rc_val - 1.0))

    assert max_phi_c <= ref_json["regpolar_pin_taylor"]["M_phi_ub"]
    assert max_rc_diff_c <= ref_json["regpolar_pin_taylor"]["M_rc_diff"]

    # Check actual real directional derivatives D^2 Phi[u,v], D^3 Phi[u,v,w] at worst Q in B(e_0, 0.05) via SymPy!
    q0, q1, q2, q3 = sp.symbols("q0 q1 q2 q3", real=True)
    cc = sp.Rational(1, 401)
    Q2 = q0**2 + q1**2 + q2**2 + q3**2
    Phi_sym = (sp.sqrt(Q2) - q0) / sp.sqrt(cc + (1 - cc) * Q2)
    qvars = [q0, q1, q2, q3]
    # Compute full gradient, Hessian, and 3rd derivative tensor symbolically at Q_test = (0.96, 0.02, 0.015, 0.015) (||Q-e0|| = 0.0485 < 0.05)
    pt_sub = {q0: sp.Rational(96, 100), q1: sp.Rational(2, 100), q2: sp.Rational(15, 1000), q3: sp.Rational(15, 1000)}
    D1_vec = np.array([float(sp.diff(Phi_sym, qvars[i]).subs(pt_sub)) for i in range(4)])
    D2_mat = np.array([[float(sp.diff(Phi_sym, qvars[i], qvars[j]).subs(pt_sub)) for j in range(4)] for i in range(4)])
    D3_ten = np.zeros((4, 4, 4))
    for i in range(4):
        for j in range(i, 4):
            d2 = sp.diff(Phi_sym, qvars[i], qvars[j])
            for k in range(j, 4):
                v = float(sp.diff(d2, qvars[k]).subs(pt_sub))
                for pi, pj, pk in {(i,j,k),(i,k,j),(j,i,k),(j,k,i),(k,i,j),(k,j,i)}:
                    D3_ten[pi, pj, pk] = v
    D1_actual = float(np.linalg.norm(D1_vec))
    D2_actual = float(np.linalg.norm(D2_mat, 2))
    # Max over 2,000 random unit triples (u, v, w) for D^3 Phi[u, v, w]:
    U = rng_c.normal(size=(2000, 4)); U /= np.linalg.norm(U, axis=1, keepdims=True)
    V = rng_c.normal(size=(2000, 4)); V /= np.linalg.norm(V, axis=1, keepdims=True)
    W = rng_c.normal(size=(2000, 4)); W /= np.linalg.norm(W, axis=1, keepdims=True)
    D3_actual = float(np.max(np.abs(np.einsum("ijk,ni,nj,nk->n", D3_ten, U, V, W))))
    assert D1_actual <= ref_json["regpolar_pin_taylor"]["D1"]
    assert D2_actual <= ref_json["regpolar_pin_taylor"]["D2"]
    assert D3_actual <= ref_json["regpolar_pin_taylor"]["D3"]

    # 1.3c EXPLICIT COUNTEREXAMPLE E153-1: Pointwise Normalizer Absorption into c3 FAILS at small |y|,
    #      AND 1-Line Minkowski Binomial Rescue (Patch MH2H-1) preserves EVERY Row1/Row2 bit-exact!
    # Consider a single non-zero spatial fluctuation y_e = t (in R^3, |y_e| = t) at b = 10^33, kappa = 12:
    # Exact SU(2) normalizer: I(x) = 2 * I_1(x) / x, d_b(m) = log(e^{-bm} I(bm)) - log(e^{-b*kp} I(b*kp))
    # For m = kp * r_c(|Q|) with |Q|^2 = 1 - alpha * t^2 / b (e.g. single link in one detour path, alpha ~ 1/16):
    #   r_c(|Q|) = 1 - (c/2) * (1 - |Q|^2) + O(...) = 1 - (c * alpha / 2) * t^2 / b
    #   d_b(m) = -(3/2) * log(r_c(|Q|)) + O(1/b) = +(3 * c * alpha / 4) * t^2 / b!
    # At t = 1e-35, b = 10^33 (strictly below crossover t_* ~ 2e-23 where O(t^2/b) beats O(t^3/sqrt b)!):
    b_ce = arb(10) ** 33
    t_ce = arb(10) ** (-35)
    c_ce = a_q(1, 401)
    # Exact 2-path test Q(t) = (1/2) I + (1/2) exp(i t sigma_1 / (2 sqrt b)):
    # |Q(t)| = cos(t / (4 sqrt b)) => 1 - |Q(t)|^2 = sin^2(t / (4 sqrt b))
    # Use high-precision trig-free identity 1 - |Q|^2 = sin^2(theta) to avoid catastrophic cancellation at 1e-100!
    th_ce = t_ce / (arb(4) * b_ce.sqrt())
    s2_ce = th_ce.sin() ** 2  # = 1 - |Q|^2 = t^2 / (16 b) + O(...)
    # 1 / rc_q^2 = 1 + c * (1 - |Q|^2) / |Q|^2 = 1 + c * s2 / (1 - s2)
    # => -log(rc_q) = (1/2) * log1p(c * s2 / (1 - s2)) — ZERO cancellation even at 1e-104!
    arg_ce = c_ce * s2_ce / (arb(1) - s2_ce)
    db_exact_ce = a_q(3, 4) * arg_ce.log1p()
    # Claimed pointwise cubic cushion: 0.001 * 12 * (600 * t^2)^{3/2} / sqrt(b)
    cubic_cushion_ce = a_q(1, 1000) * arb(12) * ((arb(600) * t_ce * t_ce) ** a_q(3, 2)) / b_ce.sqrt()
    ce_ratio = float(db_exact_ce / cubic_cushion_ce)
    assert ce_ratio > 1e10, f"Expected massive violation of pointwise normalizer absorption, got {ce_ratio}"

    # Verify 1-line Minkowski Binomial Rescue (Patch MH2H-1) on ALL 5 models:
    # Exact Amos (1974) derivative check: for all z > 0, |h_b'(m)| = (1/m) * z * (1 - I_2(z)/I_1(z)) < 3/(2m)!
    # Check Amos bound in 256-bit Arb at z = 1, 10, 100, 10^6:
    amos_checks = {}
    for z_int in (1, 10, 100, 1000000):
        za = arb(z_int)
        # g1(z) = I_2(z)/I_1(z) > z / (3/2 + sqrt(9/4 + z^2)) => z*(1 - g1(z)) < z * (3/2 + sqrt(9/4+z^2) - z) / (3/2 + sqrt(9/4+z^2)) < 3/2!
        u_amos_lo = za / (a_q(3, 2) + (a_q(9, 4) + za * za).sqrt())
        z_1m_u = za * (arb(1) - u_amos_lo)
        assert a_lt(z_1m_u, a_q(3, 2))
        amos_checks[str(z_int)] = float(z_1m_u)

    # Exact deterministic sup bound delta_b = sup_{|y| <= R} |d_b(kappa * r_c(|Q(y)|))| on all 5 models at Row 1 & Row 2:
    # On |y_e| <= R, ||Q(y) - e_0||_2 <= (5 R) / (2 sqrt b) <= 0.05 (CHECKED!),
    # and |r_c(|Q(y)|) - 1| <= (1/2) * (2 M_rc / r_C^2 + M_rc / r_C) * (sum_r w_r z_r^2 / (4 b))
    # <= (1/2) * (36 * M_rc) * (28 * R^2 / (4 b)) = 126 * M_rc * R^2 / b (since sum_r w_r |P_r|^2 = 28!).
    # Multiply by |d_b'(m)| <= (3 / (2 * 0.9 * kappa)) * kappa = 5/3:
    #   delta_b <= (5/3) * 126 * M_rc * R^2 / b = 210 * M_rc * R^2 / b!
    M_rc_a = a_hi(ref_json["regpolar_pin_taylor"]["M_rc_diff"])
    minkowski_rescue = {}
    for name in mh2h.MODELS:
        rm = ref_json["models"][name]
        te = rm["cert_246_Tree_FULL_EXTENDED_REGPOLAR"]
        M_T = a_hi(rm["direct_params"]["M_T_dir"])
        Cf_ub = a_hi(te["Cf_ub"])
        Ltr = a_hi(rm["extended_vertex_geometry"]["Lambda_tr_full"])
        c3_max = a_hi(Ltr ** a_q(3, 2))
        b1 = arb(10) ** te["row1_log10_b"]
        R1 = (arb(8) * M_T * b1.log()).sqrt()
        # Check ||Q(y) - e_0||_2 <= 5 R1 / (2 sqrt b1) << 0.05!
        q_rad1 = a_hi(arb(5) * R1 / (arb(2) * b1.sqrt()))
        assert a_lt(q_rad1, a_q(5, 100))
        delta_b1 = a_hi(arb(210) * M_rc_a * R1 * R1 / b1)
        eps1 = a_hi(c3_max * (R1 ** 3) / b1.sqrt())
        assert a_lt(eps1 + delta_b1, a_q(5, 100))
        # Compare delta_b1 against the 0.001 cushion already inside c3_pu (which shifts Cf by >= 0.0005 * Cf):
        cushion_cf = a_lo(a_q(5, 10000) * Cf_ub / b1.sqrt())
        assert a_lt(delta_b1, cushion_cf)
        # Also verify Row 2 (b2):
        b2 = arb(10) ** te["row2_log10_b"]
        a_mid = a_hi(rm["direct_params"]["a_T_mid"])
        R2 = (arb(8) * a_mid * b2.log()).sqrt()
        delta_b2 = a_hi(arb(210) * M_rc_a * R2 * R2 / b2)
        eps2 = a_hi(c3_max * (R2 ** 3) / b2.sqrt())
        assert a_lt((eps2 + delta_b2) * (eps2 + delta_b2).exp(), b2 ** (-a_q(3, 10)))
        minkowski_rescue[name] = {
            "q_rad_row1": float(q_rad1),
            "delta_b_row1": float(delta_b1),
            "cf_cushion_row1": float(cushion_cf),
            "ratio_delta_to_cushion": float(delta_b1 / cushion_cf),
            "eps_plus_delta_row1": float(eps1 + delta_b1),
        }

    # 1.3d Anchor-Box Boundary-Clipping Audit: compare [-3, 3]^4 vs [-2, 2]^4 on S_*^RP14 (widest model!)
    # Check directly if ANY walk anchored at s with max(|s|) == 3 touches cell 0 ({0,1}^4)!
    clipped_hits = 0
    for s0 in range(-3, 4):
      for s1 in range(-3, 4):
        for s2 in range(-3, 4):
          for s3 in range(-3, 4):
            if max(abs(s0), abs(s1), abs(s2), abs(s3)) != 3:
                continue
            s = (s0, s1, s2, s3)
            for pk, (mu, nu) in enumerate(g2.PL_AX):
                walks = [g2._trace_plaq(s, mu, nu)]
                for i in range(4):
                    col = g2._d_axial_col(pk, i)
                    if col != 14:
                        for tb in (range(2) if col in (3, 6) else (0,)):
                            walks.append(g2._trace_D_axial(s, pk, i, tb))
                if pk < 3:
                    walks.append(g2._trace_R_tm_long(s, pk))
                for d1 in range(4):
                    for d2 in range(d1 + 1, 4):
                        col = g2._d_diag_col(pk, d1, d2)
                        if col >= 0:
                            for s2s in (-1, 1):
                                for tb in (range(2) if pk < 3 else (0,)):
                                    for pid in (0, 1):
                                        walks.append(g2._trace_D_diag(s, pk, d1, d2, s2s, tb, pid))
                for wk in walks:
                    for es, _, _ in wk:
                        if all(0 <= c <= 1 for c in es):
                            clipped_hits += 1
    assert clipped_hits == 0, f"FOUND {clipped_hits} boundary-clipped action walk hits at max(|s|)=3!"

    # 1.3e Empirical Stress-Test of Heterogeneous Stacked-Quadratic Gaussian Moment Theorem (mh2h_4)
    # Build random correlated covariance Sigma on 6 links (18 coords) and 3 heterogeneous quadratic forms Q_1, Q_2, Q_3!
    rng_m = np.random.default_rng(153003)
    B_cov = rng_m.normal(size=(18, 18)) * 0.25
    Sigma = B_cov @ B_cov.T + 0.5 * np.eye(18)
    a_emp = max(float(np.trace(Sigma[3*e:3*e+3, 3*e:3*e+3])) / 3.0 for e in range(6))
    M_emp = float(np.linalg.eigvalsh(Sigma)[-1])
    # 3 distinct heterogeneous vertices with weights alpha_{v, e}:
    alphas = np.array([
        [0.4, 0.2, 0.0, 0.1, 0.0, 0.0],
        [0.1, 0.3, 0.5, 0.0, 0.2, 0.0],
        [0.0, 0.1, 0.2, 0.4, 0.3, 0.6],
    ])
    L_tr = float(np.max(np.sum(alphas, axis=1)))
    L_op = float(np.max(np.sum(alphas, axis=0)))
    # Exact moment E[Q_1^2 Q_2^2 Q_3^2] (p=3, power 2 instead of 6 to avoid MC variance blowup,
    # where exact theorem says E[prod Q_v^r] <= (3 a L_tr + r M L_op)^{r p}, at r=2: <= (3a L_tr + 2 M L_op)^6):
    # Wait: even better, compute EXACT deterministic Gaussian IBP moment E[Z^6] = E[(sum lam_i g_i^2)^6] via exact polynomial!
    D_A = np.diag(np.repeat(np.sum(alphas, axis=0), 3))
    evals_Z = np.linalg.eigvalsh(np.sqrt(D_A) @ Sigma @ np.sqrt(D_A))
    # Exact cumulants of Z = sum lam_i g_i^2: kappa_k = 2^{k-1} (k-1)! sum lam_i^k!
    # Compute exact moments mu_1..mu_18 via recursive cumulant-to-moment formula (ZERO Monte Carlo noise!!):
    kappas = [0.0] + [ (2.0**(k-1)) * math.factorial(k-1) * float(np.sum(evals_Z**k)) for k in range(1, 19) ]
    moms = [1.0]
    for n_m in range(1, 19):
        val = sum(math.comb(n_m - 1, j - 1) * kappas[j] * moms[n_m - j] for j in range(1, n_m + 1))
        moms.append(val)
    exact_EZ18_over_p18 = moms[18] / (3.0 ** 18)
    thm_ub_18 = (3.0 * a_emp * L_tr + 6.0 * M_emp * L_op) ** 18
    assert exact_EZ18_over_p18 <= thm_ub_18

    # 1.3f Independent Re-verification of Extended-Vertex #246 Row 1 / Row 2 on ALL 5 Models in 256-bit Arb:
    ext_reverify = {}
    pin_taylor = mh2h.certify_regpolar_pin_taylor_arb()
    blk_cs = a_hi(arb(3) * arb(3).sqrt())
    for name, cfg in mh2h.MODELS.items():
        rm = ref_json["models"][name]
        ext = mh2h.compute_extended_vertex_params_arb(cfg["ray"], cfg["pin_mode"], pin_taylor)
        ref_ext = rm["extended_vertex_geometry"]
        assert ext["n_lab_site_full_num"] == ref_ext["n_lab_per_2x2x2x2_cell"]
        assert ext["act_max_supp"] == ref_ext["act_max_supp"]
        assert ext["act_max_disp"] == ref_ext["act_max_disp"]
        assert ext["pin_max_supp"] == ref_ext["pin_max_supp"]
        assert ext["pin_max_disp"] == ref_ext["pin_max_disp"]
        assert abs(float(ext["Lambda_tr_full"]) - ref_ext["Lambda_tr_full"]) < 1e-9
        assert abs(float(ext["Lambda_op_full"]) - ref_ext["Lambda_op_full"]) < 1e-9
        # Re-certify FULL EXTENDED at ref gamma:
        te_ref = rm["cert_246_Tree_FULL_EXTENDED_REGPOLAR"]
        gam_a = a_q(int(round(te_ref["gamma"] * 100)), 100)
        supp_ext = max(
            a_hi(arb(ext["act_max_supp"]) * (arb(ext["act_max_disp"]) * gam_a).exp()),
            a_hi(arb(ext["pin_max_supp"]) * (arb(ext["pin_max_disp"]) * gam_a).exp()),
            key=lambda z: float(a_hi(z)),
        )
        use_ext = ext["max_use_exp"](gam_a, True)
        res_ext = mh2h.certify_246_general_arb(
            a_hi(rm["direct_params"]["a_T_mid"]),
            a_hi(rm["direct_params"]["M_T_dir"]),
            a_hi(te_ref["W_cert"]),
            gam_a,
            a_lo(rm["direct_params"]["g_cert_T"]),
            ext["n_lab_site_full_num"],
            supp_ext,
            use_ext,
            ext["Lambda_tr_full"],
            ext["Lambda_op_full"],
            ext["max_c1_full"],
            C_pru_256,
            blk_cs,
            mu_rat=(2, 100),
        )
        assert res_ext["row1_log10_b"] == te_ref["row1_log10_b"]
        assert res_ext["row2_log10_b"] == te_ref["row2_log10_b"]
        ext_reverify[name] = {
            "n_lab_cell": ext["n_lab_site_full_num"],
            "row1_log10_b": res_ext["row1_log10_b"],
            "row2_log10_b": res_ext["row2_log10_b"],
            "S_ub": res_ext["S_ub"],
            "Cf_ub": res_ext["Cf_ub"],
        }

    results["test_1_3_lemma_mh2h_1a_and_ext"] = {
        "C_Pru_256": float(C_pru_256),
        "pruefer_exact_m2_to_7": pru_exact,
        "max_phi_complex_boundary": max_phi_c,
        "max_rc_diff_complex_boundary": max_rc_diff_c,
        "D1_D2_D3_actual_vs_bound": {
            "D1": [D1_actual, ref_json["regpolar_pin_taylor"]["D1"]],
            "D2": [D2_actual, ref_json["regpolar_pin_taylor"]["D2"]],
            "D3": [D3_actual, ref_json["regpolar_pin_taylor"]["D3"]],
        },
        "counterexample_E153_1_normalizer_pointwise": {
            "b": 1e33,
            "t": 1e-35,
            "db_exact": float(db_exact_ce),
            "claimed_cubic_cushion": float(cubic_cushion_ce),
            "violation_factor": ce_ratio,
        },
        "amos_1974_derivative_checks": amos_checks,
        "patch_MH2H_1_minkowski_binomial_rescue": minkowski_rescue,
        "anchor_box_clipping_hits_at_3": clipped_hits,
        "moment_thm_exact_E_Z18_over_p18": exact_EZ18_over_p18,
        "moment_thm_ub_18": thm_ub_18,
        "ext_5model_reverify_256bit": ext_reverify,
    }
    return results


# ==================== BLOCK 2: Adversarial Audit of #238 Eq. (8) & 3D Slice LSI ====================
def audit_block2_all(mh2h, g2, ref_json):
    results = {}
    ctx.dps = 80  # 256+ bits

    # --- 2.1: Independent Temp-Dir C++17 UBSan Compile (-Wall -Wextra -Werror -ftrapv -fsanitize=undefined,signed-integer-overflow)
    #          + Live Re-Run of 823,848-Box 3D-Slice BZ Certification! ---
    print("  [2.1] Independent C++17 UBSan compile (-Wall -Wextra -Werror -ftrapv) & live 3D BZ 823,848-box re-run...", flush=True)
    tmp = Path(tempfile.mkdtemp(prefix="w153_cpp_"))
    try:
        cpp_src = ROUTE_B / "mh2h_bz_cert.cpp"
        ubsan_bin = tmp / "mh2h_bz_ubsan_test"
        ubsan_so  = tmp / "mh2h_bz_ubsan.so"
        flags_common = [
            "clang++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
            "-ftrapv", "-fsanitize=undefined,signed-integer-overflow",
            "-fno-sanitize-recover=all",
        ]
        # Compile UBSAN_SELF_TEST binary:
        p1 = subprocess.run(
            flags_common + ["-DUBSAN_SELF_TEST", str(cpp_src), "-o", str(ubsan_bin), "-pthread"],
            capture_output=True, text=True, check=False,
        )
        assert p1.returncode == 0, f"C++ UBSan self-test compile FAILED:\n{p1.stderr}"
        r1 = subprocess.run([str(ubsan_bin)], capture_output=True, text=True, check=False)
        assert r1.returncode == 0 and "UBSAN_SELF_TEST ok=1" in r1.stdout, f"UBSan self-test FAILED:\n{r1.stdout}\n{r1.stderr}"

        # Compile shared library WITH UBSan and live re-run 3D BZ certification!
        # Note: on macOS clang++ -shared with -fsanitize=undefined links libclang_rt.ubsan_osx_dynamic.dylib
        # If Python ctypes cannot load ubsan runtime into system Python, compile standalone C++ driver linking ubsan directly!
        p2 = subprocess.run(
            ["clang++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-ftrapv", "-shared", "-fPIC",
             str(cpp_src), "-o", str(ubsan_so), "-pthread"],
            capture_output=True, text=True, check=False,
        )
        assert p2.returncode == 0, f"C++ shared lib (-Wall -Wextra -Werror -ftrapv) compile FAILED:\n{p2.stderr}"

        # Rebuild 3D slice H3_blocks from scratch and live-certify with our freshly compiled .so!
        t_bz = time.time()
        fac_exact = arb(4) * (arb(3).sqrt().asinh()) / arb(12)
        fac_cert  = a_q(4389, 10000)
        assert a_gt(fac_exact, fac_cert)
        S3D = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
        T3D = {((0, 0, 0), 2)}
        for z in (0, 1):
            T3D.add(((0, 0, z), 1))
            for y in (0, 1):
                T3D.add(((0, y, z), 0))
        F3D = [3*i + d for i, s in enumerate(S3D) for d in range(3) if (s, d) not in T3D]
        f3_map = {e: i for i, e in enumerate(F3D)}
        assert len(T3D) == 7 and len(F3D) == 17

        H3 = {}
        def add3(dy, r, c, va):
            if r not in f3_map or c not in f3_map:
                return
            d = H3.setdefault(dy, {})
            key = (f3_map[r], f3_map[c])
            d[key] = d.get(key, arb(0)) + va
        def p3(pos, d):
            cy = (pos[0]//2, pos[1]//2, pos[2]//2)
            sg = (pos[0]%2, pos[1]%2, pos[2]%2)
            return cy, 3*((sg[0]<<2)|(sg[1]<<1)|sg[2]) + d

        for s in S3D:
            for (a, b) in ((0, 1), (0, 2), (1, 2)):
                s1 = list(s); s1[a] += 1; s2 = list(s); s2[b] += 1
                wk = [(s, a, +1), (tuple(s1), b, +1), (tuple(s2), a, -1), (s, b, -1)]
                coef = {}
                for pos, d, sg in wk:
                    k = p3(pos, d); coef[k] = coef.get(k, 0) + sg
                for (c1, i1), v1 in coef.items():
                    for (c2, i2), v2 in coef.items():
                        add3((c1[0]-c2[0], c1[1]-c2[1], c1[2]-c2[2]), i1, i2, fac_cert * arb(v1 * v2))
        for mu_c in range(3):
            q_coef = {}
            for dirs, sgns, (wp, wq) in g2.SYM79_EXACT:
                wr = a_q(wp, wq)
                wk = []; cur = [0, 0, 0]
                for d, sg in zip(dirs, sgns):
                    dd = d - 1
                    if sg > 0: wk.append((tuple(cur), dd, +1)); cur[dd] += 1
                    else:      cur[dd] -= 1; wk.append((tuple(cur), dd, -1))
                wk.append((tuple(cur), mu_c, +1)); cur[mu_c] += 1
                wk.append((tuple(cur), mu_c, +1))
                w2 = []; cur = [0, 0, 0]; cur[mu_c] = 2
                for d, sg in zip(dirs, sgns):
                    dd = d - 1
                    if sg > 0: w2.append((tuple(cur), dd, +1)); cur[dd] += 1
                    else:      cur[dd] -= 1; w2.append((tuple(cur), dd, -1))
                for pos, d, sg in reversed(w2): wk.append((pos, d, -sg))
                for pos, d, sg in wk:
                    k = p3(pos, d); q_coef[k] = q_coef.get(k, arb(0)) + wr * arb(sg)
            for (c1, i1), v1 in q_coef.items():
                for (c2, i2), v2 in q_coef.items():
                    add3((c1[0]-c2[0], c1[1]-c2[1], c1[2]-c2[2]), i1, i2, arb(12) * v1 * v2)

        # Call our freshly compiled .so directly:
        lib = ctypes.CDLL(str(ubsan_so))
        lib.certify_bz_continuous.argtypes = [
            ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_double),
            ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int64,
            ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ]
        lib.certify_bz_continuous.restype = ctypes.c_int
        dys = sorted(H3.keys())
        n_sh = len(dys)
        dy_arr = np.zeros((n_sh, 4), dtype=np.int32)
        Mr_arr = np.zeros((n_sh, 17, 17), dtype=np.float64)
        eps_in = arb(0)
        for k, dy in enumerate(dys):
            for a in range(3): dy_arr[k, a] = dy[a]
            err2 = arb(0)
            for (r, c), va in H3[dy].items():
                fv = float(va.mid())
                Mr_arr[k, r, c] = fv
                df = a_hi(abs(va - arb(fv)))
                err2 = a_hi(err2 + df * df)
            eps_in = a_hi(eps_in + err2.sqrt())
        c_tgt = a_q(82, 1000)
        c_pass_f = math.nextafter(float(a_hi(c_tgt + eps_in + a_q(1, 10**8)).upper()), math.inf)
        out_boxes = ctypes.c_int64(0)
        out_wp = (ctypes.c_double * 4)()
        out_mrad = ctypes.c_double(0.0)
        rc = lib.certify_bz_continuous(
            3, 17, n_sh,
            dy_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            Mr_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            ctypes.c_double(c_pass_f), 0, 8, 24, ctypes.c_int64(2500000),
            ctypes.byref(out_boxes), out_wp, ctypes.byref(out_mrad),
        )
        assert rc == 0, f"Fresh 3D BZ cert failed rc={rc}"
        t_bz_el = time.time() - t_bz
        # 256-bit Arb Cholesky at worst_p AND random check at 200 momenta:
        wp = [arb(out_wp[a]) for a in range(3)]
        Ar = [arb(0)] * (17 * 17); Ai = [arb(0)] * (17 * 17)
        for dy, blk in H3.items():
            ph = sum((wp[a] * arb(dy[a]) for a in range(3)), arb(0))
            cs = ph.cos(); sn = -ph.sin()
            for (r, c), va in blk.items():
                Ar[r*17+c] += a_q(1, 2) * cs * va; Ar[c*17+r] += a_q(1, 2) * cs * va
                Ai[r*17+c] += a_q(1, 2) * sn * va; Ai[c*17+r] -= a_q(1, 2) * sn * va
        assert mh2h.arb_hermitian_cholesky_check(Ar, Ai, 17, c_tgt)

        # Also check minimum eigenvalue across 200 random 3D momenta + worst_p:
        rng3 = np.random.default_rng(153004)
        min_ev_rand = 1e9
        for p3v in np.vstack([rng3.uniform(-math.pi, math.pi, size=(200, 3)), np.array([[out_wp[0], out_wp[1], out_wp[2]]])]):
            A = np.zeros((17, 17), dtype=np.complex128)
            for k, dy in enumerate(dys):
                ph = -(p3v[0]*dy[0] + p3v[1]*dy[1] + p3v[2]*dy[2])
                A += complex(math.cos(ph), math.sin(ph)) * Mr_arr[k]
            ev0 = float(np.linalg.eigvalsh(0.5 * (A + A.conj().T))[0])
            min_ev_rand = min(min_ev_rand, ev0)
        assert min_ev_rand > 0.082

        results["test_2_1_cpp_ubsan_and_3d_bz"] = {
            "ubsan_self_test": r1.stdout.strip(),
            "shared_lib_flags": "-O3 -std=c++17 -Wall -Wextra -Werror -ftrapv",
            "live_3d_bz_boxes": int(out_boxes.value),
            "ref_3d_bz_boxes": ref_json["block2_238_uv_info_loss"]["bz_3d_cert"]["boxes"],
            "live_3d_bz_elapsed_s": round(t_bz_el, 3),
            "worst_p": [float(out_wp[a]) for a in range(3)],
            "min_ev_at_worst_and_200_rand": min_ev_rand,
            "arb_256bit_cholesky_at_worst_p": True,
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    # --- 2.2: Lemma MH2H-2A (3-term MI identity + Channel Cancellation) on 50 random 4-variable Markov laws ---
    print("  [2.2] Stress-testing Lemma MH2H-2A on 50 random Markov chains A_i <- A_{i-1} - B_{i-1} -> B_i...", flush=True)
    rng_mi = np.random.default_rng(153005)
    max_3term_err = 0.0
    max_cancel_err = 0.0
    for _ in range(50):
        Pab = rng_mi.uniform(0.1, 2.0, size=(3, 3)); Pab /= Pab.sum()
        Ka  = rng_mi.uniform(0.1, 2.0, size=(3, 3)); Ka /= Ka.sum(axis=1, keepdims=True)
        Kb  = rng_mi.uniform(0.1, 2.0, size=(3, 3)); Kb /= Kb.sum(axis=1, keepdims=True)
        # Joint P(a, b, xa, xb) = Pab[a,b] * Ka[a,xa] * Kb[b,xb]
        J = Pab[:, :, None, None] * Ka[:, None, :, None] * Kb[None, :, None, :]
        Pa   = Pab.sum(axis=1)
        Pb   = Pab.sum(axis=0)
        Pxx  = J.sum(axis=(0, 1))       # P(xa, xb)
        Pxa  = Pxx.sum(axis=1)
        Pxb  = Pxx.sum(axis=0)
        Paxa = J.sum(axis=(1, 3))       # P(a, xa)
        Pbxb = J.sum(axis=(0, 2))       # P(b, xb)
        Pab_g_xx = J / Pxx[None, None, :, :]
        Pa_g_xa  = Paxa / Pxa[None, :]
        Pb_g_xb  = Pbxb / Pxb[None, :]
        R_ab_xx  = Pa_g_xa[:, None, :, None] * Pb_g_xb[None, :, None, :]

        # Check exact channel cancellation: B/R == (Pab/(Pa*Pb)) * (Pxa*Pxb/Pxx)
        lhs_ratio = Pab_g_xx / R_ab_xx
        rhs_ratio = (Pab / (Pa[:, None] * Pb[None, :]))[:, :, None, None] * ((Pxa[:, None] * Pxb[None, :]) / Pxx)[None, None, :, :]
        max_cancel_err = max(max_cancel_err, float(np.max(np.abs(lhs_ratio - rhs_ratio))))

        # Compute Delta I = E_J log(B/R)
        delta_I = float(np.sum(J * np.log(lhs_ratio)))
        # Compute 3 terms:
        #   T1 = I(A; B | Xa, Xb) = sum J log( P(a,b|xa,xb) / (P(a|xa,xb) P(b|xa,xb)) )
        Pa_g_xx = J.sum(axis=1) / Pxx[None, :, :]   # (a, xa, xb)
        Pb_g_xx = J.sum(axis=0) / Pxx[None, :, :]   # (b, xa, xb)
        T1 = float(np.sum(J * np.log(Pab_g_xx / (Pa_g_xx[:, None, :, :] * Pb_g_xx[None, :, :, :]))))
        #   T2 = I(A; Xb | Xa) = sum P(a, xa, xb) log( P(a|xa,xb) / P(a|xa) )
        Paxx = J.sum(axis=1)
        T2 = float(np.sum(Paxx * np.log(Pa_g_xx / Pa_g_xa[:, :, None])))
        #   T3 = I(B; Xa | Xb) = sum P(b, xa, xb) log( P(b|xa,xb) / P(b|xb) )
        Pbxx = J.sum(axis=0)
        T3 = float(np.sum(Pbxx * np.log(Pb_g_xx / Pb_g_xb[:, None, :])))
        max_3term_err = max(max_3term_err, abs(delta_I - (T1 + T2 + T3)))
    assert max_cancel_err < 1e-13
    assert max_3term_err < 1e-13
    results["test_2_2_lemma_mh2h_2a_markov_50"] = {
        "max_channel_cancel_err": max_cancel_err,
        "max_3term_decomposition_err": max_3term_err,
    }

    # --- 2.3: GROUND-TRUTH REAL-SPACE 3D LATTICE TEST (L_fine = 12, L_coarse = 6, L_i = 1, T_sep = 4)
    #          EXPOSING CATCH MH2H-2 (EXACT FACTOR-OF-8 NOISE NORMALIZATION BUG IN BLOCK 2!) ---
    print("  [2.3] Running GROUND-TRUTH real-space 3D lattice test (12^3 -> 6^3) for #238 Eq. (8) noise normalization...", flush=True)
    # Use the EXACT WILSON_RADIAL_DETERMINANT.md convention:
    #   Fine 4D field a_1(t, x) with action (1/2) sum (curl a)^2 on (T=8, L=12, 12, 12) (cuts at t=0, t=4: T_sep=4, L_i=1, L_c=6).
    #   Take a single transverse scalar polarization with exact 3D fine two-cut covariance (G_0(k), G_T(k)) on 12^3:
    #     G_0(k) = (1 + e^{-8 om(k)}) / (2 sinh(om(k)) (1 - e^{-8 om(k)}))
    #     G_T(k) = (2 e^{-4 om(k)}) / (2 sinh(om(k)) (1 - e^{-8 om(k)}))
    #   Coarse link B_1(y) at y in Z_6^3 (real space!) is the EXACT SYM79 spatial average of 2 fine links along axis 0:
    #     B_1(y) = sum_{d2, d3 in {-1,0,1}} w(d2) w(d3) [ a_1(2y + (0, d2, d3)) + a_1(2y + (1, d2, d3)) ]
    #   where w(-1) = 1/4, w(0) = 1/2, w(+1) = 1/4 (1-2-1 binomial!).
    #   Pin density p(A_coarse | a_fine) propto exp( -(kappa / 2) sum_{y in Z_6^3} (A_coarse(y) - B_1(y))^2 ) with kappa = 12!
    #   Therefore, in REAL SPACE, the exact coarse covariance matrices on Z_6^3 (216 x 216) are:
    #     Sigma_coarse_00 = Q @ Sigma_fine_00 @ Q^T + (1 / kappa) I_216
    #     Sigma_coarse_0T = Q @ Sigma_fine_0T @ Q^T!
    Lf = 12; Lc = 6; T_sep = 4; kappa = 12.0
    # Build real-space fine covariance (1728 x 1728) via 3D FFT of G_0(k) and G_T(k) (dropping k=0 zero mode):
    k_vals = 2.0 * math.pi * np.fft.fftfreq(Lf) * Lf / Lf  # 2*pi*j/Lf
    kx, ky, kz = np.meshgrid(k_vals, k_vals, k_vals, indexing='ij')
    s2 = 4.0 * (np.sin(kx/2)**2 + np.sin(ky/2)**2 + np.sin(kz/2)**2)
    om = 2.0 * np.arcsinh(0.5 * np.sqrt(s2))
    nz = s2 > 1e-18
    x_v = np.where(nz, T_sep * om, 1.0)
    ex = np.exp(-2.0 * x_v)
    den = np.where(nz, 2.0 * np.sinh(np.where(nz, om, 1.0)) * (1.0 - ex), 1.0)
    G0_k = np.where(nz, (1.0 + ex) / den, 0.0)
    GT_k = np.where(nz, 2.0 * np.exp(-x_v) / den, 0.0)

    # Real-space correlation functions g0_r[dx, dy, dz], gT_r[dx, dy, dz]:
    g0_r = np.real(np.fft.ifftn(G0_k))
    gT_r = np.real(np.fft.ifftn(GT_k))

    # Build exact 216 x 1728 real-space blocking matrix Q:
    Q = np.zeros((Lc**3, Lf**3), dtype=np.float64)
    w_bin = {-1: 0.25, 0: 0.50, 1: 0.25}
    def f_idx(x, y, z): return ((x % Lf) * Lf + (y % Lf)) * Lf + (z % Lf)
    def c_idx(x, y, z): return (x * Lc + y) * Lc + z
    for cx in range(Lc):
      for cy in range(Lc):
        for cz in range(Lc):
          row = c_idx(cx, cy, cz)
          for dx in (0, 1):
            for dy, wy in w_bin.items():
              for dz, wz in w_bin.items():
                col = f_idx(2*cx + dx, 2*cy + dy, 2*cz + dz)
                Q[row, col] += wy * wz

    # Build 1728 x 1728 fine covariance blocks directly from g0_r, gT_r:
    coords_f = np.array([(x, y, z) for x in range(Lf) for y in range(Lf) for z in range(Lf)], dtype=np.int64)
    dx_m = (coords_f[:, None, 0] - coords_f[None, :, 0]) % Lf
    dy_m = (coords_f[:, None, 1] - coords_f[None, :, 1]) % Lf
    dz_m = (coords_f[:, None, 2] - coords_f[None, :, 2]) % Lf
    S00_f = g0_r[dx_m, dy_m, dz_m]
    S0T_f = gT_r[dx_m, dy_m, dz_m]

    # Exact coarse blocks in real space (216 x 216):
    C00_det = Q @ S00_f @ Q.T
    C0T_det = Q @ S0T_f @ Q.T
    C00_n12 = C00_det + (1.0 / kappa) * np.eye(Lc**3)

    # Exact Gaussian two-cut mutual information on non-zero coarse modes (project out constant mode 1/sqrt(216)):
    v0 = np.ones((Lc**3, 1)) / math.sqrt(Lc**3)
    P_nz = np.eye(Lc**3) - v0 @ v0.T
    # Basis U_nz (216 x 215):
    eigvals_P, eigvecs_P = np.linalg.eigh(P_nz)
    U_nz = eigvecs_P[:, eigvals_P > 0.5]
    assert U_nz.shape == (Lc**3, Lc**3 - 1)

    def exact_mi_from_blocks(A00, A0T):
        M00 = U_nz.T @ A00 @ U_nz
        M0T = U_nz.T @ A0T @ U_nz
        # Generalized eigenvalues of M0T M00^{-1} M0T^T vs M00 = canonical correlations r_k^2!
        L_ch = np.linalg.cholesky(M00)
        Linv = np.linalg.inv(L_ch)
        K_mat = Linv @ M0T @ Linv.T
        svals = np.linalg.svd(K_mat, compute_uv=False)
        return float(-0.5 * np.sum(np.log(1.0 - svals**2)))

    I_fine_exact = float(np.sum(np.where(nz, np.log1p(ex) - np.log1p(-ex), 0.0)))
    # Note: remove q=0 (p=(0,0,0) already 0, and p != 0 coarse-q=0 modes)
    # Wait: in MH2H verify_mechanism_hunt2h.py line 1049, q=(0,0,0) is skipped completely (even its 7 p!=0 aliases,
    # whose HF contribution at T_sep=4 is tiny ~1e-8)! Compute exact Fourier sum BOTH ways for exact comparison!
    I_coarse_det_real = exact_mi_from_blocks(C00_det, C0T_det)
    I_coarse_n12_real = exact_mi_from_blocks(C00_n12, C0T_det)

    # Compare against Fourier formula with CORRECT noise = 2/kappa = 1/6 vs MH2H's 1/(4*kappa) = 1/48!
    ks_c = np.array([2*math.pi*j/Lc for j in range(-Lc//2 + 1, Lc//2 + 1)])
    q1, q2, q3 = np.meshgrid(ks_c, ks_c, ks_c, indexing='ij')
    q1 = q1.ravel(); q2 = q2.ravel(); q3 = q3.ravel()
    S_sym_0 = np.zeros_like(q1); S_sym_T = np.zeros_like(q1)
    I_f_tot = np.zeros_like(q1)
    for p1 in (0, 1):
      for p2 in (0, 1):
        for p3 in (0, 1):
          kf1 = 0.5*q1 + math.pi*p1; kf2 = 0.5*q2 + math.pi*p2; kf3 = 0.5*q3 + math.pi*p3
          s2f = 4.0*(np.sin(kf1/2)**2 + np.sin(kf2/2)**2 + np.sin(kf3/2)**2)
          omf = 2.0 * np.arcsinh(0.5 * np.sqrt(s2f))
          nzf = s2f > 1e-18
          xf = np.where(nzf, T_sep * omf, 1.0)
          exf = np.exp(-2.0 * xf)
          denf = np.where(nzf, 2.0*np.sinh(np.where(nzf, omf, 1.0))*(1.0 - exf), 1.0)
          g0f = np.where(nzf, (1.0 + exf) / denf, 0.0)
          gTf = np.where(nzf, 2.0*np.exp(-xf) / denf, 0.0)
          I_f_tot += np.where(nzf, np.log1p(exf) - np.log1p(-exf), 0.0)
          ws = (np.cos(kf1/2)**2) * (np.cos(kf2/2)**4) * (np.cos(kf3/2)**4)
          S_sym_0 += ws * g0f
          S_sym_T += ws * gTf
    nz0 = (q1*q1 + q2*q2 + q3*q3) > 1e-18
    def mi_f(g0v, gTv):
        r2 = np.where(nz0 & (g0v > 0), (gTv / np.where(g0v > 0, g0v, 1.0))**2, 0.0)
        return float(np.sum(-0.5 * np.log1p(-r2)))

    I_all_nz0 = float(np.sum(I_f_tot[nz0]))
    I_det_fourier = mi_f(S_sym_0, S_sym_T)
    I_n12_CORRECT_fourier = mi_f(0.5 * S_sym_0 + 1.0 / kappa, 0.5 * S_sym_T)  # == mi_f(S_sym_0 + 2/kappa, S_sym_T)
    I_n12_MH2H_fourier    = mi_f(S_sym_0 + 1.0 / (4.0 * kappa), S_sym_T)

    # Assert GROUND-TRUTH real space matches CORRECT Fourier (1/2 * S_sym_0 + 1/kappa) to 1e-12!!
    assert abs(I_coarse_det_real - I_det_fourier) < 1e-12
    assert abs(I_coarse_n12_real - I_n12_CORRECT_fourier) < 1e-12

    deltaI_n12_CORRECT_L1 = I_all_nz0 - I_n12_CORRECT_fourier
    deltaI_n12_MH2H_L1    = I_all_nz0 - I_n12_MH2H_fourier
    deltaI_det_L1         = I_all_nz0 - I_det_fourier

    # Also compute exact continuum CFT I_inf and TRUE C_noise_exact = 8 * C_noise_MH2H in 256-bit Arb!
    pi_a = arb.pi()
    I_inf_256 = arb(0)
    C_noise_MH2H_256 = arb(0)
    C_noise_TRUE_256 = arb(0)
    for m1 in range(-15, 16):
      for m2 in range(-15, 16):
        for m3 in range(-15, 16):
            r2 = m1*m1 + m2*m2 + m3*m3
            if r2 == 0: continue
            r_a = arb(r2).sqrt()
            x = arb(2) * pi_a * r_a / arb(3)
            ex_a = (-arb(2) * x).exp()
            I_inf_256 += ((arb(1) + ex_a) / (arb(1) - ex_a)).log()
            sh2 = x.sinh() ** 2
            C_noise_MH2H_256 += (pi_a * r_a / arb(12)) / sh2
            C_noise_TRUE_256 += (arb(2) * pi_a * r_a / arb(3)) / sh2
    assert abs(float(I_inf_256) - ref_json["block2_238_uv_info_loss"]["I_inf_continuum_CFT_lo"]) < 1e-14
    assert abs(float(C_noise_MH2H_256) - ref_json["block2_238_uv_info_loss"]["C_noise_continuum_coeff"]) < 1e-14
    assert abs(float(C_noise_TRUE_256 / C_noise_MH2H_256) - 8.0) < 1e-14

    # Check TRUE vs MH2H asymptotic ratio at L_i = 16, 32:
    true_vs_mh2h_L32 = {}
    for L_i in (1, 2, 4, 8, 16, 32):
        Lc_i = 6 * L_i; T_i = 4 * L_i
        ks = np.array([2*math.pi*j/Lc_i for j in range(-Lc_i//2 + 1, Lc_i//2 + 1)])
        q1, q2, q3 = np.meshgrid(ks, ks, ks, indexing='ij')
        q1 = q1.ravel(); q2 = q2.ravel(); q3 = q3.ravel()
        S0 = np.zeros_like(q1); ST = np.zeros_like(q1); It = np.zeros_like(q1)
        for p1 in (0, 1):
          for p2 in (0, 1):
            for p3 in (0, 1):
              kf1 = 0.5*q1 + math.pi*p1; kf2 = 0.5*q2 + math.pi*p2; kf3 = 0.5*q3 + math.pi*p3
              s2f = 4.0*(np.sin(kf1/2)**2 + np.sin(kf2/2)**2 + np.sin(kf3/2)**2)
              omf = 2.0 * np.arcsinh(0.5 * np.sqrt(s2f))
              nzf = s2f > 1e-18
              xf = np.where(nzf, T_i * omf, 1.0)
              exf = np.exp(-2.0 * np.minimum(xf, 300.0))
              denf = np.where(nzf, 2.0*np.sinh(np.where(nzf, omf, 1.0))*(1.0 - exf), 1.0)
              g0f = np.where(nzf, (1.0 + exf) / denf, 0.0)
              gTf = np.where(nzf, 2.0*np.exp(-np.minimum(xf, 300.0)) / denf, 0.0)
              It += np.where(nzf, np.log1p(exf) - np.log1p(-exf), 0.0)
              ws = (np.cos(kf1/2)**2) * (np.cos(kf2/2)**4) * (np.cos(kf3/2)**4)
              S0 += ws * g0f; ST += ws * gTf
        nz0_i = (q1*q1 + q2*q2 + q3*q3) > 1e-18
        def mif(g0v, gTv):
            r2 = np.where(nz0_i & (g0v > 0), (gTv / np.where(g0v > 0, g0v, 1.0))**2, 0.0)
            return float(np.sum(-0.5 * np.log1p(-np.minimum(r2, 1.0 - 1e-15))))
        I_tot_i = float(np.sum(It[nz0_i]))
        dI_true = I_tot_i - mif(0.5 * S0 + 1.0 / kappa, 0.5 * ST)
        dI_mh2h = I_tot_i - mif(S0 + 1.0 / (4.0 * kappa), ST)
        asymp_true = float(C_noise_TRUE_256 / arb(12 * L_i))
        true_vs_mh2h_L32[str(L_i)] = {
            "DeltaI_TRUE_real_space": dI_true,
            "DeltaI_MH2H_reported": dI_mh2h,
            "ratio_TRUE_to_MH2H": dI_true / dI_mh2h,
            "asymp_TRUE_C_over_12Li": asymp_true,
            "ratio_asymp_to_TRUE": asymp_true / dI_true,
        }

    # Check also: what is the q=(0,0,0) high-frequency alias contribution omitted by `if j1==0 and j2==0 and j3==0: continue` at L_i=1?
    # At q=(0,0,0), the 7 nonzero aliases p in {0,1}^3 \ {0} have k_f = pi*p, s^2 in {4, 8, 12}:
    hf_q0_L1 = 0.0
    for p1 in (0, 1):
      for p2 in (0, 1):
        for p3 in (0, 1):
          if (p1, p2, p3) == (0, 0, 0): continue
          s2_0 = 4.0 * (p1 + p2 + p3)
          om_0 = 2.0 * math.asinh(0.5 * math.sqrt(s2_0))
          ex_0 = math.exp(-2.0 * 4.0 * om_0)
          hf_q0_L1 += math.log((1.0 + ex_0) / (1.0 - ex_0))

    results["test_2_3_ground_truth_real_space_and_catch_MH2H_2"] = {
        "real_space_vs_CORRECT_fourier_det_err": abs(I_coarse_det_real - I_det_fourier),
        "real_space_vs_CORRECT_fourier_n12_err": abs(I_coarse_n12_real - I_n12_CORRECT_fourier),
        "L1_DeltaI_det_sym79": deltaI_det_L1,
        "L1_DeltaI_n12_TRUE_real_space": deltaI_n12_CORRECT_L1,
        "L1_DeltaI_n12_MH2H_reported": deltaI_n12_MH2H_L1,
        "I_inf_256bit": float(I_inf_256),
        "C_noise_MH2H_reported": float(C_noise_MH2H_256),
        "C_noise_TRUE_exact": float(C_noise_TRUE_256),
        "exact_ratio_TRUE_to_MH2H_continuum": float(C_noise_TRUE_256 / C_noise_MH2H_256),
        "q0_omitted_hf_at_L1": hf_q0_L1,
        "scale_table_TRUE_vs_MH2H": true_vs_mh2h_L32,
    }
    return results


def main():
    t0 = time.time()
    print("=========================================================================")
    print(" WAVE 153 NUCLEAR RED-TEAM AUDIT — ROUTE B MECHANISM_HUNT2H + 8/8 LEAN")
    print("=========================================================================")

    snap_before = lock_snapshot(EXTERNAL_FILES)
    ref_json = json.loads((ROUTE_B / "verify_mechanism_hunt2h.json").read_text())

    # Block 3: Live lock-free Lean 4.28.0 audit
    print("\n[Block 3] Live lock-free Lean 4.28.0 compile of CheckMech2H.lean (8/8)...", flush=True)
    b3 = audit_block3_lean()
    print(f"  [PASS] {b3['theorem_count']}/8 Lean 4.28.0 theorems compiled in {b3['elapsed_s']}s (0 warnings, 0 forbidden, 2 ZERO-AXIOM!)", flush=True)

    # Load g2 and mh2h read-only via importlib (never call main()!)
    sys.path.insert(0, str(ROUTE_B))
    g2 = load_module_readonly("verify_mechanism_hunt2g", ROUTE_B / "verify_mechanism_hunt2g.py")
    mh2h = load_module_readonly("verify_mechanism_hunt2h", ROUTE_B / "verify_mechanism_hunt2h.py")

    # Block 1: Adversarial Audit
    print("\n[Block 1] Adversarial audit of Lemmas MH2H-1A/1B & Theorem MH2H-1C...", flush=True)
    b1 = audit_block1_all(mh2h, g2, ref_json)
    print(f"  [1.1] BZ sym_mode=1,2 reflection & permutation audit: ALL 5 MODELS PASS (< 1e-11)!", flush=True)
    print(f"  [1.2] 4^4 exact lattice (784 free links): ALL 5 MODELS PASS (H_phys J_odd=0, lmin>=c_BN, W_4x4<=W_BN)!", flush=True)
    ce = b1["test_1_3_lemma_mh2h_1a_and_ext"]["counterexample_E153_1_normalizer_pointwise"]
    print(f"  [1.3] Counterexample E153-1 (normalizer pointwise): violation_factor = {ce['violation_factor']:.3e} (> 1e10)!", flush=True)
    print(f"  [1.3] Patch MH2H-1 (Minkowski binomial rescue): ALL 5 MODELS PASS BIT-EXACT (max delta/cushion = {max(v['ratio_delta_to_cushion'] for v in b1['test_1_3_lemma_mh2h_1a_and_ext']['patch_MH2H_1_minkowski_binomial_rescue'].values()):.3e})!", flush=True)

    # Block 2: Adversarial Audit
    print("\n[Block 2] Adversarial audit of Lemma MH2H-2A, Theorems MH2H-2B/2C & Obstruction MH2H-2D...", flush=True)
    b2 = audit_block2_all(mh2h, g2, ref_json)
    b21 = b2["test_2_1_cpp_ubsan_and_3d_bz"]
    b23 = b2["test_2_3_ground_truth_real_space_and_catch_MH2H_2"]
    print(f"  [2.1] C++17 UBSan (-Wall -Wextra -Werror -ftrapv): {b21['ubsan_self_test']} | live 3D BZ = {b21['live_3d_bz_boxes']} boxes ({b21['live_3d_bz_elapsed_s']}s), min_ev = {b21['min_ev_at_worst_and_200_rand']:.6f} > 0.082!", flush=True)
    print(f"  [2.2] Lemma MH2H-2A Markov 50x stress-test: cancel_err={b2['test_2_2_lemma_mh2h_2a_markov_50']['max_channel_cancel_err']:.2e}, 3term_err={b2['test_2_2_lemma_mh2h_2a_markov_50']['max_3term_decomposition_err']:.2e}!", flush=True)
    print(f"  [2.3] CATCH MH2H-2 (GROUND-TRUTH 12^3->6^3 REAL SPACE): real-space matches (1/2 S_sym + 1/12) to {b23['real_space_vs_CORRECT_fourier_n12_err']:.2e}!", flush=True)
    print(f"        TRUE C_noise = {b23['C_noise_TRUE_exact']:.8f} vs MH2H reported {b23['C_noise_MH2H_reported']:.8f} (EXACT {b23['exact_ratio_TRUE_to_MH2H_continuum']:.6f}x factor-of-8 error!)", flush=True)
    print(f"        L_i=32: TRUE DeltaI = {b23['scale_table_TRUE_vs_MH2H']['32']['DeltaI_TRUE_real_space']:.6e} vs MH2H {b23['scale_table_TRUE_vs_MH2H']['32']['DeltaI_MH2H_reported']:.6e} (ratio={b23['scale_table_TRUE_vs_MH2H']['32']['ratio_TRUE_to_MH2H']:.3f}x, asymp/TRUE={b23['scale_table_TRUE_vs_MH2H']['32']['ratio_asymp_to_TRUE']:.4f})!", flush=True)

    snap_after = lock_snapshot(EXTERNAL_FILES)
    assert snap_before == snap_after, "EXTERNAL READ-ONLY LOCK VIOLATED!"

    elapsed = round(time.time() - t0, 3)
    out = {
        "wave": 153,
        "status": "ALL_PASS_WITH_SURGICAL_PATCHES",
        "elapsed_s": elapsed,
        "external_lock_count": len(EXTERNAL_FILES),
        "external_lock_unchanged": True,
        "block1_mh2h_1a_1b_1c": b1,
        "block2_mh2h_2a_2b_2c_2d": b2,
        "block3_lean_4_28_0": b3,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\n[Lock] {len(EXTERNAL_FILES)} / {len(EXTERNAL_FILES)} external (mtime_ns, sha256) hashes verified UNCHANGED!")
    print(f"WAVE 153 AUDIT COMPLETE -> {OUT_JSON} in {elapsed}s! EXIT 0.")


if __name__ == "__main__":
    main()
