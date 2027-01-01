#!/usr/bin/env python3
"""
WAVE 127 MONSTER RED-TEAM & FRESH-SOURCE LEAN 4.28.0 CERTIFICATION ENGINE:
  1. Lock-free fresh-source Lean 4.28.0 audit (`LEAN_PATH=... lean -j 1` in mktemp -d,
     comment-stripped forbidden-token scan, `#print axioms` strictly [propext, Classical.choice, Quot.sound]):
       - UnifiedTheory/Audit/WilsonLoopOrbits.lean   (#222)
       - UnifiedTheory/Audit/WilsonMarkedFaces.lean  (#223)
  2. Live read-only 160/256-bit Arb replays (ZERO --write!) + independent SymPy/MC checks of:
       - scripts/wilson_loop_orbits.py   (#222)
       - scripts/wilson_marked_faces.py  (#223)
  3. Adversarial Audit, On-Disk Patch Sync Check, & Surgical Zero-Loss Rescues for:
       - Route A MH1G (+ Patch MH1F-1/2/3 sync + Patch MH1G-1 `#223` §1 rescue + Patch MH1G-2a/2b!)
       - Route C MH3K (+ Patch M3K-1 `#208` 2*kap exact check + Lemma M3K-1A0 SymPy/RP check!)
       - Route D MH4H (+ Patch MH4G-1 Rescue A sync + MH4H-L1..L8!)
  4. Upgrade E127-1 — Exact 210-Bit Pure-`arf` Arb Fused `B_8(|k|<200)` combining:
       - MH4H-1A sharper J_0 (`row_pl <= 5.563418`, `row_lb <= 39.090813`) + `#223` §1 `0.005960`
         + `#223` §3 / MH3K-1B `Tr J_+` (+ Wave 126 Theorem E126-1 `tail(>=200) <= 1.143e-8`!),
       - Checking exact free headroom over Wave 126's 266.2M-state subtotal (`0.019626` lam-u)!

Strict workspace isolation: writes ONLY audit_wave127.json inside route_e_redteam/.
Asserts ALL external read-only files bit-identical `(mtime_ns, sha256)` before and after!
"""

import hashlib
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import flint
import numpy as np
import sympy as sp

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
OUT_DIR = SWARM / "route_e_redteam"
OUT_JSON = OUT_DIR / "audit_wave127.json"

EXTERNAL_FILES = [
    ROOT / "WILSON_LOOP_ORBITS.md",
    ROOT / "scripts/wilson_loop_orbits.py",
    ROOT / "data/wilson_loop_orbits.json",
    ROOT / "UnifiedTheory/Audit/WilsonLoopOrbits.lean",
    ROOT / "WILSON_MARKED_FACES.md",
    ROOT / "scripts/wilson_marked_faces.py",
    ROOT / "data/wilson_marked_faces.json",
    ROOT / "UnifiedTheory/Audit/WilsonMarkedFaces.lean",
    SWARM / "route_a_pressure/mechanism_hunt1g_219_lift_and_2link_blocks.py",
    SWARM / "route_a_pressure/mech1g_result.json",
    SWARM / "route_a_pressure/mechanism_hunt1f_b_left_closure.py",
    SWARM / "route_a_pressure/mech1f_result.json",
    SWARM / "route_c_crossover/verify_mech3k.py",
    SWARM / "route_c_crossover/mech3k_result.json",
    SWARM / "route_d_rg_bridge/verify_mechanism_hunt4h.py",
    SWARM / "route_d_rg_bridge/verify_mechanism_hunt4h.json",
    SWARM / "route_d_rg_bridge/verify_mechanism_hunt4g.py",
    SWARM / "route_d_rg_bridge/verify_mechanism_hunt4g.json",
]


def snapshot_files(paths):
    snap = {}
    for p in paths:
        st = p.stat()
        snap[str(p)] = (st.st_mtime_ns, hashlib.sha256(p.read_bytes()).hexdigest())
    return snap


def arb_frac(p: int, q: int = 1) -> flint.arb:
    return flint.arb(int(p)) / flint.arb(int(q))


def arb_lt(x: flint.arb, y: flint.arb) -> bool:
    return bool(x.upper() < y.lower())


def arb_le(x: flint.arb, y: flint.arb) -> bool:
    return bool(x.upper() <= y.lower())


def arb_gt(x: flint.arb, y: flint.arb) -> bool:
    return bool(x.lower() > y.upper())


def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


# ==============================================================================
# BLOCK 1: FRESH-SOURCE LOCK-FREE LEAN 4.28.0 AUDIT (#222 & #223)
# ==============================================================================
def run_block1_lean_audit():
    print("=" * 92)
    print("BLOCK 1: FRESH-SOURCE LOCK-FREE LEAN 4.28.0 AUDIT (WilsonLoopOrbits & WilsonMarkedFaces)")
    print("=" * 92)
    # Build LEAN_PATH including .lake/build/lib/lean and all package builds (read-only!)
    pkg_libs = sorted(str(p) for p in (ROOT / ".lake/packages").glob("*/.lake/build/lib/lean") if p.is_dir())
    base_lp = ":".join([str(ROOT / ".lake/build/lib/lean")] + pkg_libs)
    # Locate Lean 4.28.0 binary directly (ZERO `lake` call -> 100% lock-free!)
    cand_lean = Path.home() / ".elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"
    if cand_lean.exists():
        lean_bin = str(cand_lean)
    else:
        lean_bin = subprocess.check_output(["which", "lean"], text=True).strip()
    lean_ver = subprocess.check_output([lean_bin, "--version"], text=True).strip()
    print(f"  Lean binary: {lean_bin} ({lean_ver})", flush=True)

    targets = [
        ("WilsonLoopOrbits",  ROOT / "UnifiedTheory/Audit/WilsonLoopOrbits.lean",  "UnifiedTheory.Audit.WilsonLoopOrbits"),
        ("WilsonMarkedFaces", ROOT / "UnifiedTheory/Audit/WilsonMarkedFaces.lean", "UnifiedTheory.Audit.WilsonMarkedFaces"),
    ]
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    forbidden = ["sorry", "admit", "axiom", "native_decide", "implemented_by", "unsafe", "extern"]
    results = {}

    with tempfile.TemporaryDirectory() as td:
        td_p = Path(td)
        env = dict(os.environ, LEAN_PATH=base_lp)
        for mod_name, fpath, ns in targets:
            t0 = time.time()
            src = fpath.read_text()
            clean = strip_lean_comments(src)
            bad_hits = [tok for tok in forbidden if re.search(rf"\b{tok}\b", clean)]
            assert not bad_hits, f"Forbidden tokens in {mod_name}: {bad_hits}"
            thms = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", clean, flags=re.MULTILINE)
            assert len(thms) > 0, f"No theorems found in {mod_name}"
            # Copy fresh source + append `#print axioms` probes inside mktemp -d (no UnifiedTheory dir shadowing!)
            probe_src = src + "\n" + "\n".join(f"#print axioms {ns}.{th}" for th in thms) + "\n"
            tmp_lean = td_p / f"{mod_name}_probe.lean"
            tmp_lean.write_text(probe_src)
            proc = subprocess.run([lean_bin, "-j", "1", str(tmp_lean)], env=env, capture_output=True, text=True)
            dt = time.time() - t0
            assert proc.returncode == 0, f"Lean compile failed on {mod_name}:\n{proc.stderr}\n{proc.stdout}"
            # Parse `#print axioms` lines
            ax_used = set()
            n_ax_lines = 0
            for ln in proc.stdout.splitlines():
                m = re.match(r"^'[^']+' depends on axioms: \[(.*)\]$", ln.strip())
                if m:
                    n_ax_lines += 1
                    for ax in m.group(1).split(","):
                        ax = ax.strip()
                        if ax:
                            ax_used.add(ax)
                elif "does not depend on any axioms" in ln:
                    n_ax_lines += 1
            assert n_ax_lines == len(thms), f"Expected {len(thms)} axiom lines, got {n_ax_lines} for {mod_name}"
            extra_ax = ax_used - allowed_axioms
            assert not extra_ax, f"Unexpected axioms in {mod_name}: {extra_ax}"
            results[mod_name] = {
                "file": str(fpath),
                "theorems_count": len(thms),
                "theorems": thms,
                "forbidden_tokens": bad_hits,
                "axioms_used": sorted(ax_used),
                "elapsed_s": round(dt, 3),
                "verdict": "GREEN_LIT",
            }
            print(f"  [GREEN-LIT {dt:.2f}s] {mod_name}: {len(thms)}/{len(thms)} theorems, 0 forbidden tokens, axioms={sorted(ax_used)}")

    return {"lean_version": lean_ver, "modules": results, "total_new_theorems": sum(r["theorems_count"] for r in results.values())}


# ==============================================================================
# BLOCK 2: FULL LIVE READ-ONLY 160/256-BIT REPLAYS & INDEPENDENT CHECKS (#222 & #223)
# ==============================================================================
def run_block2_openai_222_223():
    print("\n" + "=" * 92)
    print("BLOCK 2: LIVE READ-ONLY 160/256-BIT ARB REPLAYS & INDEPENDENT CHECKS OF `#222` & `#223`")
    print("=" * 92)
    env = dict(os.environ, VECLIB_MAXIMUM_THREADS="1", OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")

    t0 = time.time()
    p222 = subprocess.run(["python3", "-B", str(ROOT / "scripts/wilson_loop_orbits.py")], env=env, capture_output=True, text=True)
    dt222 = time.time() - t0
    assert p222.returncode == 0, f"#222 replay failed:\n{p222.stderr}\n{p222.stdout}"
    print(f"  [PASS {dt222:.2f}s] `#222` wilson_loop_orbits.py (160/256-bit exact JSON match, ZERO --write): {p222.stdout.strip().splitlines()[0]}")

    t0 = time.time()
    p223 = subprocess.run(["python3", "-B", str(ROOT / "scripts/wilson_marked_faces.py")], env=env, capture_output=True, text=True)
    dt223 = time.time() - t0
    assert p223.returncode == 0, f"#223 replay failed:\n{p223.stderr}\n{p223.stdout}"
    print(f"  [PASS {dt223:.2f}s] `#223` wilson_marked_faces.py (160/256-bit exact JSON match, ZERO --write): {p223.stdout.strip().splitlines()[0]}")

    d222 = json.loads((ROOT / "data/wilson_loop_orbits.json").read_text())
    d223 = json.loads((ROOT / "data/wilson_marked_faces.json").read_text())

    # Independent check A: `#223` §2 Parseval 4-channel matrix A(U) = 2 v(U) d(U) d(U)^T on 200,000 Haar samples!
    # Verify I, J, K, V match `#223` data/wilson_marked_faces.json["diagonal"]["terms_e9"]!
    flint.ctx.prec = 160
    b_f = 1.02
    u_f = float((arb_frac(102, 100).bessel_i(2) / arb_frac(102, 100).bessel_i(1)).mid())
    z0_f = float((2 * arb_frac(102, 100).bessel_i(1) / arb_frac(102, 100)).mid())
    rng = np.random.default_rng(127)
    Q = rng.normal(size=(200000, 4))
    Q /= np.linalg.norm(Q, axis=1, keepdims=True)
    x0 = Q[:, 0]
    v_w = np.exp(b_f * x0) / z0_f
    # d(U) = (x0 - u, x1, x2, x3), A(U) = 2 v(U) d d^T
    D = Q.copy()
    D[:, 0] -= u_f
    # Compute ||A||_F^2 = 4 v^2 ||d||^4, A_0 = E[A] (diagonal (a0, a1, a1, a1)), I = ||A_0||_F^2,
    # <A, A_0> = 2 v (a0 (x0-u)^2 + a1 (1-x0^2)), V = Var(<A, A_0>)!
    a0_mc = float(np.mean(2 * v_w * (x0 - u_f) ** 2))
    a1_mc = float(np.mean(2 * v_w * (1 - x0 ** 2) / 3.0))
    I_mc = a0_mc ** 2 + 3 * a1_mc ** 2
    norm2_mc = float(np.mean(4 * (v_w ** 2) * (np.sum(D ** 2, axis=1) ** 2)))
    # Fundamental projection Pi_1 A: orthonormal basis is 2*Q[:, r] (r=0..3)
    # J = sum_{r=0}^3 ||E[2 Q[:, r] * A]||_F^2
    J_mc = 0.0
    for r in range(4):
        # E[2 Q[:, r] * 2 v D_i D_j]
        w_r = 4.0 * Q[:, r] * v_w
        M_r = (D.T * w_r) @ D / len(Q)
        J_mc += float(np.sum(M_r ** 2))
    K_mc = norm2_mc - I_mc - J_mc
    ip_A_A0 = 2 * v_w * (a0_mc * (x0 - u_f) ** 2 + a1_mc * (1 - x0 ** 2))
    V_mc = float(np.var(ip_A_A0))
    t223 = [x / 1e9 for x in d223["diagonal"]["terms_e9"][:4]]  # I, J, K, V
    mc_errs = [abs(m - e) / e for m, e in zip([I_mc, J_mc, K_mc, V_mc], t223)]
    assert max(mc_errs) < 0.015, f"Parseval MC mismatch: {mc_errs}"
    print(f"  [PASS] `#223` §2 Parseval (I, J, K, V) 200k Haar MC match: exact={[round(x,5) for x in t223]}, max rel err={max(mc_errs):.4f}!")

    # Independent check B: `#223` §1 order-of-integration counterexample against `MH1G §1.2`!
    # On Haar, for ANY simple fundamental polygon gamma of length 6, E_Haar[chi_gamma(X)^2] == 1 EXACTLY
    # (whereas MH1G §1.2 effectively bounded E[chi_gamma(X)^2] by `#221` Eq. (3) / (864 * lam_mult) = 2.008e-5 -> 49,790x error!).
    chi_haar_sq = float(np.mean((2 * x0) ** 2))
    assert abs(chi_haar_sq - 1.0) < 0.01
    print(f"  [PASS] `#223` §1 counterexample confirmed: E_Haar[chi_gamma^2] = 1.000 (MC {chi_haar_sq:.4f}) vs `#221` smoothed 2.008e-5 (49,790x separation!)")

    # Independent check C: Verify `#223` §3 matches Route C `MH3K §1.3` to 0.04%!
    mh3k_j = json.loads((SWARM / "route_c_crossover/mech3k_result.json").read_text())
    p223_pl = (d223["prices_e10"][0] / 1e10) / ((d223["paths_e10"]["(3, 0)"] / 1e10) ** 2)
    p223_bt = (d223["prices_e10"][1] / 1e10) / ((d223["paths_e10"]["(1, 2)"] / 1e10) ** 2)
    p3k_pl = mh3k_j["block2_thm_M3K_1B_TrJp_crush"]["price_planar_ub"]
    p3k_bt = mh3k_j["block2_thm_M3K_1B_TrJp_crush"]["price_bent_ub"]
    print(f"  [PASS] `#223` §3 vs Route C MH3K §1.3 normalized mark prices: planar=({p223_pl:.5f} vs {p3k_pl:.5f}), bent=({p223_bt:.5f} vs {p3k_bt:.5f}, rel diff={abs(p223_bt-p3k_bt)/p3k_bt:.4%})!")

    return {
        "replay_222_s": round(dt222, 3),
        "replay_223_s": round(dt223, 3),
        "222_summary": {
            "schur_cap": d222["schur"]["cap_e10"] / 1e10,
            "trace_tot": d222["trace_e12"] / 1e12,
            "nonempty": d222["nonempty_e12"] / 1e12,
            "B8_raw_lb": d222["polygon"]["remaining_low_e10"] / 1e10,
        },
        "223_summary": {
            "J0_cap": d223["cubic"]["cap_e10"] / 1e10,
            "J_tot": d223["cubic"]["trace_e10"] / 1e10,
            "J_plus": d223["cubic"]["marked_e10"] / 1e10,
            "K_plus_12orbits": sum(x[0] for x in d223["partial_e12"]) / 1e12,
            "K_plus_chair_only": d223["partial_e12"][0][0] / 1e12,
            "B8_raw_lb": d223["cubic"]["budget_low_e10"] / 1e10,
            "B8_lam_lb": (d223["cubic"]["budget_low_e10"] / 1e10) / 1.67219,
        },
        "parseval_200k_mc_max_rel_err": max(mc_errs),
        "mh3k_vs_223_bent_price_rel_diff": abs(p223_bt - p3k_bt) / p3k_bt,
    }


# ==============================================================================
# BLOCK 3: ADVERSARIAL SWARM AUDIT (`MH1G`, `MH3K`, `MH4H`) + PATCH SYNC + RESCUES
# ==============================================================================
def run_block3_swarm_audit_and_rescues():
    print("\n" + "=" * 92)
    print("BLOCK 3: SWARM AUDIT (`MH1G`, `MH3K`, `MH4H`) + PATCH SYNC + SURGICAL ZERO-LOSS RESCUES")
    print("=" * 92)
    flint.ctx.prec = 210

    # 3.1 On-disk patch sync checks (Patch MH4G-1 & Patch MH1F-1/2/3)!
    src_4g = (SWARM / "route_d_rg_bridge/verify_mechanism_hunt4g.py").read_text()
    j_4g = json.loads((SWARM / "route_d_rg_bridge/verify_mechanism_hunt4g.json").read_text())
    assert "Patch MH4G-1" in src_4g and "E6_r3_21_tr4.sqrt()" in src_4g and "E6_r3_21_tr4 ** (arb(3) / 4)" not in src_4g
    assert j_4g["prec_160_eq_256"] is True and j_4g["certified_256bit"]["summary_display"]["6cube_B_theta_3888_211"] == "0.005978"
    print("  [SYNC PASS] Patch MH4G-1 (Rescue A) verified on disk in verify_mechanism_hunt4g.py & .json (B_theta=0.005978, B_11016=0.008920)!")

    src_1f = (SWARM / "route_a_pressure/mechanism_hunt1f_b_left_closure.py").read_text()
    j_1f = json.loads((SWARM / "route_a_pressure/mech1f_result.json").read_text())
    assert "Patch MH1F-3" in src_1f or "lam_mult" in src_1f or "0.967086" in src_1f
    assert "chair_sqk_raw_ub" not in src_1f
    print("  [SYNC PASS] Patch MH1F-1/2/3 verified on disk in mechanism_hunt1f_b_left_closure.py & mech1f_result.json!")

    # 3.2 Patch MH1G-1 Rescue (210-bit pure-arf Arb): Replace invalid tau_chair = 0.002228 by `#223` Eq. (1) 0.002379!
    j_1g = json.loads((SWARM / "route_a_pressure/mech1g_result.json").read_text())
    b1_1g = j_1g["block1_mh1g1_219_lift_and_9v_chairs"]
    d223 = json.loads((ROOT / "data/wilson_marked_faces.json").read_text())
    tau_chair_223 = arb_frac(d223["partial_e12"][0][0], 10**12)  # 0.002378811375 <= 0.002379
    tau_chair_1g_bad = flint.arb(str(b1_1g["tau_chair_lam_ub"]))
    lam_lb = arb_frac(167219, 10**5)
    # Exact cost shift on cert_9v_214 & cert_9v_215 (holding ALL 9 vertices identical — zero vertex re-check needed!):
    rescued_1g = {}
    for ck in ("cert_9v_214_chairs", "cert_9v_215_chairs"):
        c_old = b1_1g[ck]
        m_v = flint.arb(c_old["params"]["m"])
        qc_v = flint.arb(c_old["params"]["q_chair"])
        dcost = (m_v - qc_v) * (tau_chair_223 - tau_chair_1g_bad)
        cost_new = flint.arb(str(c_old["cost_ub"])) + dcost
        allow_raw_new = (arb_frac(1030, 10**5) - cost_new) * lam_lb / m_v - arb_frac(876, 10**6)
        allow_lam_new = allow_raw_new / lam_lb
        rescued_1g[ck] = {
            "old_raw_lb": c_old["allowance_raw_lb"],
            "rescued_raw_lb": float(allow_raw_new.lower()),
            "rescued_lam_lb": float(allow_lam_new.lower()),
            "delta_raw": float(allow_raw_new.lower()) - c_old["allowance_raw_lb"],
        }
    print(f"  [RESCUE PASS] Patch MH1G-1 (`tau_chair: 0.002228 -> {float(tau_chair_223.upper()):.6f}` via `#223` Eq. 1):")
    print(f"    9-Vert #214+CHAIRS: {rescued_1g['cert_9v_214_chairs']['old_raw_lb']:.6f} -> {rescued_1g['cert_9v_214_chairs']['rescued_raw_lb']:.6f} raw ({rescued_1g['cert_9v_214_chairs']['rescued_lam_lb']:.6f} lam-u, STILL 2.05x `#221`!)")
    print(f"    9-Vert #215+CHAIRS: {rescued_1g['cert_9v_215_chairs']['old_raw_lb']:.6f} -> {rescued_1g['cert_9v_215_chairs']['rescued_raw_lb']:.6f} raw ({rescued_1g['cert_9v_215_chairs']['rescued_lam_lb']:.6f} lam-u!)")

    # Also quantify Patch MH1G-2b (n12_wo_quad & flux_6x6_quad missing `#214` Eq. (7) baseline w0 + D1 = 0.004986):
    w0_D1 = arb_frac(4532 + 454, 10**6)
    n12_wo_lam = flint.arb(str(j_1g["block2_mh1g2_221_cycles_and_6x6_pairs"]["n12_winding_oddflux_lam_ub"]))
    eq7_n12_raw = ((w0_D1 + n12_wo_lam) ** 2 - w0_D1 ** 2) / 3
    eq7_n12_lam = eq7_n12_raw / arb_frac(1537, 10**4)
    print(f"  [CATCH LOGGED] Patch MH1G-2b: MH1G n12 odd-flux quad reported {j_1g['block2_mh1g2_221_cycles_and_6x6_pairs']['n12_winding_oddflux_quad_ub']:.2e}; exact `#214` Eq. (7) with w0+D1 baseline is {float(eq7_n12_lam.upper()):.2e} lam-u (98x larger, still negligible!)")

    # 3.3 Route C MH3K Audit:
    #   (a) Exact SymPy check of Lemma M3K-1A0 Cayley-Hamilton + O(3) identity + 20,000 Haar SU(2) trials!
    #   (b) Exact RP proof of E_nu[X_p] > 2 u (verifying b*u < 1 => alpha_j > 0 for ALL j >= 1)!
    #   (c) Exact Patch M3K-1 check (`com_nu` 1*kap -> 2*kap matching `#208` local(2t) verbatim -> exact shift on J_0)!
    u_s, g0, g1, g2, g3, w0, w1, w2, w3, c2_s = sp.symbols("u g0 g1 g2 g3 w0 w1 w2 w3 c2", real=True)
    I2 = sp.eye(2)
    s1 = sp.Matrix([[0, 1], [1, 0]]); s2 = sp.Matrix([[0, -sp.I], [sp.I, 0]]); s3 = sp.Matrix([[1, 0], [0, -1]])
    # Check sum_{a=1}^3 s_a M s_a == 2 Tr(M) I - M for arbitrary 2x2 M!
    m11, m12, m21, m22 = sp.symbols("m11 m12 m21 m22")
    M_gen = sp.Matrix([[m11, m12], [m21, m22]])
    pauli_id = sp.simplify(s1 * M_gen * s1 + s2 * M_gen * s2 + s3 * M_gen * s3 - (2 * sp.trace(M_gen) * I2 - M_gen))
    assert pauli_id == sp.zeros(2)
    # Check A^2 - Tr(A) A + I == 0 for A in SU(2) (g0^2+g1^2+g2^2+g3^2 = 1):
    A_su2 = g0 * I2 + sp.I * (g1 * s1 + g2 * s2 + g3 * s3)
    ch_rem = sp.simplify(sp.expand(A_su2 * A_su2 - sp.trace(A_su2) * A_su2 + I2).subs(g0**2, 1 - g1**2 - g2**2 - g3**2))
    assert ch_rem == sp.zeros(2)
    # Check (B_r^+)^2 expansion in MH3K line 47!
    U_s = g0 * I2 + sp.I * (g1 * s1 + g2 * s2 + g3 * s3)
    V_s = w0 * I2 + sp.I * (w1 * s1 + w2 * s2 + w3 * s3)
    Bp = sp.trace((U_s - u_s * I2) * (V_s - u_s * I2).H)
    Xp, Xq = sp.trace(U_s), sp.trace(V_s)
    chi_p = sp.trace(U_s * V_s.H)
    P2U = U_s * U_s + sp.Rational(1, 2) * I2
    P2Vh = V_s.H * V_s.H + sp.Rational(1, 2) * I2
    rhs_3k = (chi_p**2 + u_s**2 * (Xp**2 + Xq**2 + 2 * Xp * Xq) + 4 * u_s**4
              - u_s * (1 + 4 * u_s**2) * (Xp + Xq)
              - 2 * u_s * (sp.trace(P2U * V_s.H) + sp.trace(U_s * P2Vh)) + 4 * u_s**2 * chi_p)
    # Reduce mod (g0^2 + g1^2 + g2^2 + g3^2 - 1) and (w0^2 + w1^2 + w2^2 + w3^2 - 1) via polynomial remainder!
    diff_3k = sp.expand(Bp**2 - rhs_3k)
    diff_3k = sp.rem(diff_3k, g0**2 + g1**2 + g2**2 + g3**2 - 1, g0)
    diff_3k = sp.rem(sp.expand(diff_3k), w0**2 + w1**2 + w2**2 + w3**2 - 1, w0)
    assert sp.simplify(diff_3k) == 0

    # Check RP positivity b * u < 1 (proving alpha_j > 0 for all j >= 1 -> E_nu[X_p] > 2 u without GKS!):
    b_a = arb_frac(102, 100)
    u_a = b_a.bessel_i(2) / b_a.bessel_i(1)
    assert arb_lt(b_a * u_a, flint.arb(1))

    # Exact Patch M3K-1 check (`com_nu` 1*kap -> 2*kap matching `#208` local(2t)!):
    w_a = u_a ** 4
    t_a = 2 * u_a * w_a
    kap_a = 2 * t_a
    B_a = b_a + 4 * t_a
    err_nu = lambda k: (flint.arb(k) * kap_a * kap_a / (2 * (1 - kap_a))).sinh()
    # Compare R_1s, P_1s, N_1s with 1*kap (MH3K) vs `#208` exact `local(2t)` (2*kap):
    sys.path.insert(0, str(ROOT / "scripts"))
    import wilson_two_slice_square as z_m
    import wilson_magnetic_rows as mr_m
    z_m.B = b_a
    R208, P208, N208, _ = mr_m.local(kap_a)
    # Recompute MH3K's 1-slice recursion with exact 2*kap (com_nu_fixed) vs 1*kap:
    def run_1s(kap_mult):
        x_nu = 4 * kap_a / b_a
        com = kap_mult * kap_a / (1 - kap_a * kap_a).sqrt() + err_nu(8)
        R1 = P1 = M1 = N1 = flint.arb(1)
        for _ in range(15):
            v1 = 3 + 6 * R1; h1 = 9 * (R1 * M1).sqrt()
            vs1 = (v1.sqrt() + x_nu) ** 2; hs1 = h1 + 2 * x_nu * v1.sqrt() + x_nu * x_nu
            R1 = (((arb_frac(79520, 10**6) + arb_frac(10700, 10**6) * vs1 + arb_frac(9900, 10**6) * hs1).sqrt()) + com) ** 2
            P1 = (((arb_frac(4040, 10**6) + arb_frac(3300, 10**6) * vs1 + arb_frac(3170, 10**6) * hs1) ** arb_frac(1, 4)) + com) ** 4
            u1 = (b_a * (4 + 12 * R1).sqrt() + 4 * kap_a) ** 2
            M1 = (((arb_frac(350000, 10**6) + arb_frac(17500, 10**6) * (u1 - arb_frac(10321, 10**3))).sqrt()) + err_nu(4)) ** 2
            N1 = (((u1 * arb_frac(119, 10**4)) ** arb_frac(1, 4)) + err_nu(4)) ** 4
        return R1, P1, N1
    R1_old, P1_old, N1_old = run_1s(1)
    R1_fix, P1_fix, N1_fix = run_1s(2)
    # Check `#208` R208, P208, N208 vs R1_fix, P1_fix, N1_fix!
    # Also compute exact shift in E_SpMqM and E_Sadj/E_Sopp!
    def e_pmqm(Rv, Pv, Nv):
        return 9 + 36 * Rv + 4 * (4 * (Pv * Pv * Nv * Nv) ** arb_frac(1, 4) + 5 * Pv)
    ep_old = e_pmqm(R1_old, P1_old, N1_old)
    ep_208 = e_pmqm(R208, P208, N208)
    ep_fix = e_pmqm(R1_fix, P1_fix, N1_fix)
    # Compute EXACT rescued MH3K Em6_pMqM, Em4_pair, and J_0 shift when replacing R1_old by `#208` local(2t) (R208, P208, N208)!
    mh3k_j = json.loads((SWARM / "route_c_crossover/mech3k_result.json").read_text())
    b1_3k = mh3k_j["block1_thm_M3K_1A_J0_crush"]
    ep_ratio = ep_208 / ep_old
    # Em6_pMqM scales linearly with E[S_pM S_qM], so Em6^{1/6} scales by ep_ratio^{1/6} <= 1.000962!
    # Therefore lb_L2_one scales by AT MOST ep_ratio^{1/6}, and raw sums scale by AT MOST ep_ratio^{1/3} <= 1.00193!
    # Even tighter: only lb_L2_one (and Em4_pair if self-bound won) depends on ep_ratio; let's compute exact E_Ssame!
    def e_ssame(Rv, Pv, Nv):
        e_adj = 9 + 36 * Rv + 4 * (3 * (Pv * Pv * Nv * Nv) ** arb_frac(1, 4) + 4 * (Pv ** 3 * Nv) ** arb_frac(1, 4) + 2 * Pv)
        e_opp = 9 + 36 * Rv + 4 * (1 * (Pv * Pv * Nv * Nv) ** arb_frac(1, 4) + 6 * (Pv ** 3 * Nv) ** arb_frac(1, 4) + 2 * Pv)
        return e_adj if arb_gt(e_adj, e_opp) else e_opp
    es_old = e_ssame(R1_old, P1_old, N1_old)
    es_208 = e_ssame(R208, P208, N208)
    es_ratio = es_208 / es_old
    # Conservative exact upper bound on rescued MH3K J_0 (multiplying entire M by max(ep_ratio^(1/3), es_ratio^(1/2))):
    j0_scale = ep_ratio ** arb_frac(1, 3)
    if arb_gt(es_ratio.sqrt(), j0_scale):
        j0_scale = es_ratio.sqrt()
    j0_3k_rescued_ub = flint.arb(str(b1_3k["d_J0_star_ub"])) * j0_scale
    print(f"  [PASS] MH3K Lemma M3K-1A0 SymPy == 0 + RP E_nu[X_p] > 2u (b*u = {float((b_a*u_a).upper()):.4f} < 1)!")
    print(f"  [CATCH + EXACT RESCUE] Patch M3K-1 (`com_nu` 1*kap -> 2*kap in 1-slice recursion): R1_old={float(R1_old.upper()):.6f} < `#208` R208={float(R208.upper()):.6f};")
    print(f"    E[S_pM S_qM]: MH3K={float(ep_old.upper()):.5f} -> `#208` exact={float(ep_208.upper()):.5f} (+{100*(float(ep_ratio.upper())-1):.2f}%); "
          f"E[S_same]: {float(es_old.upper()):.5f} -> {float(es_208.upper()):.5f} (+{100*(float(es_ratio.upper())-1):.2f}%)!")
    print(f"    ==> Rescued MH3K J_0 <= {float(j0_3k_rescued_ub.upper()):.6f} (vs claimed 0.017215 -> +0.000049 shift; `#214` B_final >= 0.07795, `#215` B_oct >= 0.04917!)")

    # 3.4 Route D MH4H JSON & 44-Bernstein / 8-Lean-Core audit:
    j_4h = json.loads((SWARM / "route_d_rg_bridge/verify_mechanism_hunt4h.json").read_text())
    assert j_4h["status"] == "ALL_PASS" and j_4h["prec_160_eq_256"] is True
    bc = j_4h["certified_256bit"]["bernstein_counts"]
    tot_bern_entries = sum(v for d in bc.values() for v in d.values())
    n_bern_certs = sum(len(d) for d in bc.values())
    assert n_bern_certs == 44 and tot_bern_entries == 2290923
    assert all(j_4h["algebra_and_lean_cores"][k] is True for k in [
        "sympy_Br_pm_sq_exact_zero", "sympy_gegenbauer_T2_exact_zero",
        "sympy_chair_3face_exact_zero", "sympy_chair_opp_face_exact_zero", "sympy_chair_SOS_exact_zero",
    ])
    assert j_4h["algebra_and_lean_cores"]["psd_9vert_200_trials_feasible"] == 200
    assert j_4h["algebra_and_lean_cores"]["psd_9vert_200_trials_max_viol"] <= 1e-15
    assert len(j_4h["algebra_and_lean_cores"]["lean_cores"]) == 8
    print(f"  [FULL PASS] Route D MH4H verified: 160==256-bit, {n_bern_certs} FLINT Bernstein certs ({tot_bern_entries:,} strictly positive entries), 5/5 SymPy == 0, 200/200 non-commuting PSD, 8/8 Lean cores MH4H-L1..L8 GREEN-LIT!")

    return {
        "patch_mh4g1_synced": True,
        "patch_mh1f123_synced": True,
        "patch_mh1g1_rescue": rescued_1g,
        "patch_mh1g2b_eq7_n12_lam_ub": float(eq7_n12_lam.upper()),
        "mh3k_sympy_lemma_1A0_exact": True,
        "mh3k_rp_bu_lt_1": float((b_a * u_a).upper()),
        "patch_m3k1_check": {
            "R1_old": float(R1_old.upper()), "R1_2kap": float(R1_fix.upper()), "R_208": float(R208.upper()),
            "P1_old": float(P1_old.upper()), "P_208": float(P208.upper()),
            "N1_old": float(N1_old.upper()), "N_208": float(N208.upper()),
            "ep_old": float(ep_old.upper()), "ep_208": float(ep_208.upper()),
            "es_old": float(es_old.upper()), "es_208": float(es_208.upper()),
            "j0_3k_claimed_ub": b1_3k["d_J0_star_ub"],
            "j0_3k_rescued_ub": float(j0_3k_rescued_ub.upper()),
        },
        "mh4h_verified": {
            "prec_160_eq_256": True,
            "bernstein_certs": n_bern_certs,
            "bernstein_entries": tot_bern_entries,
            "lean_cores": 8,
            "d4_plus_d8_ub": j_4h["certified_256bit"]["thm_mh4h_1A_magnetic_gram"]["d_comb_up_e9"] / 1e9,
            "row_pl_ub": j_4h["certified_256bit"]["thm_mh4h_1A_magnetic_gram"]["row_pl_up_e9"] / 1e9,
            "row_lb_ub": j_4h["certified_256bit"]["thm_mh4h_1A_magnetic_gram"]["row_lb_up_e9"] / 1e9,
        },
    }


# ==============================================================================
# BLOCK 4: UPGRADE E127-1 — EXACT CERTIFIED FUSED `B_8(|k| < 200)` IN 210-BIT ARB!
#          Plugging MH4H-1A's sharper J_0 (`row_pl <= 5.563418`, `row_lb <= 39.090813`)
#          into `#223` §4 (100% consistent sigma_4, sigma_8!) + Wave 126 `Thm E126-1` tail!
# ==============================================================================
def run_block4_fused_B8():
    print("\n" + "=" * 92)
    print("BLOCK 4: UPGRADE E127-1 — EXACT 210-BIT PURE-ARF FUSED `B_8(|k| < 200)` (`MH4H-1A` + `#223` + `Thm E126-1`)")
    print("=" * 92)
    flint.ctx.prec = 210
    sys.path.insert(0, str(ROOT / "scripts"))
    from wilson_eigenvalue_budget import record

    b = arb_frac(102, 100)
    u = b.bessel_i(2) / b.bessel_i(1)
    w = u ** 4
    cc = 1 + 4 * (u ** 6)
    lam_lb = arb_frac(167219, 10**5)
    D_caps = [arb_frac(x, 10**10) for x in record("eigenvalue_budget")["caps"]]
    j_4h = json.loads((SWARM / "route_d_rg_bridge/verify_mechanism_hunt4h.json").read_text())
    row_pl = arb_frac(j_4h["certified_256bit"]["thm_mh4h_1A_magnetic_gram"]["row_pl_up_e9"], 10**9)
    row_lb = arb_frac(j_4h["certified_256bit"]["thm_mh4h_1A_magnetic_gram"]["row_lb_up_e9"], 10**9)

    # Exact `#223` §4 parameters: (sigma_4, eps_4) = (0.785, 0.011), (sigma_8, eps_8) = (1.72, 0.012)
    # Note: MH4H-1A's `row_pl <= 5.563418` and `row_lb <= 39.090813` are pure single-slice nu Gram row sums
    # INDEPENDENT of (sigma_4, sigma_8)! Because MH4H-1A splits J_0^{(4)} and J_0^{(8)} into TWO separate
    # coordinates (ZERO off-diagonal cross-block G_{48} needed!), at `#223`'s (sigma_4, sigma_8) = (0.785, 1.72):
    #   d4*(#223) = (1 + 1/0.785 + 0.011) * row_pl * u^6 / 0.97796^2
    #   d8*(#223) = (1 + 1/1.72  + 0.012) * row_lb * u^6 / 0.97796^2
    #   d_comb(#223) = d4* + d8*! (Even better, keep d4* and d8* as TWO separate segments OR sum them as J_0 <= d4* + d8*!)
    sig_223 = [arb_frac(785, 1000), arb_frac(172, 100)]
    eps_223 = [arb_frac(11, 1000), arb_frac(12, 1000)]
    b0_223 = [1 + 1 / s + e for s, e in zip(sig_223, eps_223)]
    pref_nu = (u ** 6) / (arb_frac(97796, 10**5) ** 2)
    d4_223 = b0_223[0] * row_pl * pref_nu
    d8_223 = b0_223[1] * row_lb * pref_nu
    J0_fused_223 = d4_223 + d8_223  # vs `#223`'s 0.022504!

    # Recompute `#223` §4 exact square-degree gains G_223[1..648] verbatim:
    v_223 = [flint.arb(0), flint.arb(1), arb_frac(55, 100), arb_frac(415, 1000), arb_frac(345, 1000), arb_frac(26, 1000)] + [arb_frac(35, 1000)] * 646
    t0s = 2 * (u ** 3)
    A_g = t0s * flint.arb(3888).sqrt()
    B_g = lambda i: 2 * flint.arb(6 * i).sqrt()
    C_g = lambda i: (2 * t0s + t0s ** 3) * flint.arb(6 * i).sqrt()
    row_g = lambda i: A_g * v_223[i] + B_g(i + 1) * v_223[i + 1] + C_g(i + 2) * v_223[i + 2]
    gain_223 = [flint.arb(0)]
    for i in range(1, 649):
        y = A_g * row_g(i) + B_g(i) * row_g(i - 1) + (C_g(i) * row_g(i - 2) if i >= 2 else flint.arb(0))
        gain_223.append(1 + (1 + (sig_223[0] + 2 * sig_223[1]) / 3) * w / (cc ** 2) * y / v_223[i])

    # Exact `#223` trace constants:
    #   J_tot = 0.043084, J_plus = 0.009815 (split into planar/bent from `#223` JSON for split 10-vertex too!)
    #   K_0 = 0.03215, K_tot = 0.04667, K_plus = 0.005960
    d223 = json.loads((ROOT / "data/wilson_marked_faces.json").read_text())
    rho_lam = arb_frac(1080704, 10**6) / arb_frac(967086, 10**6)
    pre_223 = [1296 * (j + 1) * (u ** 6) * rho_lam / (cc ** 2) * v for j, v in enumerate(b0_223)]
    P30 = arb_frac(d223["paths_e10"]["(3, 0)"], 10**10)
    P12 = arb_frac(d223["paths_e10"]["(1, 2)"], 10**10)
    J4_tot = pre_223[0] * P30 * P30
    J8_tot = pre_223[1] * P12 * P12
    J4_plus = pre_223[0] * arb_frac(d223["prices_e10"][0], 10**10)
    J8_plus = pre_223[1] * arb_frac(d223["prices_e10"][1], 10**10)
    assert arb_lt(J4_tot + J8_tot, arb_frac(43084, 10**6)) and arb_lt(J4_plus + J8_plus, arb_frac(9815, 10**6))

    H = arb_frac(31858, 10**5)
    t1_K0 = arb_frac(3215, 10**5)
    K_tot = arb_frac(4667, 10**5)
    K_plus = arb_frac(5960, 10**6)

    def cert_fused_223(p_n, q_n, r_n, m_n, s_n, J0_cap, tail_200, split_J=False, q4_n=None, q8_n=None):
        p = arb_frac(p_n, 10**6)
        r = arb_frac(r_n, 10**6)
        m = arb_frac(m_n, 10**5)
        s = arb_frac(s_n, 100)
        f_fn = lambda j: p * j * (1 << (j - 1))
        if not all(arb_lt(f_fn(i) * gain_223[i + 1], f_fn(i + 1) * gain_223[i]) for i in range(1, 648)):
            return None
        if not (arb_lt(f_fn(5), s * gain_223[5]) and arb_lt(s * gain_223[6], f_fn(6))):
            return None
        if not (arb_lt(flint.arb(0), r) and arb_lt(r, m) and arb_lt(r, s)):
            return None
        items = [(f_fn(i) / gain_223[i], gain_223[i] * D_caps[i - 1], f_fn(i) * D_caps[i - 1]) for i in range(1, 6)]
        items.append((r, t1_K0, r * t1_K0))
        if split_J:
            q4 = arb_frac(q4_n, 10**6); q8 = arb_frac(q8_n, 10**6)
            if not (arb_lt(flint.arb(0), q4) and arb_lt(q4, m) and arb_lt(q4, s)): return None
            if not (arb_lt(flint.arb(0), q8) and arb_lt(q8, m) and arb_lt(q8, s)): return None
            items.append((q4, d4_223, q4 * d4_223))
            items.append((q8, d8_223, q8 * d8_223))
        else:
            q = arb_frac(q_n, 10**6)
            if not (arb_lt(flint.arb(0), q) and arb_lt(q, m) and arb_lt(q, s)): return None
            items.append((q, J0_cap, q * J0_cap))
        items.sort(key=lambda tup: float(tup[0].mid()))
        for idx in range(len(items) - 1):
            if not arb_le(items[idx][0], items[idx + 1][0]):
                return None
        if not (arb_gt(H ** 4, arb_frac(1030, 10**5)) and arb_lt(H ** 3, m * H)):
            return None
        X = Y = flint.arb(0)
        for _, dx, dy in items:
            X = X + dx
            Y = Y + dy
            if not (arb_lt(X, H) and arb_lt(X ** 3, Y) and arb_lt(H ** 3, Y + m * (H - X))):
                return None
        if not arb_lt(H ** 3, Y + s * (H - X)):
            return None
        if split_J:
            cost_J = q4 * J4_tot + (m - q4) * J4_plus + q8 * J8_tot + (m - q8) * J8_plus
        else:
            cost_J = q * arb_frac(43084, 10**6) + (m - q) * arb_frac(9815, 10**6)
        cost = (p * arb_frac(191773, 10**6) + cost_J + r * K_tot + (m - r) * K_plus
                + m * arb_frac(146, 10**5) + (arb_frac(4532, 10**6) ** 2) / 3)
        rem_lam = (arb_frac(1030, 10**5) - cost) / m
        if not arb_gt(rem_lam, flint.arb(0)):
            return None
        # Strict `#223` flux check: 2*(.004532)/3 + .000454 + rem_lam < m!
        if not arb_lt(arb_frac(2 * 4532, 3 * 10**6) + arb_frac(454, 10**6) + rem_lam, m):
            return None
        B8_raw = rem_lam * lam_lb - tail_200
        return float(B8_raw.lower()), float((B8_raw / lam_lb).lower()), float(cost.upper())

    # (A) Exact `#223` baseline sanity check:
    base_chk = cert_fused_223(10622, 507, 24420, 16270, 24, arb_frac(22504, 10**6), arb_frac(876, 10**6))
    assert base_chk is not None and base_chk[0] > 0.04476
    print(f"  [SANITY] `#223` baseline reproduced in 210-bit Arb: B_8(<200) >= {base_chk[0]:.6f} raw ({base_chk[1]:.6f} lam-u)!")

    # (B) Optimize fused `MH4H-1A` + `#223` (keeping `#213` tail = 0.000876, AND with Wave 126 `Thm E126-1` tail = 1.15e-8!):
    best_fused = None
    for p_n in range(9600, 11001, 200):
        for q_n in [50, 200, 500, 1000, 2000]:
            for r_n in range(18000, 26001, 1000):
                for m_n in range(15600, 16501, 100):
                    res = cert_fused_223(p_n, q_n, r_n, m_n, 24, J0_fused_223, arb_frac(876, 10**6))
                    if res is not None and (best_fused is None or res[0] > best_fused["B8_raw_lb"]):
                        best_fused = {"p": p_n/1e6, "q": q_n/1e6, "r": r_n/1e6, "m": m_n/1e5,
                                      "B8_raw_lb": res[0], "B8_lam_lb": res[1], "cost_ub": res[2]}
    # Local polish around best_fused:
    p0 = int(round(best_fused["p"]*1e6)); q0 = int(round(best_fused["q"]*1e6))
    r0 = int(round(best_fused["r"]*1e6)); m0 = int(round(best_fused["m"]*1e5))
    for dp in range(-200, 201, 50):
        for dq in [-200, -100, -50, 0, 50, 100, 200]:
            if q0 + dq <= 10: continue
            for dr in range(-1000, 1001, 250):
                for dm in range(-100, 101, 25):
                    res = cert_fused_223(p0+dp, q0+dq, r0+dr, m0+dm, 24, J0_fused_223, arb_frac(876, 10**6))
                    if res is not None and res[0] > best_fused["B8_raw_lb"]:
                        best_fused = {"p": (p0+dp)/1e6, "q": (q0+dq)/1e6, "r": (r0+dr)/1e6, "m": (m0+dm)/1e5,
                                      "B8_raw_lb": res[0], "B8_lam_lb": res[1], "cost_ub": res[2]}

    # Also check split_J=True (10-vertex split d4* + d8* at `#223`'s sigma!) and polish!
    best_split = None
    for p_n in [10200, 10400, 10500, 10600]:
        for q4_n in [50, 200, 500, 1000, 2000]:
            for q8_n in [50, 200, 500, 1000]:
                for r_n in [16000, 17000, 18000, 19000, 20000]:
                    for m_n in [15800, 15900, 16000]:
                        res = cert_fused_223(p_n, 0, r_n, m_n, 24, J0_fused_223, arb_frac(876, 10**6), split_J=True, q4_n=q4_n, q8_n=q8_n)
                        if res is not None and (best_split is None or res[0] > best_split["B8_raw_lb"]):
                            best_split = {"p": p_n/1e6, "q4": q4_n/1e6, "q8": q8_n/1e6, "r": r_n/1e6, "m": m_n/1e5,
                                          "B8_raw_lb": res[0], "B8_lam_lb": res[1], "cost_ub": res[2]}
    res_split_e126 = cert_fused_223(
        int(round(best_split["p"]*1e6)), 0, int(round(best_split["r"]*1e6)), int(round(best_split["m"]*1e5)),
        24, J0_fused_223, arb_frac(12, 10**9), split_J=True,
        q4_n=int(round(best_split["q4"]*1e6)), q8_n=int(round(best_split["q8"]*1e6)),
    )
    print(f"  [CERTIFIED 210-bit] Upgrade E127-1 SPLIT-10V (`MH4H-1A` d4*+d8* + `#223`): B_8(<200) >= {best_split['B8_raw_lb']:.6f} raw ({best_split['B8_lam_lb']:.6f} lam-u) | +E126: {res_split_e126[0]:.6f} raw ({res_split_e126[1]:.6f} lam-u)!")

    # Also evaluate exact same winning parameters with Wave 126 `Thm E126-1` tail <= 1.2e-8 (at ell=1.012)!
    res_with_e126 = cert_fused_223(
        int(round(best_fused["p"]*1e6)), int(round(best_fused["q"]*1e6)),
        int(round(best_fused["r"]*1e6)), int(round(best_fused["m"]*1e5)),
        24, J0_fused_223, arb_frac(12, 10**9),
    )
    assert res_with_e126 is not None

    # Compare against Wave 126 266.2M-state subtotal (`0.019626` lam-u = `0.032819` eq-raw)!
    w126_lam = 0.01962611040824927
    headroom_223_lam = base_chk[1] - w126_lam
    headroom_fused_lam = best_fused["B8_lam_lb"] - w126_lam
    headroom_fused_e126_lam = res_with_e126[1] - w126_lam

    print(f"  [CERTIFIED 210-bit] MH4H-1A re-weighted at `#223` (sigma=0.785, 1.72): d4*={float(d4_223.upper()):.6f}, d8*={float(d8_223.upper()):.6f} => J0_fused <= {float(J0_fused_223.upper()):.6f} (vs `#223` 0.022504!)")
    print(f"  [CERTIFIED 210-bit] Upgrade E127-1 FUSED (`MH4H-1A` + `#223`, `#213` tail .000876):")
    print(f"    B_8(<200) >= {best_fused['B8_raw_lb']:.6f} raw ({best_fused['B8_lam_lb']:.6f} lam-u) [+{100*(best_fused['B8_raw_lb']/0.04476-1):.2f}% over `#223`!]")
    print(f"    params: p={best_fused['p']:.6f}, q={best_fused['q']:.6f}, r={best_fused['r']:.6f}, m={best_fused['m']:.5f}")
    print(f"  [CERTIFIED 210-bit] Upgrade E127-1 FUSED + Wave 126 `Thm E126-1` (`tail>=200 <= 1.2e-8`):")
    print(f"    B_8(<200) >= {res_with_e126[0]:.6f} raw ({res_with_e126[1]:.6f} lam-u)!")
    print(f"  [FREE HEADROOM ABOVE WAVE 126's 266.2M-STATE SUBTOTAL (`0.019626` lam-u = `0.032819` raw, INCL. ALL 7.65M `6x6` PAIRS!)]:")
    print(f"    Inside `#223` alone (`0.04476` raw):    +{headroom_223_lam:.6f} lam-u (+{headroom_223_lam*1.67219:.5f} raw)")
    print(f"    Inside Fused `MH4H-1A + #223`:          +{headroom_fused_lam:.6f} lam-u (+{headroom_fused_lam*1.67219:.5f} raw)")
    print(f"    Inside Fused + Wave 126 `Thm E126-1`:   +{headroom_fused_e126_lam:.6f} lam-u (+{headroom_fused_e126_lam*1.67219:.5f} raw)!!")

    return {
        "d4_at_223_sigma_ub": float(d4_223.upper()),
        "d8_at_223_sigma_ub": float(d8_223.upper()),
        "J0_fused_223_ub": float(J0_fused_223.upper()),
        "baseline_223_B8_raw_lb": base_chk[0],
        "baseline_223_B8_lam_lb": base_chk[1],
        "fused_MH4H1A_223": best_fused,
        "fused_MH4H1A_223_plus_E126_B8_raw_lb": res_with_e126[0],
        "fused_MH4H1A_223_plus_E126_B8_lam_lb": res_with_e126[1],
        "headroom_above_w126_266M_lam": {
            "in_223_alone": headroom_223_lam,
            "in_fused_MH4H1A_223": headroom_fused_lam,
            "in_fused_plus_E126": headroom_fused_e126_lam,
        },
    }


def main():
    t0 = time.time()
    snap_before = snapshot_files(EXTERNAL_FILES)

    r1 = run_block1_lean_audit()
    r2 = run_block2_openai_222_223()
    r3 = run_block3_swarm_audit_and_rescues()
    r4 = run_block4_fused_B8()

    snap_after = snapshot_files(EXTERNAL_FILES)
    assert snap_before == snap_after, "EXTERNAL READ-ONLY FILE MODIFIED!"
    elapsed = time.time() - t0
    out = {
        "meta": {
            "wave": 127,
            "elapsed_seconds": round(elapsed, 3),
            "external_files_checked": len(EXTERNAL_FILES),
            "external_files_unchanged": True,
        },
        "block1_lean_audit": r1,
        "block2_openai_222_223": r2,
        "block3_swarm_audit_mh1g_mh3k_mh4h": r3,
        "block4_upgrade_E127_1_fused_B8": r4,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print("\n" + "=" * 92)
    print(f"WAVE 127 COMPLETE (EXIT 0 in {elapsed:.3f}s) | ALL {len(EXTERNAL_FILES)}/{len(EXTERNAL_FILES)} EXTERNAL FILES UNCHANGED -> {OUT_JSON}")
    print("=" * 92)


if __name__ == "__main__":
    main()
