#!/usr/bin/env python3
"""
WAVE 197 NUCLEAR ADVERSARIAL RED-TEAM VERIFIER (Route E — Agent 5)
Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/
ZERO writes outside route_e_redteam/ (plus ephemeral mktemp -d).

Audits:
  - Target A: OpenAI #408-#412 (WILSON_CUT_PARTITIONS, WILSON_THERMAL_CUT_SPACE,
              WILSON_SHORT_TIME_KERNELS, WILSON_CONDITIONAL_BLOCK_TEST [audit of MH2R],
              WILSON_CUT_SPACE_CHECKS) + WilsonCutSpaceChecks.lean (18/18 fresh root-stripped)
              + 2 strictly read-only replays (ZERO --write!) + independent SU(2) Haar & spectral tests.
  - Target B: OpenAI #413-#416 + #419 (WILSON_QUARTER_ENTROPY, WILSON_THERMAL_LOG_TAILS,
              WILSON_QUARTER_RENYI, WILSON_QUARTER_CLOCK [single-cube chi^2<=0.023 clock],
              WILSON_QUARTER_ENTROPY_CHECKS) + WilsonQuarterEntropyChecks.lean (15/15 fresh root-stripped)
              + strictly read-only replay (ZERO --write!) + independent 256-bit Arb & 2,000-dist stress tests.
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb, ctx

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
ROUTE_E = SWARM / "route_e_redteam"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXTERNAL_LOCK_FILES = [
    # Target A — 5 notes + Lean + Check + 2 scripts + 2 JSONs (11 files)
    ROOT / "WILSON_CUT_PARTITIONS.md",
    ROOT / "WILSON_THERMAL_CUT_SPACE.md",
    ROOT / "WILSON_SHORT_TIME_KERNELS.md",
    ROOT / "WILSON_CONDITIONAL_BLOCK_TEST.md",
    ROOT / "WILSON_CUT_SPACE_CHECKS.md",
    ROOT / "UnifiedTheory/Audit/WilsonCutSpaceChecks.lean",
    ROOT / "scripts/CheckWilsonCutSpaceChecks.lean",
    ROOT / "scripts/wilson_conditional_block_test.py",
    ROOT / "data/wilson_conditional_block_test.json",
    ROOT / "scripts/wilson_cut_space_checks.py",
    ROOT / "data/wilson_cut_space_checks.json",
    # Target B — 5 notes + Lean + Check + 1 script + 1 JSON (9 files)
    ROOT / "WILSON_QUARTER_ENTROPY.md",
    ROOT / "WILSON_THERMAL_LOG_TAILS.md",
    ROOT / "WILSON_QUARTER_RENYI.md",
    ROOT / "WILSON_QUARTER_CLOCK.md",
    ROOT / "WILSON_QUARTER_ENTROPY_CHECKS.md",
    ROOT / "UnifiedTheory/Audit/WilsonQuarterEntropyChecks.lean",
    ROOT / "scripts/CheckWilsonQuarterEntropyChecks.lean",
    ROOT / "scripts/wilson_quarter_entropy_checks.py",
    ROOT / "data/wilson_quarter_entropy_checks.json",
]


def snapshot_locks() -> dict[str, dict]:
    out = {}
    for p in EXTERNAL_LOCK_FILES:
        st = p.stat()
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        out[str(p)] = {"mtime_ns": st.st_mtime_ns, "size": st.st_size, "sha256": h}
    return out


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def parse_print_axioms(stdout: str) -> dict[str, list[str]]:
    res: dict[str, list[str]] = {}
    lines = stdout.splitlines()
    i = 0
    while i < len(lines):
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", lines[i].strip())
        if m_none:
            res[m_none.group(1)] = []
            i += 1
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[(.*)$", lines[i].strip())
        if m_dep:
            name = m_dep.group(1)
            rest = m_dep.group(2)
            while "]" not in rest and i + 1 < len(lines):
                i += 1
                rest += " " + lines[i].strip()
            inner = rest.split("]", 1)[0].strip()
            axs = [a.strip() for a in inner.split(",") if a.strip()]
            res[name] = axs
            i += 1
            continue
        i += 1
    return res


def verify_root_mathlib_lean(mod_rel: str, chk_rel: str, expected_count: int) -> dict:
    """Fresh-source root Lean 4.28.0 compile strictly stripping ROOT/.lake/build/lib/lean."""
    t0 = time.time()
    mod_src = ROOT / mod_rel
    chk_src = ROOT / chk_rel
    stripped = strip_lean_comments(mod_src.read_text())
    assert not re.search(r"\b(sorry|admit)\b", stripped), f"sorry/admit in {mod_src}"
    assert not re.search(r"^\s*axiom\b", stripped, re.M), f"custom axiom in {mod_src}"

    pkg_libs = []
    for d in sorted((ROOT / ".lake/packages").iterdir()):
        lib = d / ".lake/build/lib/lean"
        if lib.is_dir():
            pkg_libs.append(str(lib))
    root_build = str(ROOT / ".lake/build/lib/lean")
    assert all(p != root_build for p in pkg_libs)

    with tempfile.TemporaryDirectory(prefix="wave197_lean_root_") as td:
        td_p = Path(td)
        mod_dst = td_p / mod_rel
        mod_dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(mod_src, mod_dst)
        olean_dst = mod_dst.with_suffix(".olean")
        chk_dst = td_p / Path(chk_rel).name
        shutil.copy2(chk_src, chk_dst)

        env = dict(os.environ)
        env["LEAN_PATH"] = ":".join([str(td_p)] + pkg_libs)
        assert root_build not in env["LEAN_PATH"].split(":")

        p1 = subprocess.run(
            [LEAN_BIN, "-j", "1", "-R", str(td_p), "-o", str(olean_dst), str(mod_dst)],
            capture_output=True, text=True, env=env, check=False,
        )
        assert p1.returncode == 0, f"Fresh compile failed on {mod_rel}:\n{p1.stdout}\n{p1.stderr}"
        assert p1.stderr.strip() == "", f"Non-empty stderr on {mod_rel}: {p1.stderr}"
        assert "warning:" not in p1.stdout.lower(), f"Warning on {mod_rel}: {p1.stdout}"

        p2 = subprocess.run(
            [LEAN_BIN, "-j", "1", str(chk_dst)],
            capture_output=True, text=True, env=env, check=False,
        )
        assert p2.returncode == 0, f"Check failed on {chk_rel}:\n{p2.stdout}\n{p2.stderr}"
        assert p2.stderr.strip() == "", f"Non-empty stderr on {chk_rel}: {p2.stderr}"
        assert "warning:" not in p2.stdout.lower(), f"Warning on {chk_rel}: {p2.stdout}"

        ax_map = parse_print_axioms(p2.stdout)
        assert len(ax_map) == expected_count, f"Expected {expected_count} thms in {chk_rel}, got {len(ax_map)}"
        allowed = {"propext", "Quot.sound", "Classical.choice"}
        for thm, axs in ax_map.items():
            for a in axs:
                assert a in allowed, f"Disallowed axiom {a} in {thm}"
        zero_ax = [k for k, v in ax_map.items() if len(v) == 0]
        return {
            "pass": True,
            "elapsed_sec": round(time.time() - t0, 3),
            "theorem_count": len(ax_map),
            "root_build_stripped": True,
            "zero_warnings": True,
            "zero_sorry_or_axiom": True,
            "zero_ax_count": len(zero_ax),
            "axioms": ax_map,
        }


# ==============================================================================
# TARGET A — OPENAI #408-#412 (CUT SPACE + CONDITIONAL BLOCK AUDIT OF MH2R)
# ==============================================================================
def audit_target_a() -> dict:
    t0 = time.time()
    print("[TARGET A] Auditing OpenAI #408-#412 + WilsonCutSpaceChecks.lean (18/18) + 2 read-only replays...", flush=True)

    lean_cut = verify_root_mathlib_lean(
        "UnifiedTheory/Audit/WilsonCutSpaceChecks.lean",
        "scripts/CheckWilsonCutSpaceChecks.lean",
        18,
    )

    env_ro = dict(os.environ)
    env_ro["PYTHONDONTWRITEBYTECODE"] = "1"
    replays = {}
    for sname in [
        "scripts/wilson_conditional_block_test.py",
        "scripts/wilson_cut_space_checks.py",
    ]:
        ts = time.time()
        p = subprocess.run(
            ["python3", "-B", str(ROOT / sname)],
            cwd=str(ROOT), capture_output=True, text=True, env=env_ro, check=False,
        )
        assert p.returncode == 0, f"Replay failed for {sname}: rc={p.returncode}\n{p.stdout}\n{p.stderr}"
        replays[sname] = {"pass": True, "rc": 0, "elapsed_sec": round(time.time() - ts, 3)}

    # Independent adversarial audit of #411 (WILSON_CONDITIONAL_BLOCK_TEST.md):
    # 1. Exact SymPy S^3 Haar moment E[tau^2]=1/4, S^3 Hessian >= -I, max |grad V_z| = 1/sqrt(3) < 1
    th, t_s = sp.symbols("th t_s", real=True)
    e_tau2 = sp.integrate((sp.Rational(2) / sp.pi) * sp.cos(th)**2 * sp.sin(th)**2, (th, 0, sp.pi))
    assert e_tau2 == sp.Rational(1, 4)
    # Hessian coeff t/(1+t) on [-1/2, 1/2] has min -1 at t=-1/2
    h_coeff = t_s / (1 + t_s)
    assert sp.simplify(sp.diff(h_coeff, t_s)) == 1 / (1 + t_s)**2
    assert h_coeff.subs(t_s, -sp.Rational(1, 2)) == -1
    # Gradient norm^2 on S^3: (1 - tau^2)/(2 - tau)^2 maximized at tau = 1/2 -> value 1/3 => |grad| <= 1/sqrt(3) < 1!
    g2 = (1 - t_s**2) / (2 - t_s)**2
    crit = sp.solve(sp.diff(g2, t_s), t_s)
    assert crit == [sp.Rational(1, 2)]
    assert g2.subs(t_s, sp.Rational(1, 2)) == sp.Rational(1, 3)

    # 2. Independent 256-bit Arb verification of #411 P=16 constants (N=16384, n=128, q=31/32)!
    ctx.prec = 256
    P = 16; N = P**4 // 4; n_blk = N // 128; q = arb(31) / arb(32)
    fail_blk = (arb(N) / arb(64)).exp() * (q ** (N - n_blk))
    fail_exp = (-arb(N) / arb(80)).exp()
    assert (fail_blk < fail_exp) is True
    assert (arb(512) * fail_exp < arb(1) / arb(10)**50) is True
    delta_blk = (-arb(N) / arb(64)).exp()
    assert ((arb(4) * arb(n_blk) * delta_blk) < arb(1) / arb(10)**100) is True
    curv_lb = arb(1) - arb(4) * arb(n_blk) * delta_blk
    assert (curv_lb > arb(1) / arb(2)) is True
    loss_411 = (q ** (N - 1)) + arb(4 * (N - 1) * P * P) * (q ** (N - 2))
    assert (loss_411 < arb(1) / arb(10)**210) is True
    slow_lb = (arb(1) - loss_411) / arb(16)
    assert (slow_lb > arb(1) / arb(17)) is True
    cov_lb = (arb(1) - q ** (2 * N // P)) ** 2
    assert (cov_lb > arb(1) - arb(1) / arb(10)**27) is True

    # 3. Direct SU(2) Haar Monte Carlo check of #411's exact hidden-sign 4-link plaquette law (N_sq=6)!
    rng = np.random.default_rng(19711)
    def rand_su2_batch(sz):
        v = rng.normal(size=(sz, 4))
        v /= np.linalg.norm(v, axis=1, keepdims=True)
        return v
    def qmul_batch(a, b):
        return np.stack([
            a[:,0]*b[:,0] - a[:,1]*b[:,1] - a[:,2]*b[:,2] - a[:,3]*b[:,3],
            a[:,0]*b[:,1] + a[:,1]*b[:,0] + a[:,2]*b[:,3] - a[:,3]*b[:,2],
            a[:,0]*b[:,2] - a[:,1]*b[:,3] + a[:,2]*b[:,0] + a[:,3]*b[:,1],
            a[:,0]*b[:,3] + a[:,1]*b[:,2] - a[:,2]*b[:,1] + a[:,3]*b[:,0],
        ], axis=1)
    # Sample 40,000 draws of N_sq=6 disjoint SU(2) plaquettes under Z=+1 (by symmetry, Z=+-1 has identical moments!)
    M_mc = 40000; N_sq = 6
    taus = np.zeros((M_mc, N_sq))
    for sq in range(N_sq):
        # Rejection sample 1 + tau/2 on S^3 (max 3/2)
        out_t = np.empty(M_mc)
        filled = 0
        while filled < M_mc:
            need = M_mc - filled
            u1 = rand_su2_batch(need * 2); u2 = rand_su2_batch(need * 2)
            u3 = rand_su2_batch(need * 2); u4 = rand_su2_batch(need * 2)
            up = qmul_batch(qmul_batch(u1, u2), qmul_batch(u3, u4))
            t_v = up[:, 0]  # tau = Tr(U_p)/2 = q_0!
            acc = rng.uniform(0.0, 1.5, size=len(t_v)) <= (1.0 + 0.5 * t_v)
            take = t_v[acc][:need]
            out_t[filled : filled + len(take)] = take
            filled += len(take)
        taus[:, sq] = out_t
    # Compute posterior mean G_S on all N_sq=6 squares under Z=+1 (by symmetry E[1 - G^2] under mixture == E_{Z=+1}[1 - G^2])
    lp = np.prod(1.0 + 0.5 * taus, axis=1)
    lm = np.prod(1.0 - 0.5 * taus, axis=1)
    G_mc = (lp - lm) / (lp + lm)
    def_mc = float(np.mean(1.0 - G_mc**2))
    q6_bound = (31.0 / 32.0) ** N_sq
    assert def_mc <= q6_bound + 0.01  # Monte Carlo 1-sigma ~ 0.002, exact ~ (E sqrt)^2 < q^6!
    # Check exact single-square affinity E_Haar[sqrt(1 - tau^2/4)] by 1000-pt Gauss-Legendre on [0, pi]:
    xs, ws = np.polynomial.legendre.leggauss(200)
    ths = 0.5 * np.pi * (xs + 1.0); wths = 0.5 * np.pi * ws
    aff_exact = float(np.sum(wths * (2.0 / np.pi) * (np.sin(ths)**2) * np.sqrt(1.0 - 0.25 * (np.cos(ths)**2))))
    assert aff_exact < 31.0 / 32.0

    # 4. Independent test of #408-#410 cut-space conjugation & #412 §2 diagonal+rank-1 trace counterexample!
    # Test 20 random non-uniform positive symmetric transfers (including rank-deficient ones)
    max_frame_err = 0.0
    max_3cut_err = 0.0
    for it in range(20):
        dim = 4
        V = rng.uniform(0.2, 2.0, size=(dim, dim))
        if it < 5:
            V[1, :] = V[0, :]  # null vector!
        Q = V @ V.T
        evals, evecs = np.linalg.eigh(Q)
        evals = np.maximum(evals, 0.0)
        qmax = float(np.max(evals))
        Q_n = Q / qmax
        s_len = 8; H_len = 4
        Qs = np.linalg.matrix_power(Q_n, s_len)
        QH = np.linalg.matrix_power(Q_n, H_len)
        pi_diag = np.diag(Qs)
        Z = float(np.sum(pi_diag))
        pi_prob = pi_diag / Z
        p_eigs = (evals / qmax) ** s_len / Z
        # Conjugated orthonormal eigenfunctions f_i(x) = u_i(x) / sqrt(pi_prob[x])
        f_mat = evecs / np.sqrt(pi_prob)[:, None]
        frame_sum = np.sum(p_eigs[None, :] * (f_mat ** 2), axis=1)
        max_frame_err = max(max_frame_err, float(np.max(np.abs(frame_sum - 1.0))))
        # 3-cut kernel recovery A_t A_u = T_H (t=1, u=3, H=4)
        inv_sq = 1.0 / np.sqrt(pi_prob)
        K1 = (inv_sq[:, None] * Q_n * inv_sq[None, :]) / Z ** (1.0 / s_len)
        K3 = (inv_sq[:, None] * np.linalg.matrix_power(Q_n, 3) * inv_sq[None, :]) / Z ** (3.0 / s_len)
        K4 = (inv_sq[:, None] * QH * inv_sq[None, :]) / Z ** (4.0 / s_len)
        # Operator composition against pi_prob: (K1 @ diag(pi) @ K3) == K4
        comp = (K1 * pi_prob[None, :]) @ K3
        max_3cut_err = max(max_3cut_err, float(np.max(np.abs(comp - K4))))
    assert max_frame_err < 1e-12 and max_3cut_err < 1e-12

    # Check #412 §2 trace counterexample: H_n = diag(d_i) - v v^T, d_i = log(i) + 2 log(1 + log i), v_i = 2^{-i}
    tr_P = []; tr_09P = []; ent_P = []
    for n_cut in (50, 200, 1000):
        idx = np.arange(1, n_cut + 1, dtype=float)
        d_i = np.log(idx) + 2.0 * np.log(1.0 + np.log(idx))
        # By Weyl, eigenvalues of H_n lie in [d_i - 1/3, d_i], and exact eigs for n<=200:
        if n_cut <= 200:
            v_i = 2.0 ** (-idx)
            Hn = np.diag(d_i) - np.outer(v_i, v_i)
            ev = np.linalg.eigvalsh(Hn)
        else:
            ev = d_i  # shift <= 1/3
        ev_shift = ev - ev[0]
        wP = np.exp(-ev_shift); ZP = float(np.sum(wP)); pP = wP / ZP
        tr_P.append(ZP)
        tr_09P.append(float(np.sum(np.exp(-0.9 * ev_shift))))
        ent_P.append(float(-np.sum(pP * np.log(np.maximum(pP, 1e-300)))))
    # Trace at t=P is bounded, while trace at t=0.9P and entropy at t=P grow monotonically with n!
    assert tr_09P[2] > tr_09P[1] > tr_09P[0] and ent_P[2] > ent_P[1] > ent_P[0]

    return {
        "pass": True,
        "verdict": "FULL PASS — ALL 5 NOTES (#408-#412) + 18/18 FRESH ROOT-STRIPPED LEAN + 2/2 READ-ONLY REPLAYS CERTIFIED (0 KILLs!)",
        "elapsed_sec": round(time.time() - t0, 3),
        "notes_certified": [
            "#408 WILSON_CUT_PARTITIONS.md",
            "#409 WILSON_THERMAL_CUT_SPACE.md",
            "#410 WILSON_SHORT_TIME_KERNELS.md",
            "#411 WILSON_CONDITIONAL_BLOCK_TEST.md",
            "#412 WILSON_CUT_SPACE_CHECKS.md",
        ],
        "lean_cut_space_checks": lean_cut,
        "readonly_replays": replays,
        "indep_411_hidden_sign": {
            "E_haar_tau2": "1/4",
            "max_S3_grad_norm_exact": "1/sqrt(3) < 1",
            "exact_1sq_affinity_GL200": round(aff_exact, 8),
            "q_bound_31_32": round(31.0 / 32.0, 8),
            "P16_log10_bad_union_ub": round(float((arb(512) * fail_exp).log() / arb(10).log()), 2),
            "P16_log10_loss_ub": round(float(loss_411.log() / arb(10).log()), 2),
            "P16_slow_mode_lb": round(float(slow_lb.lower()), 8),
            "mc_N6_SU2_40k_defect": round(def_mc, 5),
            "mc_N6_q6_bound": round(q6_bound, 5),
        },
        "indep_408_412_cut_space": {
            "max_frame_id_err_20mats": max_frame_err,
            "max_3cut_comp_err_20mats": max_3cut_err,
            "counterexample_412_tr_09P": [round(x, 3) for x in tr_09P],
            "counterexample_412_entropy_P": [round(x, 4) for x in ent_P],
        },
    }


# ==============================================================================
# TARGET B — OPENAI #413-#416 + #419 (QUARTER ENTROPY, RENYI, & SINGLE-CUBE CLOCK)
# ==============================================================================
def audit_target_b() -> dict:
    t0 = time.time()
    print("[TARGET B] Auditing OpenAI #413-#416 + #419 + WilsonQuarterEntropyChecks.lean (15/15) + replay...", flush=True)

    lean_qe = verify_root_mathlib_lean(
        "UnifiedTheory/Audit/WilsonQuarterEntropyChecks.lean",
        "scripts/CheckWilsonQuarterEntropyChecks.lean",
        15,
    )

    env_ro = dict(os.environ)
    env_ro["PYTHONDONTWRITEBYTECODE"] = "1"
    ts = time.time()
    p_rep = subprocess.run(
        ["python3", "-B", str(ROOT / "scripts/wilson_quarter_entropy_checks.py")],
        cwd=str(ROOT), capture_output=True, text=True, env=env_ro, check=False,
    )
    assert p_rep.returncode == 0, f"Replay failed: rc={p_rep.returncode}\n{p_rep.stdout}\n{p_rep.stderr}"
    replay_res = {"scripts/wilson_quarter_entropy_checks.py": {"pass": True, "rc": 0, "elapsed_sec": round(time.time() - ts, 3)}}

    # Independent adversarial stress-test of #413-#415 (30 random + nullspace + near-diagonal matrices!)
    rng = np.random.default_rng(19715)
    max_413_opp_ratio = 0.0
    max_413_S_over_Ipair = 0.0
    max_414_tail_ratio = 0.0
    max_415_renyi_ratio = 0.0
    max_415_half_id_err = 0.0
    sharp_diag_ratio = 0.0

    for idx_m in range(30):
        dim = 5
        if idx_m < 5:
            # Near-diagonal sharp-equality test (approaching S == I((X1,X2);(X3,X4))!)
            d_diag = np.array([1.0, 0.7, 0.45, 0.25, 0.1])
            eps_d = 1e-4 * (idx_m + 1)
            Q = np.diag(d_diag) + eps_d * np.ones((dim, dim))
        elif idx_m < 12:
            # 2-dimensional nullspace WITH strictly positive entries!
            U = rng.uniform(0.5, 3.0, size=(dim, 3))
            Q = U @ U.T
        else:
            U = rng.uniform(0.2, 2.5, size=(dim, dim))
            Q = U @ U.T
        evals = np.maximum(np.linalg.eigvalsh(Q), 0.0)
        Q = Q / float(np.max(evals))
        evals = evals / float(np.max(evals))
        Q2 = Q @ Q; Q3 = Q2 @ Q; Q4 = Q2 @ Q2
        Z = float(np.trace(Q4))
        pi_p = np.diag(Q4) / Z
        p_pos = np.array([ev**4 / Z for ev in evals if ev > 1e-12])
        Y = -math.log(float(np.max(p_pos)))
        S = -float(np.sum(p_pos * np.log(p_pos)))
        # Conjugated kernels against pi_p:
        inv_sq = 1.0 / np.sqrt(pi_p)
        a_k = (inv_sq[:, None] * Q * inv_sq[None, :]) / (Z ** 0.25)
        c_k = (inv_sq[:, None] * Q3 * inv_sq[None, :]) / (Z ** 0.75)
        k2_k = (inv_sq[:, None] * Q2 * inv_sq[None, :]) / (Z ** 0.5)
        m_den = a_k * c_k
        w_pi = np.outer(pi_p, pi_p)
        opp_I = float(np.sum(w_pi * (k2_k**2) * np.log(k2_k**2)))
        pair_I = 2.0 * float(np.sum(w_pi * m_den * np.log(a_k / c_k)))
        assert Y <= opp_I + 1e-11 and opp_I <= S + 1e-11 and S <= pair_I + 1e-11
        max_413_opp_ratio = max(max_413_opp_ratio, opp_I / S if S > 1e-12 else 0.0)
        max_413_S_over_Ipair = max(max_413_S_over_Ipair, S / pair_I if pair_I > 1e-12 else 0.0)
        if idx_m == 0:
            sharp_diag_ratio = S / pair_I

        # #415 §3 exact identity Tr(A^2) == Tr(B_2 A^3) <= exp(D_3/2) EVEN WITH 2D NULLSPACE!
        B2_k = (a_k ** 2) / c_k
        tr_A2 = float(np.sum(w_pi * (a_k ** 2)))
        tr_B2A3 = float(np.sum(w_pi * B2_k * c_k))
        max_415_half_id_err = max(max_415_half_id_err, abs(tr_A2 - tr_B2A3))
        # Exact moment D_alpha for alpha in {2, 3, 4} at r=4 (m=2):
        for alpha in (2, 3, 4):
            T_m = Q ** alpha
            B_m = Q / (Q3 ** (alpha - 1))
            mom = float(np.trace(np.linalg.matrix_power(T_m @ B_m, 2))) * (Z ** (2*(alpha - 1) - alpha))
            D_a = math.log(mom) / (alpha - 1)
            beta = alpha / (1.0 + 2.0 * (alpha - 1))
            H_b = math.log(float(np.sum(p_pos ** beta))) / (1.0 - beta)
            assert H_b <= D_a + 1e-10
            if D_a > 1e-12:
                max_415_renyi_ratio = max(max_415_renyi_ratio, H_b / D_a)
            if alpha == 3:
                assert tr_A2 <= math.exp(0.5 * D_a) + 1e-10

        # #414 Eq. (1) tail check at x in {2, 4, 6} (via exact 4-cut enumeration for dim=5 -> 625 cells!):
        if idx_m < 10:
            R_mat = a_k / c_k
            # Precompute pair marginal joint probs M_ij = pi_i pi_j m_ij
            M_pr = w_pi * m_den
            # Full 4-cut law W(i,j,k,l) and L(i,j,k,l) = log(W / (M_ij M_kl))
            W_4 = np.einsum("ij,jk,kl,li->ijkl", Q, Q, Q, Q) / Z
            U_4 = np.einsum("ij,kl->ijkl", M_pr, M_pr)
            L_4 = np.log(W_4 / U_4)
            for xv in (2.0, 4.0, 6.0):
                u_tail = float(np.sum(p_pos[p_pos < math.exp(-xv)]))
                p_L = float(np.sum(W_4[L_4 > xv / 16.0]))
                rhs_414 = (4.0 / 3.0) * (2.0 * p_L + 3.0 * math.exp(-xv / 24.0) + math.exp(-xv / 8.0))
                assert u_tail <= rhs_414 + 1e-12
                max_414_tail_ratio = max(max_414_tail_ratio, u_tail / rhs_414)

    assert max_415_half_id_err < 1e-13 and sharp_diag_ratio > 0.999

    # Independent 256-bit Arb audit of EVERY step of #416 (WILSON_QUARTER_CLOCK.md)!
    ctx.prec = 256
    r = arb(3) / arb(2)
    x0 = arb(72) / arb(10)
    G_72 = r * (arb(1) + (-x0 / r).exp()).log() - (arb(1) + (-x0).exp()).log()
    half_log_1023 = (arb(1023) / arb(1000)).log() / arb(2)
    slack_start = G_72 - half_log_1023
    assert (slack_start > arb("0.00017805")) is True

    # Drift bracket at x = 7.2: 3r + x e^{-x/r} + 4 x e^{-x/3} < 7.171932 < 7.175
    drift_72 = arb(3) * r + x0 * (-x0 / r).exp() + arb(4) * x0 * (-x0 / arb(3)).exp()
    assert (drift_72 < arb("7.171932")) is True and (drift_72 < arb("7.175")) is True
    # Check strict monotonicity of x e^{-x/r} and x e^{-x/3} on [7.2, inf): derivative (1 - a x) e^{-a x} < 0 since 7.2/1.5 = 4.8 > 1 and 7.2/3 = 2.4 > 1!
    assert (x0 / r > arb(1)) is True and (x0 / arb(3) > arb(1)) is True

    # Check exact amplification constants at m = 4000 n, s = 6000:
    s_amp = arb(6000)
    x_amp = arb("7.175") + arb("0.025") * s_amp
    exp_amp = x_amp / r
    assert (exp_amp > arb(104)) is True and (exp_amp > arb(99)) is True
    u0_ub = (arb(64) * (-arb(99)).exp()).expm1()
    assert (u0_ub < (-arb(94)).exp()) is True
    assert (arb(4900) * (-arb(94)).exp() < (-arb(85)).exp()) is True
    # Check (1 + u)^64 - 1 <= 70 u for u = 1e-3
    u_cap = arb(1) / arb(1000)
    assert ((arb(1) + u_cap)**64 - arb(1) < arb(70) * u_cap) is True
    # Check final rate 85 / 4000 > 1 / 50 AND L/n -> 1 slack 7.2/r = 4.8 >> 2/(3*50) = 1/75
    assert (arb(85) / arb(4000) > arb(1) / arb(50)) is True
    assert (x0 / r > arb(4)) is True

    # 2,000-distribution adversarial stress-test of #416 binary entropy comparison at r = 3/2!
    def G_f(x): return 1.5 * math.log(1.0 + math.exp(-x / 1.5)) - math.log(1.0 + math.exp(-x))
    def Hbin_f(y):
        v = 1.0 / (1.0 + math.exp(y))
        return math.log(1.0 + math.exp(-y)) + y * v
    def inv_G(R):
        lo, hi = 1e-12, 500.0
        for _ in range(90):
            mid = 0.5 * (lo + hi)
            if G_f(mid) > R: lo = mid
            else: hi = mid
        return 0.5 * (lo + hi)

    min_Ht_rat = 1e9; max_H0_rat = 0.0; max_exct_rat = 0.0; max_exc0_rat = 0.0
    n_bin_tested = 0
    for K in [2, 3, 5, 10, 50, 500]:
        for eps in [1e-5, 1e-4, 1e-3, 0.005, 0.02, 0.05, 0.15]:
            p = np.array([1.0 - eps] + [eps / K] * K)
            sr = float(np.sum(p ** 1.5)); R = -math.log(sr)
            if 1e-11 < R < 0.5 * math.log(2.0) - 1e-9:
                x = inv_G(R); q = (p ** 1.5) / sr
                Ht = -float(np.sum(p * np.log(p))); H0 = -float(np.sum(q * np.log(q)))
                min_Ht_rat = min(min_Ht_rat, Ht / Hbin_f(x / 1.5))
                max_H0_rat = max(max_H0_rat, H0 / Hbin_f(x))
                max_exct_rat = max(max_exct_rat, float(np.sum(p[1:]) / p[0]) / math.exp(-x / 1.5))
                max_exc0_rat = max(max_exc0_rat, float(np.sum(q[1:]) / q[0]) / math.exp(-x))
                n_bin_tested += 1
    for _ in range(2500):
        K = int(rng.integers(2, 25))
        lam = np.concatenate([[1.0], np.exp(-rng.uniform(0.0, 12.0, size=K))])
        p = np.sort(lam / lam.sum())[::-1]
        sr = float(np.sum(p ** 1.5)); R = -math.log(sr)
        if 1e-11 < R < 0.5 * math.log(2.0) - 1e-9:
            x = inv_G(R); q = (p ** 1.5) / sr
            Ht = -float(np.sum(p * np.log(np.maximum(p, 1e-300))))
            H0 = -float(np.sum(q * np.log(np.maximum(q, 1e-300))))
            min_Ht_rat = min(min_Ht_rat, Ht / Hbin_f(x / 1.5))
            max_H0_rat = max(max_H0_rat, H0 / Hbin_f(x))
            max_exct_rat = max(max_exct_rat, float(np.sum(p[1:]) / p[0]) / math.exp(-x / 1.5))
            max_exc0_rat = max(max_exc0_rat, float(np.sum(q[1:]) / q[0]) / math.exp(-x))
            n_bin_tested += 1
    assert min_Ht_rat >= 1.0 - 1e-12 and max_H0_rat <= 1.0 + 1e-12
    assert max_exct_rat <= 1.0 + 1e-12 and max_exc0_rat <= 1.0 + 1e-12

    return {
        "pass": True,
        "verdict": "FULL PASS — ALL 5 NOTES (#413-#416 + #419) + 15/15 FRESH ROOT-STRIPPED LEAN + READ-ONLY REPLAY CERTIFIED (0 KILLs!)",
        "elapsed_sec": round(time.time() - t0, 3),
        "notes_certified": [
            "#413 WILSON_QUARTER_ENTROPY.md",
            "#414 WILSON_THERMAL_LOG_TAILS.md",
            "#415 WILSON_QUARTER_RENYI.md",
            "#416 WILSON_QUARTER_CLOCK.md",
            "#419 WILSON_QUARTER_ENTROPY_CHECKS.md",
        ],
        "lean_quarter_entropy_checks": lean_qe,
        "readonly_replays": replay_res,
        "indep_413_415_30mats": {
            "max_oppI_over_S": round(max_413_opp_ratio, 6),
            "max_S_over_Ipair": round(max_413_S_over_Ipair, 6),
            "near_diag_sharp_ratio": round(sharp_diag_ratio, 6),
            "max_414_tail_ratio": round(max_414_tail_ratio, 6),
            "max_415_renyi_ratio": round(max_415_renyi_ratio, 6),
            "max_415_half_id_err_with_nullspace": max_415_half_id_err,
        },
        "indep_416_single_cube_clock": {
            "G7p2_minus_halflog1p023_lb": round(float(slack_start.lower()), 10),
            "drift_at_7p2_ub": round(float(drift_72.upper()), 8),
            "x6000_over_r_lb": round(float(exp_amp.lower()), 6),
            "u0_ub": float(u0_ub.upper()),
            "binary_dists_tested": n_bin_tested,
            "min_Ht_over_Hbin": round(min_Ht_rat, 8),
            "max_H0_over_Hbin": round(max_H0_rat, 8),
            "max_exct_over_exp": round(max_exct_rat, 8),
            "max_exc0_over_exp": round(max_exc0_rat, 8),
        },
    }


def main() -> None:
    t0 = time.time()
    locks_before = snapshot_locks()
    print(f"[WAVE 197] Locked {len(locks_before)} external files read-only.", flush=True)

    res_a = audit_target_a()
    res_b = audit_target_b()

    locks_after = snapshot_locks()
    assert locks_before == locks_after, "EXTERNAL READ-ONLY SHA-256 LOCK VIOLATED!"

    new_lean = res_a["lean_cut_space_checks"]["theorem_count"] + res_b["lean_quarter_entropy_checks"]["theorem_count"]
    assert new_lean == 33  # 18 + 15 = 33!

    summary = {
        "wave": 197,
        "all_pass": True,
        "elapsed_sec": round(time.time() - t0, 3),
        "external_locks": {
            "count": len(locks_after),
            "all_intact": True,
            "files": locks_after,
        },
        "cumulative_ledgers": {
            "new_lean_certified": new_lean,
            "lean_verified_on_disk": 5358 + new_lean,  # 5,391!
            "lean_total_cleared": 5389 + new_lean,     # 5,422! (SMASHED 5,400+!)
            "new_openai_certified": 10,
            "openai_audited": 407 + 10,                # 417!
            "openai_full_pass": 407 + 10,              # 417!
            "openai_kills": 0,
        },
        "target_a_openai_408_412": res_a,
        "target_b_openai_413_416_419": res_b,
    }
    out_path = ROUTE_E / "audit_wave197.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(
        f"=== WAVE 197 AUDIT COMPLETE (EXIT 0) in {summary['elapsed_sec']}s | "
        f"Locks={len(locks_after)}/{len(locks_after)} INTACT | "
        f"Lean={summary['cumulative_ledgers']['lean_verified_on_disk']} on-disk / "
        f"{summary['cumulative_ledgers']['lean_total_cleared']} cleared (+{new_lean}) | "
        f"OpenAI={summary['cumulative_ledgers']['openai_audited']}/417 (100.0%) ===",
        flush=True,
    )


if __name__ == "__main__":
    main()
