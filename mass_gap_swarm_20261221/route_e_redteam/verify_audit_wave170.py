#!/usr/bin/env python3
"""
WAVE 170 NUCLEAR ADVERSARIAL RED-TEAM VERIFICATION SUITE
  - OpenAI #328: WILSON_THERMAL_DIAGONAL_VECTOR.md
  - Root Script Replay (READ-ONLY, NO --write): scripts/wilson_orbit_ranks.py vs data/wilson_orbit_ranks.json
  - Live Lock-Free Lean 4.28.0 Audit: UnifiedTheory/Audit/WilsonOrbitRanks.lean (18/18 theorems)
                                      & scripts/CheckWilsonOrbitRanks.lean

Strictly isolated inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/.
ZERO external writes; (mtime_ns, size, sha256) locked on ALL 5 external read-only targets.
"""

import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import sys, re, json, math, time, shutil, hashlib, tempfile, subprocess
from pathlib import Path
import numpy as np
import sympy as sp

ROUTE_E = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam")
ROOT    = Path("/Users/thomasdifiore/unifiedtheory")
LEAN428 = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXTERNAL_TARGETS = [
    ROOT / "WILSON_THERMAL_DIAGONAL_VECTOR.md",
    ROOT / "scripts/wilson_orbit_ranks.py",
    ROOT / "data/wilson_orbit_ranks.json",
    ROOT / "UnifiedTheory/Audit/WilsonOrbitRanks.lean",
    ROOT / "scripts/CheckWilsonOrbitRanks.lean",
]

def lock_snapshot(paths):
    snap = {}
    for p in paths:
        st = p.stat()
        snap[str(p)] = {
            "mtime_ns": st.st_mtime_ns,
            "size": st.st_size,
            "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
        }
    return snap

def strip_lean_comments(src):
    out = []
    i = 0; n = len(src); depth = 0
    while i < n:
        if depth == 0 and i + 1 < n and src[i:i+2] == "/-":
            depth += 1; i += 2
        elif depth > 0 and i + 1 < n and src[i:i+2] == "/-":
            depth += 1; i += 2
        elif depth > 0 and i + 1 < n and src[i:i+2] == "-/":
            depth -= 1; i += 2
        elif depth == 0 and i + 1 < n and src[i:i+2] == "--":
            while i < n and src[i] != "\n": i += 1
        elif depth == 0:
            out.append(src[i]); i += 1
        else:
            i += 1
    return "".join(out)

def build_lean_path(extra_dir=None):
    paths = []
    if extra_dir is not None:
        paths.append(str(extra_dir))
    paths.append(str(ROOT / ".lake/build/lib/lean"))
    pkg_dir = ROOT / ".lake/packages"
    if pkg_dir.is_dir():
        for name in sorted(os.listdir(pkg_dir)):
            cand = pkg_dir / name / ".lake/build/lib/lean"
            if cand.is_dir():
                paths.append(str(cand))
    return ":".join(paths)

# ==================== 1. LOCK-FREE LEAN 4.28.0 AUDIT OF WilsonOrbitRanks.lean ====================
def audit_lean_orbit_ranks():
    t0 = time.time()
    src_path = ROOT / "UnifiedTheory/Audit/WilsonOrbitRanks.lean"
    chk_path = ROOT / "scripts/CheckWilsonOrbitRanks.lean"
    src = src_path.read_text()
    chk = chk_path.read_text()
    code_only = strip_lean_comments(src)
    for bad in ("sorry", "admit", "axiom ", "native_decide", "unsafe ", "implemented_by", "extern "):
        assert bad not in code_only, f"Forbidden token {bad!r} in WilsonOrbitRanks.lean!"

    thms_src = re.findall(r"^\s*theorem\s+([A-Za-z0-9_']+)", code_only, flags=re.MULTILINE)
    thms_chk = re.findall(r"#print axioms UnifiedTheory\.Audit\.WilsonOrbitRanks\.([A-Za-z0-9_']+)", chk)
    assert len(thms_src) == 18 and thms_src == thms_chk, f"Mismatch: {len(thms_src)} vs {len(thms_chk)}"

    with tempfile.TemporaryDirectory(prefix="w170_lean_") as td:
        td_p = Path(td)
        # Compile fresh copy of WilsonOrbitRanks.lean WITH all 18 #print axioms appended (NO root olean reuse!)
        dst = td_p / "WilsonOrbitRanks.lean"
        shutil.copy2(src_path, dst)
        with open(dst, "a") as f:
            f.write("\n")
            for t in thms_src:
                f.write(f"#print axioms UnifiedTheory.Audit.WilsonOrbitRanks.{t}\n")
        env = dict(os.environ)
        # Exclude root's UnifiedTheory build dir by placing only mathlib/packages in LEAN_PATH!
        pkg_paths = []
        pkg_dir = ROOT / ".lake/packages"
        for name in sorted(os.listdir(pkg_dir)):
            cand = pkg_dir / name / ".lake/build/lib/lean"
            if cand.is_dir():
                pkg_paths.append(str(cand))
        env["LEAN_PATH"] = ":".join(pkg_paths)
        proc = subprocess.run([LEAN428, "-j", "1", str(dst)], capture_output=True, text=True, env=env, check=True, timeout=600)
        assert "warning:" not in proc.stdout and "warning:" not in proc.stderr, f"Lean warnings:\n{proc.stdout}\n{proc.stderr}"

        ax_lines = []
        cur = None
        for ln in proc.stdout.splitlines():
            if ln.startswith("'UnifiedTheory.Audit.WilsonOrbitRanks."):
                if cur is not None: ax_lines.append(cur)
                cur = ln.strip()
            elif cur is not None and ln.strip():
                cur += " " + ln.strip()
        if cur is not None: ax_lines.append(cur)

    assert len(ax_lines) == 18, f"Expected 18 axiom lines, got {len(ax_lines)}"
    zero_ax = [ln for ln in ax_lines if "does not depend on any axioms" in ln]
    for ln in ax_lines:
        assert "sorryAx" not in ln
        if "depends on axioms:" in ln:
            inside = ln.split("[", 1)[1].rsplit("]", 1)[0]
            axs = {a.strip() for a in inside.split(",") if a.strip()}
            assert axs.issubset({"propext", "Classical.choice", "Quot.sound"}), f"Unexpected axioms: {axs}"

    return {
        "theorem_count": len(ax_lines),
        "zero_axiom_count": len(zero_ax),
        "theorem_names": thms_src,
        "elapsed_s": round(time.time() - t0, 3),
        "axioms_lines": ax_lines,
    }

# ==================== 2. READ-ONLY REPLAY OF scripts/wilson_orbit_ranks.py ====================
def audit_replay_orbit_ranks():
    t0 = time.time()
    proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts/wilson_orbit_ranks.py")],
        capture_output=True, text=True, check=True, timeout=300,
    )
    saved = (ROOT / "data/wilson_orbit_ranks.json").read_text()
    assert proc.stdout == saved, "wilson_orbit_ranks.py stdout != saved JSON!"
    obj = json.loads(saved)
    return {
        "byte_exact": True,
        "elapsed_s": round(time.time() - t0, 3),
        "slab_models": obj["slab"]["models"],
        "slab_slow": obj["slab"]["trace_above_three_halves"],
        "return_masks": obj["return_masks"],
        "algebra_systems": obj["algebra"]["systems"],
        "algebra_swaps": obj["algebra"]["swaps"],
        "grid_placements": obj["grid_placements"],
        "gram_cases": len(obj["gram"]),
    }

# ==================== 3. ADVERSARIAL MATH & NUMERICAL STRESS-TESTS OF #328 ====================
def audit_328_math():
    rng = np.random.default_rng(17001)

    # 3A. Explicit 2x2 positive PSD Markov counterexample to naive |(A_F)_{jj}| <= lambda_j^d!
    Q_ce = np.array([[0.6, 0.4], [0.4, 0.6]])
    evs_ce, vecs_ce = np.linalg.eigh(Q_ce)  # evs = [0.2, 1.0]
    lam1 = float(evs_ce[0]); psi1 = vecs_ce[:, 0]
    A_F_ce = np.array([[0.6, -0.4], [-0.4, 0.6]])  # |A_F(x,y)| === Q(x,y) pointwise!
    assert np.allclose(np.abs(A_F_ce), Q_ce)
    AF_11 = abs(float(psi1 @ A_F_ce @ psi1))
    assert AF_11 > 4.99 * lam1 and AF_11 <= 1.0 + 1e-15  # 1.0 == 5.0 * 0.2!

    # 3B. Stress-test §1 Eq. (2), (3), (4) across 40 adversarial PSD nonnegative kernels (incl. near-degenerate slow sectors & d=1,2,3):
    max_eq2_viol = -1e9; max_eq3_viol = -1e9; max_eq4_viol = -1e9
    for trial in range(40):
        m = 6
        # Build symmetric doubly-stochastic PSD kernel Q = W^2 with slow block coupling:
        W = rng.uniform(0.01, 0.2, size=(m, m))
        if trial % 2 == 0:
            # Make 2 nearly disconnected slow blocks (3+3) so z(S) ~ 2!
            W[:3, 3:] *= 0.005; W[3:, :3] *= 0.005
        W = 0.5 * (W + W.T)
        row_s = np.sum(W, axis=1)
        M_sc = float(np.max(row_s)) + 0.5
        W = W + np.diag(M_sc - row_s)
        W /= M_sc
        Q = W @ W  # PSD, symmetric, nonnegative kernel, ||Q||_op = 1!
        assert float(np.min(Q)) >= -1e-15
        evs_q = np.linalg.eigvalsh(Q)
        assert float(evs_q[0]) >= -1e-14 and abs(float(evs_q[-1]) - 1.0) < 1e-12

        S = 24; d = (trial % 3) + 1; l = 2
        S0 = S - 2*l - d
        # Build a genuine multi-step slab operator A_F with |F(x_0, ..., x_d)| <= 1 (signed!):
        # Compose d steps with random signs/weights in [-1, 1] at each step:
        A_F = Q * rng.uniform(-1.0, 1.0, size=(m, m))
        for _ in range(d - 1):
            A_F = A_F @ (Q * rng.uniform(-1.0, 1.0, size=(m, m)))
        Qd = np.linalg.matrix_power(Q, d)
        assert float(np.max(np.abs(A_F) - Qd)) <= 1e-14

        QS  = np.linalg.matrix_power(Q, S)
        QSm = np.linalg.matrix_power(Q, S - d)
        QSp = np.linalg.matrix_power(Q, S + 2*l)
        QSpd = np.linalg.matrix_power(Q, S + 2*l + d)
        QS0 = np.linalg.matrix_power(Q, S0)
        Ql  = np.linalg.matrix_power(Q, l)

        zS   = float(np.trace(QS))
        zSm  = float(np.trace(QSm))
        zSp  = float(np.trace(QSp))
        zSpd = float(np.trace(QSpd))
        zS0  = float(np.trace(QS0))

        omega_F = float(np.trace(QSm @ A_F)) / zS
        rho_B   = float(np.trace(QS @ Ql @ A_F @ Ql)) / zS
        a_vec   = np.sqrt(np.diag(QS) / zS)
        v_vec   = Ql @ a_vec
        v_F     = float(v_vec @ A_F @ v_vec)

        a0_vec  = np.sqrt(np.diag(QS0) / zS0)
        v0_vec  = Ql @ a0_vec
        v0_F    = float(v0_vec @ A_F @ v0_vec)

        max_eq3_viol = max(max_eq3_viol, abs(omega_F - rho_B) - (zSm - zSp) / zS)
        max_eq2_viol = max(max_eq2_viol, abs(omega_F - v_F) - ((zSm - zSp)/zS + 1.0 - zSpd/zS))
        max_eq4_viol = max(max_eq4_viol, abs(omega_F - v0_F) - 2.0 * (1.0 - zS / zS0))
    assert max_eq2_viol <= 1e-12 and max_eq3_viol <= 1e-12 and max_eq4_viol <= 1e-12

    # 3C. §2 Eq. (5) Log-convexity & degenerate k-fold vacuum multiplet stability (Y_P(T) >= log k not-> 0, yet diff -> 0!):
    max_s2_viol = -1e9
    for _ in range(50):
        k_deg = int(rng.integers(2, 9))
        Es = np.concatenate([np.zeros(k_deg), rng.uniform(0.05, 3.0, size=40)])
        t0 = 1.0; T = float(rng.uniform(20.0, 50.0)); h_buf = float(rng.uniform(0.5, 4.0))
        def Y(r): return math.log(float(np.sum(np.exp(-r * Es))))
        diff = Y(T - h_buf) - Y(T + h_buf)
        # Log convexity on [t0, T + h_buf]:
        # Wait: slope on [T-h, T+h] is >= slope on [t0, T-h]? No, convex decreasing =>
        # (Y(T-h) - Y(T+h))/(2h) <= (Y(t0) - Y(T-h))/(T - h - t0) <= Y(t0)/(T - h - t0)!
        ub = (2.0 * h_buf / (T - h_buf - t0)) * Y(t0)
        max_s2_viol = max(max_s2_viol, diff - ub)
        # Also verify Y(T) >= log(k_deg) > 0 while diff is tiny:
        assert Y(T) >= math.log(k_deg) - 1e-12
    assert max_s2_viol <= 1e-12

    # 3D. §3 Subprobability Jensen (even n=2,4,6), positive-mass extraction below m_1, & symbolic exponents:
    max_subjensen_viol = -1e9
    for _ in range(100):
        p_tot = float(rng.uniform(0.1, 1.0))
        w = rng.uniform(0.0, 1.0, size=15); w *= p_tot / float(np.sum(w))
        xs = rng.normal(0.0, 1.5, size=15)
        for n_ev in (2, 4, 6):
            lhs = float(np.sum(w * (xs ** n_ev)))
            rhs = float(np.sum(w * xs)) ** n_ev
            max_subjensen_viol = max(max_subjensen_viol, rhs - lhs)
    assert max_subjensen_viol <= 1e-11

    # Symbolic exponent checks for 0 < beta <= 1/6, beta * q > 3(n+1):
    beta_s, q_s, n_s = sp.symbols("beta q n", positive=True)
    # R^4 / P = P^{4*beta - 1} <= P^{-1/3} for beta <= 1/6:
    assert sp.Rational(4, 6) - 1 == -sp.Rational(1, 3)
    # N^2 R^{-2q} / (N / P^3) = P^{3(n+1) - 2*beta*q}; if beta*q > 3(n+1) then exponent < -3(n+1) < 0!
    exp_dist = sp.simplify(6*n_s - 2*beta_s*q_s - (3*n_s - 3))
    assert sp.simplify(exp_dist - (3*(n_s + 1) - 2*beta_s*q_s)) == 0

    # 3E. §4 Eq. (8) NUCLEAR TEST: Multi-sector PSD nonnegative transfer with DEGENERATE lambda = 1 in NON-INVARIANT sectors!
    # Build 6-state Z_3-symmetric block-diagonal Markov chain: 3 disconnected identical 2-state blocks!
    # The symmetry Z_3 permutes the 3 blocks cyclically!
    # Spectrum: THREE eigenvalues EXACTLY EQUAL TO 1 (one in V, TWO in V^perp!!), so z(S) -> 3 FOREVER!
    # In V (Z_3-invariant vectors = identical across the 3 blocks), the reduced 2x2 block has eigenvalues {1, s_*} with s_* < 1!
    max_eq8_viol1 = -1e9; max_eq8_viol2 = -1e9
    max_slab_err_S200 = 0.0
    for trial in range(30):
        # Asymmetric (non-constant!) 2x2 reversible PSD stochastic matrix with unique Perron Omega_2 (non-uniform!):
        # Construct via stationary pi = [p0, 1-p0] (p0 in [0.2, 0.45]) and reversible W_2:
        p0 = float(rng.uniform(0.2, 0.45)); p1 = 1.0 - p0
        lam_sub = float(rng.uniform(0.25, 0.75))  # second eigenvalue of W_2
        # Reversible transition matrix T_2 = [1]*pi^T + lam_sub * (I - [1]*pi^T)
        # Symmetrized in L^2(pi): Q_2 = diag(sqrt(pi)) T_2 diag(1/sqrt(pi)) = |om><om| + lam_sub * (I - |om><om|)!
        om2 = np.array([math.sqrt(p0), math.sqrt(p1)])
        Q2 = np.outer(om2, om2) + lam_sub * (np.eye(2) - np.outer(om2, om2))
        Q2 = Q2 @ Q2  # strictly PSD, eigenvalues {1.0, lam_sub^2 = s_*}!
        s_star = lam_sub ** 2
        assert float(np.min(Q2)) > 0.0
        # Embed 3 identical disconnected blocks => 6x6 symmetric PSD nonnegative kernel Q with THREE lambda=1 eigenstates!
        Q6 = np.kron(np.eye(3), Q2)
        # Unique Z_3-invariant Perron vector Omega in V:
        Om6 = np.tile(om2, 3) / math.sqrt(3.0)
        assert np.allclose(Q6 @ Om6, Om6) and abs(np.linalg.norm(Om6) - 1.0) < 1e-14

        for S in (4, 10, 40):
            QS = np.linalg.matrix_power(Q6, S)
            zS = float(np.trace(QS))
            assert zS >= 3.0 - 1e-12  # z(S) NEVER converges to 1!
            a6 = np.sqrt(np.diag(QS) / zS)
            # Verify a6 is strictly Z_3-invariant (zero projection on the 2 degenerate lambda=1 non-invariant sectors!):
            assert np.allclose(a6[:2], a6[2:4]) and np.allclose(a6[:2], a6[4:6])
            for k in (1, 2, 5):
                Qk = np.linalg.matrix_power(Q6, k)
                zSk = float(np.trace(np.linalg.matrix_power(Q6, S + k)))
                ov = float(np.dot(a6, Om6))
                lhs = (1.0 - s_star**k) * (1.0 - ov**2)
                mid = 1.0 - float(a6 @ Qk @ a6)
                rhs = 1.0 - zSk / zS
                max_eq8_viol1 = max(max_eq8_viol1, lhs - mid)
                max_eq8_viol2 = max(max_eq8_viol2, mid - rhs)

        # At large S = 200, verify ||a6 - Om6|| ~ 0 AND |omega_S(F) - <Om6, A_F Om6>| ~ 0 on arbitrary Z_3-invariant OR NON-INVARIANT |F|<=1!
        QS200 = np.linalg.matrix_power(Q6, 200)
        z200 = float(np.trace(QS200))
        a200 = np.sqrt(np.diag(QS200) / z200)
        assert float(np.linalg.norm(a200 - Om6)) < 1e-12
        # Pick random non-invariant slab observable |F(x,y)| <= 1 on d=1:
        A_F6 = Q6 * rng.uniform(-1.0, 1.0, size=(6, 6))
        om_200 = float(np.trace(np.linalg.matrix_power(Q6, 199) @ A_F6)) / z200
        stat_F = float(Om6 @ A_F6 @ Om6)
        max_slab_err_S200 = max(max_slab_err_S200, abs(om_200 - stat_F))
    assert max_eq8_viol1 <= 1e-13 and max_eq8_viol2 <= 1e-13 and max_slab_err_S200 < 1e-12

    return {
        "sec1_naive_bound_counterexample": {"lam1": lam1, "AF_11": AF_11, "violation_factor": AF_11 / lam1},
        "sec1_eq2_max_viol": max_eq2_viol,
        "sec1_eq3_max_viol": max_eq3_viol,
        "sec1_eq4_max_viol": max_eq4_viol,
        "sec2_multiplet_logconv_max_viol": max_s2_viol,
        "sec3_subprob_jensen_max_viol": max_subjensen_viol,
        "sec3_exponents_exact": True,
        "sec4_degenerate_noninv_eq8_viol1": max_eq8_viol1,
        "sec4_degenerate_noninv_eq8_viol2": max_eq8_viol2,
        "sec4_S200_slab_ident_err_with_zS_eq_3": max_slab_err_S200,
    }

def main():
    t0 = time.time()
    print("=============================================================================")
    print(" WAVE 170 NUCLEAR RED-TEAM AUDIT — OPENAI #328 + WilsonOrbitRanks.lean (18!)")
    print("=============================================================================")
    snap_before = lock_snapshot(EXTERNAL_TARGETS)

    print("[1/3] Strictly read-only replay of scripts/wilson_orbit_ranks.py (NO --write)...", flush=True)
    r_rep = audit_replay_orbit_ranks()
    print(f"  PASS BYTE-EXACT in {r_rep['elapsed_s']}s (slab={r_rep['slab_models']}, masks={r_rep['return_masks']}, sys={r_rep['algebra_systems']}, swaps={r_rep['algebra_swaps']}, grid={r_rep['grid_placements']})", flush=True)

    print("[2/3] Adversarial math & numerical stress-tests of #328 (incl. degenerate lambda=1 non-inv sectors)...", flush=True)
    r_328 = audit_328_math()
    print(f"  PASS: 2x2 naive-bound CE ratio={r_328['sec1_naive_bound_counterexample']['violation_factor']:.1f}x, eq2/3/4 viol={r_328['sec1_eq2_max_viol']:.2e}/{r_328['sec1_eq3_max_viol']:.2e}/{r_328['sec1_eq4_max_viol']:.2e}", flush=True)
    print(f"  PASS: sec4 degenerate-lambda=1 (z(S)>=3!) eq8 viol={r_328['sec4_degenerate_noninv_eq8_viol1']:.2e}/{r_328['sec4_degenerate_noninv_eq8_viol2']:.2e}, S=200 slab err={r_328['sec4_S200_slab_ident_err_with_zS_eq_3']:.2e}", flush=True)

    print("[3/3] Live lock-free Lean 4.28.0 audit of WilsonOrbitRanks.lean (18/18)...", flush=True)
    r_lean = audit_lean_orbit_ranks()
    print(f"  PASS {r_lean['theorem_count']}/18 ({r_lean['zero_axiom_count']} zero-axiom) in {r_lean['elapsed_s']}s", flush=True)

    snap_after = lock_snapshot(EXTERNAL_TARGETS)
    assert snap_before == snap_after, "EXTERNAL READ-ONLY LOCK VIOLATED!"
    elapsed = round(time.time() - t0, 3)

    out = {
        "status": "ALL_PASS",
        "elapsed_s": elapsed,
        "external_locks_verified": len(EXTERNAL_TARGETS),
        "external_locks_unchanged": True,
        "external_locks": snap_after,
        "lean_wilson_orbit_ranks": r_lean,
        "replay_wilson_orbit_ranks": r_rep,
        "openai_328_stress_tests": r_328,
    }
    out_path = ROUTE_E / "audit_wave170.json"
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nWAVE 170 SUITE COMPLETED IN {elapsed}s -> {out_path} ({len(EXTERNAL_TARGETS)}/{len(EXTERNAL_TARGETS)} locks UNCHANGED). EXIT 0.")

if __name__ == "__main__":
    main()
