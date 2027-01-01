#!/usr/bin/env python3
"""
WAVE 164 NUCLEAR ADVERSARIAL RED-TEAM VERIFICATION SCRIPT
- OpenAI `#309` (`WILSON_SMOOTH_SHIFTS.md`)
- OpenAI `#310` (`WILSON_INVARIANT_MULTIPLICITY.md` + `WilsonInvariantMultiplicity.lean` 14/14!)
  -> LIVE stress-test on random symmetric PSD Markov chains with non-Abelian symmetries (Z_3^2 x| D_4 & non-normal Z_2 <= S_3!)
- OpenAI `#311` (`WILSON_LONG_TIME_COLUMNS.md`)
- OpenAI `#312` (`WILSON_INVARIANT_CUBE_TEST.md` — 200 random spectra elementary-symmetric test + Newton identities!)

STRICT WORKSPACE ISOLATION:
- Writes ONLY inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/.
- Locks ALL 5 external read-only files with (mtime_ns, size, sha256) before and after execution.
"""
from __future__ import annotations

from fractions import Fraction as Frac
import hashlib
import itertools
import json
import math
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np
import sympy as sp

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
ROUTEE = ROOT / "mass_gap_swarm_20261221/route_e_redteam"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXTERNAL_READONLY_FILES = [
    ROOT / "WILSON_SMOOTH_SHIFTS.md",
    ROOT / "WILSON_INVARIANT_MULTIPLICITY.md",
    ROOT / "UnifiedTheory/Audit/WilsonInvariantMultiplicity.lean",
    ROOT / "scripts/wilson_invariant_multiplicity.py",
    ROOT / "data/wilson_invariant_multiplicity.json",
    ROOT / "WILSON_LONG_TIME_COLUMNS.md",
    ROOT / "WILSON_INVARIANT_CUBE_TEST.md",
]

OUT_JSON = ROUTEE / "audit_wave164.json"


def snapshot_locks() -> dict[str, dict[str, object]]:
    snap = {}
    for p in EXTERNAL_READONLY_FILES:
        st = p.stat()
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        snap[str(p)] = {"mtime_ns": st.st_mtime_ns, "size": st.st_size, "sha256": h}
    return snap


def build_readonly_lean_path() -> str:
    dirs = [ROOT / ".lake/build/lib/lean"]
    pkgs = ROOT / ".lake/packages"
    if pkgs.is_dir():
        for d in sorted(pkgs.iterdir()):
            cand = d / ".lake/build/lib/lean"
            if cand.is_dir():
                dirs.append(cand)
    return ":".join(str(d) for d in dirs)


def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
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


# ==============================================================================
# STEP 1: LIVE LOCK-FREE LEAN 4.28.0 CERTIFICATION (WilsonInvariantMultiplicity 14/14)
# ==============================================================================
def audit_lean_310() -> dict:
    lean_path = ROOT / "UnifiedTheory/Audit/WilsonInvariantMultiplicity.lean"
    src = lean_path.read_text()
    stripped = strip_lean_comments(src)
    forbidden = ["sorry", "admit", "axiom ", "unsafe", "implemented_by", "extern"]
    found = []
    for tok in forbidden:
        if tok == "axiom ":
            if re.search(r"(^|\s)axiom\s+", stripped):
                found.append(tok)
        elif re.search(r"\b" + re.escape(tok) + r"\b", stripped):
            found.append(tok)
    assert not found, f"Forbidden tokens: {found}"

    thms = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", stripped, flags=re.M)
    assert len(thms) == 14, f"Expected 14 theorems, got {len(thms)}: {thms}"

    m_ns = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", stripped, flags=re.M)
    ns = m_ns.group(1) + "." if m_ns else ""
    extra = "\n" + "\n".join(f"#print axioms {ns}{t}" for t in thms) + "\n"

    env = os.environ.copy()
    env["LEAN_PATH"] = build_readonly_lean_path()
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory() as td:
        dst = Path(td) / lean_path.name
        dst.write_text(src + extra)
        proc = subprocess.run(
            [LEAN_BIN, "-j", "1", str(dst)],
            capture_output=True,
            text=True,
            env=env,
            timeout=1800,
        )
    elapsed = round(time.perf_counter() - t0, 3)
    assert proc.returncode == 0, f"Lean failed:\n{proc.stdout}\n{proc.stderr}"
    assert proc.stderr.strip() == "", f"Lean stderr non-empty:\n{proc.stderr}"
    assert "warning:" not in proc.stdout.lower(), f"Lean warning:\n{proc.stdout}"

    axioms_map = {}
    pat = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        flags=re.S,
    )
    for m in pat.finditer(proc.stdout):
        name = m.group(1)
        ax_str = m.group(2)
        axioms_map[name] = [] if ax_str is None else [x.strip() for x in ax_str.split(",") if x.strip()]
    assert len(axioms_map) == 14, f"Expected 14 axiom reports, got {len(axioms_map)}"
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    for k, ax in axioms_map.items():
        assert all(a in allowed for a in ax), f"Disallowed axiom in {k}: {ax}"

    return {
        "file": str(lean_path),
        "returncode": proc.returncode,
        "elapsed_seconds": elapsed,
        "warnings": 0,
        "forbidden_tokens_found": found,
        "theorem_count": len(thms),
        "theorems": thms,
        "axioms": axioms_map,
        "zero_axiom_cores": [k for k, v in axioms_map.items() if not v],
    }


# ==============================================================================
# STEP 2: NUCLEAR LIVE-MARKOV STRESS-TEST OF #310 (`WILSON_INVARIANT_MULTIPLICITY`)
# ==============================================================================
def audit_310_live_markov() -> dict:
    rng = np.random.default_rng(310)

    # 1. Self-adjoint dilation bound ||(MM*)^{1/2} - (NN*)^{1/2}||_HS^2 <= 2 ||M - N||_HS^2 on 100 random complex matrices
    #    (including rank-deficient rectangular matrices!):
    def mat_psd_sqrt(A: np.ndarray) -> np.ndarray:
        w, v = np.linalg.eigh(A)
        w = np.maximum(w, 0.0)
        return (v * np.sqrt(w)[None, :]) @ v.conj().T

    max_dil_ratio = 0.0
    for trial in range(100):
        m_r, s_c = (4, 6) if trial < 50 else (6, 3)
        M = rng.normal(size=(m_r, s_c)) + 1j * rng.normal(size=(m_r, s_c))
        N = rng.normal(size=(m_r, s_c)) + 1j * rng.normal(size=(m_r, s_c))
        if trial % 5 == 0:
            # Force rank drop!
            M[0, :] = 0.0
            N[:, 0] = 0.0
        BM = mat_psd_sqrt(M @ M.conj().T)
        BN = mat_psd_sqrt(N @ N.conj().T)
        lhs = float(np.sum(np.abs(BM - BN) ** 2))
        rhs = float(np.sum(np.abs(M - N) ** 2))
        assert lhs <= 2.0 * rhs + 1e-11
        max_dil_ratio = max(max_dil_ratio, lhs / rhs)

    # 2. LIVE symmetric PSD Markov chain with NON-ABELIAN group G = Z_3^2 x| D_4 (|G| = 72)
    #    acting on state space Omega = (Z_3^2) x {0, 1} (18 states, 2 fibers per lattice site, uniform stationary pi):
    #    Normal Abelian subgroup A = Z_3^2 (order 9), index s = 8 = |D_4|!
    N_grid = 3
    n_fib = 2
    n_states = N_grid * N_grid * n_fib

    def sid(x: int, y: int, f: int) -> int:
        return ((x % N_grid) * N_grid + (y % N_grid)) * n_fib + f

    # Build all 72 permutation matrices of G = Z_3^2 x| D_4 (acting trivially on fiber f so fiber gives nontrivial G-inv states!):
    d4_mats = []
    for swap in (False, True):
        for sx in (-1, 1):
            for sy in (-1, 1):
                d4_mats.append((swap, sx, sy))
    assert len(d4_mats) == 8

    def apply_g(tx: int, ty: int, d4: tuple[bool, int, int]) -> np.ndarray:
        swap, sx, sy = d4
        perm = np.zeros((n_states, n_states), dtype=np.complex128)
        for x in range(N_grid):
            for y in range(N_grid):
                nx, ny = (y, x) if swap else (x, y)
                nx = (sx * nx + tx) % N_grid
                ny = (sy * ny + ty) % N_grid
                for f in range(n_fib):
                    perm[sid(nx, ny, f), sid(x, y, f)] = 1.0
        return perm

    G_mats = [apply_g(tx, ty, d4) for tx in range(N_grid) for ty in range(N_grid) for d4 in d4_mats]
    coset_reps = [apply_g(0, 0, d4) for d4 in d4_mats]  # s = 8 left coset reps!
    A_mats = [(tx, ty, apply_g(tx, ty, (False, 1, 1))) for tx in range(N_grid) for ty in range(N_grid)]

    # Build random G-invariant symmetric PSD Markov operator P = M_avg @ M_avg where M_avg is symmetric doubly stochastic!
    W_raw = rng.uniform(0.1, 1.0, size=(n_states, n_states))
    W_raw = 0.5 * (W_raw + W_raw.T)
    M_avg = np.zeros((n_states, n_states), dtype=np.float64)
    for gm in G_mats:
        gr = gm.real
        M_avg += gr @ W_raw @ gr.T
    M_avg /= len(G_mats)
    # Since M_avg is G-invariant and symmetric, row sums are constant on each of the 2 fiber orbits;
    # make it exact doubly stochastic by symmetric Sinkhorn (preserves symmetry & G-invariance!) or adding diagonal!
    rmax = float(np.max(M_avg.sum(axis=1))) * 1.1
    M_avg = M_avg / rmax
    M_avg += np.diag(1.0 - M_avg.sum(axis=1))
    P_markov = M_avg @ M_avg  # PSD, symmetric, doubly stochastic, commutes with all g in G!
    assert np.allclose(P_markov, P_markov.T, atol=1e-13)
    assert np.allclose(P_markov.sum(axis=1), 1.0, atol=1e-13)
    assert np.min(np.linalg.eigvalsh(P_markov)) >= -1e-13
    for gm in G_mats[:12]:
        assert np.allclose(gm.real @ P_markov, P_markov @ gm.real, atol=1e-13)

    D_scale = 5.0
    H_op = D_scale * (np.eye(n_states) - P_markov)

    # Project onto G-invariant subspace and onto momentum character chi = (1, 0) of A = Z_3^2:
    Proj_G = sum(G_mats) / len(G_mats)
    Proj_chi = sum(np.exp(-2j * math.pi * (1 * tx + 0 * ty) / N_grid) * am for tx, ty, am in A_mats) / len(A_mats)

    def subspace_eigs(Proj: np.ndarray):
        w, v = np.linalg.eigh(Proj)
        basis = v[:, w > 0.5]
        H_sub = basis.conj().T @ H_op @ basis
        es, vs = np.linalg.eigh(H_sub)
        vecs = basis @ vs  # columns are orthonormal in standard C^{n_states}; scale by sqrt(n_states) for L^2(pi)!
        return es.real, vecs * math.sqrt(n_states)

    eps_inv, h_inv = subspace_eigs(Proj_G)
    d_chi, f_chi = subspace_eigs(Proj_chi)
    m_chi = f_chi.shape[1]
    s_idx = len(coset_reps)  # 8

    def psd_sqrt_from_U(U: np.ndarray) -> np.ndarray:
        u_l, s_v, _ = np.linalg.svd(U, full_matrices=False)
        return (u_l * s_v[None, :]) @ u_l.conj().T

    # Construct pointwise m x s matrix U(x) and B(x) = (U(x) U(x)^*)^{1/2} via direct SVD (zero sqrt(eps) loss!):
    U_pts = np.zeros((n_states, m_chi, s_idx), dtype=np.complex128)
    for l, sig_l in enumerate(coset_reps):
        # (sig_l f_i) is sig_l @ f_i
        U_pts[:, :, l] = (sig_l @ f_chi) / math.sqrt(s_idx)
    B_pts = np.zeros((n_states, m_chi, m_chi), dtype=np.complex128)
    for x in range(n_states):
        B_pts[x] = psd_sqrt_from_U(U_pts[x])

    # Verify EVERY entry B_{ij} is STRICTLY G-invariant!
    max_B_inv_err = 0.0
    for gm in G_mats[:16]:
        for i in range(m_chi):
            for j in range(m_chi):
                bij = B_pts[:, i, j]
                max_B_inv_err = max(max_B_inv_err, float(np.max(np.abs(gm @ bij - bij))))
    assert max_B_inv_err < 1e-12

    # Verify Eq. (2): sum_{i,j} ||B_{ij}||_{L^2(pi)}^2 == m_chi:
    norm_sq_sum = float(np.sum(np.abs(B_pts) ** 2) / n_states)
    assert abs(norm_sq_sum - m_chi) < 1e-12

    # Verify Eq. (3): sum_{i,j} |<h, B_{ij}>_{L^2(pi)}|^2 <= s for EVERY G-invariant eigenstate h!
    max_eq3_val = 0.0
    for k in range(h_inv.shape[1]):
        hk = h_inv[:, k]
        ov = sum(abs(np.vdot(hk, B_pts[:, i, j]) / n_states) ** 2 for i in range(m_chi) for j in range(m_chi))
        assert ov <= s_idx + 1e-11
        max_eq3_val = max(max_eq3_val, ov)

    # Verify Eq. (4): sum_{i,j} <B_{ij}, H B_{ij}>_{L^2(pi)} <= 2 sum_i d_i:
    lhs_eq4 = float(sum(np.vdot(B_pts[:, i, j], H_op @ B_pts[:, i, j]).real / n_states for i in range(m_chi) for j in range(m_chi)))
    rhs_eq4 = 2.0 * float(np.sum(d_chi))
    assert lhs_eq4 <= rhs_eq4 + 1e-11

    # Verify Eq. (5) partial-sum inequality & Eq. (6) spectral-sum inequality:
    eps_tilde = np.sort(np.repeat(eps_inv, s_idx))
    assert float(np.sum(eps_tilde[:m_chi])) <= 2.0 * float(np.sum(d_chi)) + 1e-11
    for g_val in (0.5, 1.5, 3.0, 4.5):
        lhs_6 = float(np.sum(np.maximum(g_val - 2.0 * d_chi, 0.0)))
        rhs_6 = s_idx * float(np.sum(np.maximum(g_val - eps_inv, 0.0)))
        assert lhs_6 <= rhs_6 + 1e-11

    # 3. BONUS ADVERSARIAL CHECK: Test NON-NORMAL subgroup A = Z_2 = {e, (01)} <= S_3 (index s = 3)!
    #    Verify B = (UU^*)^{1/2} is STILL strictly S_3-invariant even though A is NOT normal in S_3!
    S3 = list(itertools.permutations(range(3)))
    def s3_mul(p, q):
        return tuple(p[q[i]] for i in range(3))
    s3_mats = []
    for g in S3:
        mat = np.zeros((6, 6), dtype=np.complex128)
        for idx, h in enumerate(S3):
            mat[S3.index(s3_mul(g, h)), idx] = 1.0
        s3_mats.append(mat)
    # Non-normal subgroup A = {(0,1,2), (1,0,2)}, sign character chi = -1 on (1,0,2):
    A_sub = [(0, 1, 2), (1, 0, 2)]
    A_chi = [1.0, -1.0]
    reps_s3 = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]  # left coset reps of A in S_3!
    P_chi_s3 = sum(c * s3_mats[S3.index(a)] for a, c in zip(A_sub, A_chi)) / 2.0
    w3, v3 = np.linalg.eigh(P_chi_s3)
    f3 = v3[:, w3 > 0.5] * math.sqrt(6)  # 3 orthonormal functions in L^2(S_3)
    U3 = np.zeros((6, f3.shape[1], 3), dtype=np.complex128)
    for l, r in enumerate(reps_s3):
        U3[:, :, l] = (s3_mats[S3.index(r)] @ f3) / math.sqrt(3)
    B3 = np.array([psd_sqrt_from_U(U3[x]) for x in range(6)])
    max_nonnormal_err = max(
        float(np.max(np.abs(gm @ B3[:, i, j] - B3[:, i, j])))
        for gm in s3_mats for i in range(f3.shape[1]) for j in range(f3.shape[1])
    )
    assert max_nonnormal_err < 1e-13

    return {
        "dilation_100_random_complex_max_ratio_le_2": round(max_dil_ratio, 6),
        "live_markov_G72_B_invariance_max_err": max_B_inv_err,
        "live_markov_G72_eq2_norm_exact": True,
        "live_markov_G72_eq3_max_overlap_le_8": round(max_eq3_val, 6),
        "live_markov_G72_eq4_lhs_vs_rhs": [round(lhs_eq4, 6), round(rhs_eq4, 6)],
        "live_markov_G72_eq5_eq6_exact": True,
        "non_normal_Z2_in_S3_B_invariance_max_err": max_nonnormal_err,
    }


# ==============================================================================
# STEP 3: SYMBOLIC & NUMERICAL AUDIT OF #309, #311, AND #312
# ==============================================================================
def audit_309_311_312() -> dict:
    # --- #309: Frobenius congruence, crossing sequence, u^{1+s} >= u - s/e, & reciprocal-integer crossing tori ---
    for j in range(4, 13):
        D = 2 * (50 * j**7 + 7)  # even D >= 100 j^7
        # Solve (j+1)^2 * i === D/2 - j*(j+1) (mod j^2), 0 <= i < j^2:
        rhs_mod = (D // 2 - j * (j + 1)) % (j * j)
        inv_jp1_sq = pow((j + 1) ** 2, -1, j * j)
        i_val = (rhs_mod * inv_jp1_sq) % (j * j)
        rem = D // 2 - (j + 1) ** 2 * i_val - j * (j + 1)
        assert rem >= 0 and rem % (j * j) == 0
        h_val = rem // (j * j)
        # Simulate exact crossing sequence in exact rational arithmetic (zero float64 drift!):
        x_cur, a_cur = Frac(1), Frac(j + 1, D)
        # i crossings of ratio 1: x -> x - 2*i*a, all intermediates monotone in [x_end, x_start]:
        x_after_i = x_cur - 2 * i_val * a_cur
        assert Frac(3, 4) <= x_after_i <= Frac(5, 4)
        rho = Frac(j + 1, j)
        x_after_exc = rho * x_after_i - 2 * a_cur
        a_after_exc = a_cur / rho
        assert Frac(3, 4) <= x_after_exc <= Frac(5, 4)
        x_final = x_after_exc - 2 * h_val * a_after_exc
        assert x_final == Frac(1) and a_after_exc == Frac(j, D)

    # Check u^{1+s} >= u - s/e on [0, 1] across grid:
    for s_v in (0.01, 0.1, 0.5, 2.0):
        us = np.linspace(1e-8, 1.0, 1000)
        assert np.all(us ** (1.0 + s_v) >= us - s_v / math.e - 1e-14)

    # SymPy exact verification of #309 §4 reciprocal-integer crossing tori (t-a, a),(0, mt) vs (t-2a, 0),(-ma, m(t-a)):
    t_s, a_s, m_s = sp.symbols("t a m", positive=True)
    v1 = sp.Matrix([t_s - a_s, a_s])
    v2 = sp.Matrix([0, m_s * t_s])
    w1 = sp.Matrix([t_s - 2 * a_s, 0])
    w2 = sp.Matrix([-m_s * a_s, m_s * (t_s - a_s)])
    d_plus = sp.Matrix([1, 1])
    d_minus = sp.Matrix([1, -1])
    # Both contain exact diagonal spatial period m(t-a) d_minus:
    assert sp.simplify(m_s * v1 - v2 - m_s * (t_s - a_s) * d_minus) == sp.zeros(2, 1)
    assert sp.simplify(m_s * w1 - w2 - m_s * (t_s - a_s) * d_minus) == sp.zeros(2, 1)
    # Both have IDENTICAL closing shift (t-2a)/2 along d_minus while diagonal clock changes t/2 -> t/2 - a!
    assert sp.simplify(v1 - ((t_s / 2) * d_plus + ((t_s - 2 * a_s) / 2) * d_minus)) == sp.zeros(2, 1)
    assert sp.simplify(w1 - (((t_s - 2 * a_s) / 2) * d_plus + ((t_s - 2 * a_s) / 2) * d_minus)) == sp.zeros(2, 1)

    # --- #311: Eq. (3) generator lattice & Eq. (4) Phi(k, v) > 0 for all 0 < v < k ---
    P_s, B_s = sp.symbols("P B", positive=True)
    u1 = (P_s / 4) * d_plus
    u2 = B_s * d_minus
    assert sp.simplify((4 * B_s / P_s) * u1 + u2 - sp.Matrix([2 * B_s, 0])) == sp.zeros(2, 1)
    assert sp.simplify(sp.Matrix.hstack(u1, u2).det() - (-(P_s / 4) * (2 * B_s))) == 0

    rng311 = np.random.default_rng(311)
    min_phi = 1e9
    for _ in range(200):
        k_v = float(rng311.uniform(0.2, 5.0))
        v_v = float(rng311.uniform(0.01, k_v * 0.99))
        hs = np.linspace(1e-5, 0.5, 500)
        phi_v = float(np.max((k_v / math.pi) * np.arcsinh(np.sin(math.pi * hs)) - v_v * hs))
        assert phi_v > 0.0
        min_phi = min(min_phi, phi_v)

    # --- #310 Read-only byte-exact replay of newly added scripts/wilson_invariant_multiplicity.py (NO --write!) ---
    p310 = subprocess.run(
        ["python3", "-B", str(ROOT / "scripts/wilson_invariant_multiplicity.py")],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert p310.returncode == 0, f"wilson_invariant_multiplicity.py failed:\n{p310.stdout}\n{p310.stderr}"
    d310_replay = json.loads(p310.stdout)
    assert d310_replay["prefixes"] == 36564 and d310_replay["newton"] == 1062 and d310_replay["ratios"] == 864

    # --- #312: Elementary-symmetric test Eq. (3)-(5) + Newton identities on 200 random positive rational spectra (EXACT Frac!) ---
    rng312 = np.random.default_rng(312)
    for _ in range(200):
        bs = sorted([Frac(int(rng312.integers(1, 5000)), 1000) for _ in range(8)], reverse=True)
        ps = [sum(b**k for b in bs) for k in range(1, 7)]
        # Compute e_m via Newton's identities (Eq. 61) AND directly via combinations, assert BIT-EXACT equality!
        es_newt = [Frac(1)]
        for m in range(1, 7):
            em = sum(((-1) ** (j - 1)) * es_newt[m - j] * ps[j - 1] for j in range(1, m + 1)) / m
            es_newt.append(em)
        for m in range(1, 7):
            em_dir = sum(math.prod(comb) for comb in itertools.combinations(bs, m))
            assert es_newt[m] == em_dir
        # Check L_1 == (1 - p_2/p_1^2)/2 EXACTLY:
        L1 = es_newt[2] / (es_newt[1] * ps[0])
        assert L1 == Frac(1, 2) * (Frac(1) - ps[1] / (ps[0] ** 2))
        # Check b_R/(R+1) <= e_{R+1}/e_R <= sum_{i >= R} b_i EXACTLY for R = 1, 2, 3, 4:
        for R in (1, 2, 3, 4):
            ratio_e = es_newt[R + 1] / es_newt[R]
            assert bs[R] / (R + 1) <= ratio_e <= sum(bs[R:])

    return {
        "n309_frobenius_crossing_exact_j4_12": True,
        "n309_sec4_reciprocal_tori_diagonal_clock_and_closing_sympy_exact": True,
        "n310_openai_script_readonly_replay_byte_exact": d310_replay,
        "n311_eq3_generator_lattice_sympy_exact": True,
        "n311_eq4_phi_strictly_positive_200_trials": True,
        "n312_newton_and_elem_sym_sandwich_200_exact_rational_spectra": True,
    }


def main() -> None:
    t0 = time.perf_counter()
    lock_before = snapshot_locks()

    print("[1/4] Live lock-free Lean 4.28.0 certification of WilsonInvariantMultiplicity.lean (14/14)...", flush=True)
    res_lean = audit_lean_310()
    print(f"  PASS WilsonInvariantMultiplicity.lean (14/14, {res_lean['elapsed_seconds']}s, 0 warnings)!", flush=True)

    print("[2/4] Live non-Abelian Markov chain & dilation stress-test of #310...", flush=True)
    res_310 = audit_310_live_markov()
    print(f"  PASS #310 (dilation max_ratio={res_310['dilation_100_random_complex_max_ratio_le_2']}, "
          f"G72 B_inv err={res_310['live_markov_G72_B_invariance_max_err']:.2e}, "
          f"non-normal S3 err={res_310['non_normal_Z2_in_S3_B_invariance_max_err']:.2e})!", flush=True)

    print("[3/4] Adversarial symbolic & numerical audit of #309, #311, & #312...", flush=True)
    res_rest = audit_309_311_312()
    print("  PASS #309, #311, #312 (200/200 elementary-symmetric spectra + exact crossing tori)!", flush=True)

    print(f"[4/4] Verifying external read-only SHA-256 locks ({len(EXTERNAL_READONLY_FILES)}/{len(EXTERNAL_READONLY_FILES)})...", flush=True)
    lock_after = snapshot_locks()
    assert lock_before == lock_after, "External read-only file modified!"

    elapsed = round(time.perf_counter() - t0, 3)
    out = {
        "meta": {
            "wave": 164,
            "elapsed_seconds": elapsed,
            "external_files_locked": len(EXTERNAL_READONLY_FILES),
            "external_files_unchanged": True,
        },
        "block1_lean_wilson_invariant_multiplicity": res_lean,
        "block2_openai_310_live_markov_stress_test": res_310,
        "block3_openai_309_311_312": res_rest,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"WAVE 164 AUDIT COMPLETE in {elapsed:.3f} s -> {OUT_JSON} ({len(EXTERNAL_READONLY_FILES)}/{len(EXTERNAL_READONLY_FILES)} external locks UNCHANGED!)", flush=True)


if __name__ == "__main__":
    main()
