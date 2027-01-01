#!/usr/bin/env python3
"""
Wave 175 Nuclear Adversarial Red-Team Verifier:
  - OpenAI #336-#342 (7 notes):
      #336 WILSON_PRESSURE_GROWTH.md
      #337 WILSON_PRESSURE_PROGRAM.md
      #338 WILSON_ENDPOINT_RECOVERY.md
      #339 WILSON_UNPINNED_RATIO.md
      #340 WILSON_LOCAL_FLOW_GAP.md
      #341 WILSON_PERIODIC_HEAT_BATH.md
      #342 WILSON_ONE_SIDED_RETURN.md
  - Fresh-source lock-free Lean 4.28.0 (+33 theorems -> 4,905 on-disk / 4,936 cleared):
      UnifiedTheory/Audit/WilsonPressureProgram.lean (16 theorems)
      UnifiedTheory/Audit/WilsonJointHeatGap.lean    (17 theorems)
  - Read-only replays of all 4 root scripts (ZERO --write, ZERO root mutations):
      scripts/wilson_pressure_program.py
      scripts/wilson_pressure_growth.py
      scripts/wilson_endpoint_recovery.py (default AND --replay)
      scripts/wilson_joint_heat_gap.py
  - Independent SymPy, 265-bit FLINT Arb, and numerical adversarial stress-tests
    of every non-trivial theorem, inequality, and edge case in #336-#342.

STRICT WORKSPACE ISOLATION:
  Writes ONLY inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/
  (plus ephemeral mktemp -d). Locks (mtime_ns, size, sha256) on all 24 external files.
"""

import concurrent.futures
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
OUT_DIR = ROOT / "mass_gap_swarm_20261221" / "route_e_redteam"
OUT_JSON = OUT_DIR / "audit_wave175.json"
LEAN_BIN = Path("/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean")

EXTERNAL_FILES = [
    ROOT / "WILSON_PRESSURE_GROWTH.md",
    ROOT / "WILSON_PRESSURE_PROGRAM.md",
    ROOT / "WILSON_ENDPOINT_RECOVERY.md",
    ROOT / "WILSON_UNPINNED_RATIO.md",
    ROOT / "WILSON_LOCAL_FLOW_GAP.md",
    ROOT / "WILSON_PERIODIC_HEAT_BATH.md",
    ROOT / "WILSON_ONE_SIDED_RETURN.md",
    ROOT / "scripts/wilson_swarm_bridge.py",
    ROOT / "scripts/wilson_pressure_growth.py",
    ROOT / "scripts/wilson_pressure_program.py",
    ROOT / "scripts/wilson_endpoint_recovery.py",
    ROOT / "scripts/wilson_joint_heat_gap.py",
    ROOT / "data/wilson_pressure_growth.json",
    ROOT / "data/wilson_pressure_program.json",
    ROOT / "data/wilson_pressure_dual_1050000.json",
    ROOT / "data/wilson_pressure_dual_1043000.json",
    ROOT / "data/wilson_pressure_dual_1020000.json",
    ROOT / "data/wilson_pressure_dual_923402.json",
    ROOT / "data/wilson_endpoint_recovery.json",
    ROOT / "data/wilson_joint_heat_gap.json",
    ROOT / "UnifiedTheory/Audit/WilsonPressureProgram.lean",
    ROOT / "scripts/CheckWilsonPressureProgram.lean",
    ROOT / "UnifiedTheory/Audit/WilsonJointHeatGap.lean",
    ROOT / "scripts/CheckWilsonJointHeatGap.lean",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def file_fingerprint(p: Path) -> dict:
    st = p.stat()
    h = hashlib.sha256(p.read_bytes()).hexdigest()
    return {"mtime_ns": st.st_mtime_ns, "size": st.st_size, "sha256": h}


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
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def scan_forbidden_lean_tokens(src: str) -> list:
    clean = strip_lean_comments(src)
    patterns = [
        r"\bsorry\b",
        r"\badmit\b",
        r"\baxiom\b",
        r"\bunsafe\b",
        r"\bimplemented_by\b",
        r"\bextern\b",
        r"\bnative_decide\b",
        r"\blcProof\b",
        r"\bCSimp\b",
    ]
    hits = []
    for pat in patterns:
        for m in re.finditer(pat, clean):
            hits.append((pat, m.group(0)))
    return hits


def get_mathlib_only_lean_path() -> str:
    r = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=True,
    )
    parts = [p for p in r.stdout.strip().split(":") if p]
    root_build = str((ROOT / ".lake" / "build" / "lib" / "lean").resolve())
    filtered = []
    excluded = []
    for p in parts:
        rp = str(Path(p).resolve())
        if rp == root_build or rp.startswith(root_build + os.sep):
            excluded.append(p)
        else:
            filtered.append(p)
    assert len(excluded) >= 1, f"Expected to exclude root UnifiedTheory .olean dir ({root_build})"
    return ":".join(filtered)


def check_lean_module(mod_name: str, expected_count: int, mathlib_lean_path: str) -> dict:
    src_mod = ROOT / "UnifiedTheory" / "Audit" / f"{mod_name}.lean"
    src_chk = ROOT / "scripts" / f"Check{mod_name}.lean"
    mod_text = src_mod.read_text()
    chk_text = src_chk.read_text()

    hits_mod = scan_forbidden_lean_tokens(mod_text)
    hits_chk = scan_forbidden_lean_tokens(chk_text)
    assert len(hits_mod) == 0, f"Forbidden Lean tokens in {mod_name}: {hits_mod}"
    assert len(hits_chk) == 0, f"Forbidden Lean tokens in Check{mod_name}: {hits_chk}"

    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix=f"wave175_{mod_name}_") as td_str:
        td = Path(td_str)
        dst_mod = td / "UnifiedTheory" / "Audit" / f"{mod_name}.lean"
        dst_olean = td / "UnifiedTheory" / "Audit" / f"{mod_name}.olean"
        dst_chk = td / f"Check{mod_name}.lean"
        dst_mod.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_mod, dst_mod)
        shutil.copy2(src_chk, dst_chk)

        env = os.environ.copy()
        env["LEAN_PATH"] = f"{td}:{mathlib_lean_path}"

        r1 = subprocess.run(
            [str(LEAN_BIN), "-j", "1", "-R", str(td), "-o", str(dst_olean), str(dst_mod)],
            env=env,
            capture_output=True,
            text=True,
        )
        assert r1.returncode == 0, f"Lean compile failed for {mod_name}:\nSTDOUT:\n{r1.stdout}\nSTDERR:\n{r1.stderr}"
        assert r1.stderr.strip() == "", f"Non-empty stderr on {mod_name}: {r1.stderr}"
        assert "warning:" not in r1.stdout.lower(), f"Warning in {mod_name}: {r1.stdout}"

        r2 = subprocess.run(
            [str(LEAN_BIN), "-j", "1", "-R", str(td), str(dst_chk)],
            env=env,
            capture_output=True,
            text=True,
        )
        assert r2.returncode == 0, f"Lean check failed for Check{mod_name}:\nSTDOUT:\n{r2.stdout}\nSTDERR:\n{r2.stderr}"
        assert r2.stderr.strip() == "", f"Non-empty stderr on Check{mod_name}: {r2.stderr}"
        assert "warning:" not in r2.stdout.lower(), f"Warning in Check{mod_name}: {r2.stdout}"

    elapsed = time.perf_counter() - t0
    text = r2.stdout
    pat = re.compile(
        r"'([^']+)'\s+(?:(does not depend on any axioms)|depends on axioms:\s*\[([^\]]*)\])",
        re.S,
    )
    axioms_map = {}
    pos = 0
    for m in pat.finditer(text):
        gap = text[pos:m.start()].strip()
        assert gap == "", f"Unexpected output chunk from Check{mod_name}: {gap!r}"
        pos = m.end()
        thm = m.group(1)
        if m.group(2):
            axioms_map[thm] = []
        else:
            axs = [a.strip() for a in m.group(3).split(",") if a.strip()]
            for a in axs:
                assert a in ALLOWED_AXIOMS, f"Disallowed axiom {a} in {thm}"
            axioms_map[thm] = axs
    tail = text[pos:].strip()
    assert tail == "", f"Unexpected trailing output from Check{mod_name}: {tail!r}"

    assert len(axioms_map) == expected_count, (
        f"Expected {expected_count} axioms lines for {mod_name}, got {len(axioms_map)}"
    )
    zero_axiom = [k for k, v in axioms_map.items() if len(v) == 0]
    return {
        "module": mod_name,
        "theorem_count": len(axioms_map),
        "zero_axiom_theorems": zero_axiom,
        "forbidden_token_hits": 0,
        "warnings": 0,
        "elapsed_s": round(elapsed, 3),
        "axioms_by_theorem": axioms_map,
    }


def run_readonly_script(cmd: list, label: str) -> dict:
    assert "--write" not in cmd, "FORBIDDEN --write flag!"
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["OMP_NUM_THREADS"] = "1"
    env["VECLIB_MAXIMUM_THREADS"] = "1"
    t0 = time.perf_counter()
    r = subprocess.run(cmd, cwd=str(ROOT), env=env, capture_output=True, text=True)
    elapsed = time.perf_counter() - t0
    assert r.returncode == 0, f"Replay {label} failed (rc={r.returncode}):\nSTDOUT:\n{r.stdout}\nSTDERR:\n{r.stderr}"
    assert r.stderr.strip() == "", f"Unexpected stderr in {label}: {r.stderr}"
    return {
        "label": label,
        "cmd": cmd,
        "returncode": r.returncode,
        "elapsed_s": round(elapsed, 3),
        "stdout_lines": [ln for ln in r.stdout.splitlines() if ln.strip()],
    }


# ---------------------------------------------------------------------------
# BLOCK 3A: #336 & #337 (WILSON_PRESSURE_PROGRAM & WILSON_PRESSURE_GROWTH)
# ---------------------------------------------------------------------------
def audit_336_337() -> dict:
    # 1. SymPy symbolic verification of #337 §2 identities
    x, r_sym, C, v = sp.symbols("x r C v", real=True)
    L = sp.log(1 + sp.exp(x))
    Lp = sp.diff(L, x)
    B = L / Lp
    Bp = sp.simplify(sp.diff(B, x))
    expected_Bp = 1 - sp.exp(-x) * L
    assert sp.simplify(Bp - expected_Bp) == 0, f"B'(x) mismatch: {Bp}"
    Bpp = sp.simplify(sp.diff(Bp, x))
    expected_Bpp = sp.exp(-x) * (L - Lp)
    assert sp.simplify(Bpp - expected_Bpp) == 0, f"B''(x) mismatch: {Bpp}"

    # Verify tangent slope b and intercept h at d = log(1 + C v^2) / log(1 + C)
    # df/dd = L'((x+r)/2) / (2 L'(r)) where e^x = C, e^r = C v^2 -> e^((x+r)/2) = C v
    # L'(u) = e^u / (1 + e^u)
    Lp_mid = (C * v) / (1 + C * v)
    Lp_r = (C * v**2) / (1 + C * v**2)
    b_calc = sp.simplify(Lp_mid / (2 * Lp_r))
    b_note = (1 + C * v**2) / (2 * v * (1 + C * v))
    assert sp.simplify(b_calc - b_note) == 0, f"Tangent slope b mismatch: {b_calc} vs {b_note}"

    # Verify d/dr [log(L'((x+r)/2) / (2 L'(r)))] = 1/2 (1 - L'((x+r)/2)) - (1 - L'(r))
    Lp_x_mid = sp.exp((x + r_sym) / 2) / (1 + sp.exp((x + r_sym) / 2))
    Lp_r_sym = sp.exp(r_sym) / (1 + sp.exp(r_sym))
    log_deriv = sp.simplify(sp.diff(sp.log(Lp_x_mid / (2 * Lp_r_sym)), r_sym))
    expected_log_deriv = sp.Rational(1, 2) * (1 - Lp_x_mid) - (1 - Lp_r_sym)
    assert sp.simplify(log_deriv - expected_log_deriv) == 0, "Log-derivative mismatch"

    # 2. 265-bit Arb verification of #337 §4 absolute variable bound < 0.01
    ctx.prec = 265
    log2 = arb(2).log()
    downward = arb(4) * log2 * sum(arb(1) / arb(i) ** 4 for i in range(6, 16)) + log2 / arb(16 * 216)
    upward = (arb(1050000) / arb(10**8)).log1p() / arb(4 * 216)
    assert downward < arb(1) / arb(100), f"Downward bound >= 0.01: {downward}"
    assert upward < arb(1) / arb(100), f"Upward bound >= 0.01: {upward}"

    # 3. Direct domain & premise audit of ALL 4 witness JSON files
    expected_counts = {1050000: 1166, 1043000: 1155, 1020000: 1187, 923402: 1134}
    witness_checks = {}
    for units, exp_n in expected_counts.items():
        w = json.loads((ROOT / "data" / f"wilson_pressure_dual_{units}.json").read_text())
        assert len(w["rows"]) == exp_n, f"Multiplier count mismatch for {units}: {len(w['rows'])} != {exp_n}"
        assert w["n"] == 16 and w["t"] == 9
        # Check paths: clocks[k] = a <= k-1 for every k=6..16
        for k, (a, s) in enumerate(w["paths"], 6):
            assert 4 <= a < k, f"Path clock violation for {units}, k={k}: a={a}"
            if s == 0:
                assert a == 4
            else:
                assert 6 <= s < k
        # Check EVERY variable generated by every row
        vars_seen = set()
        for m, kind, b1, b2, b3, *args in w["rows"]:
            assert m > 0
            c = (b1, b2, b3)
            assert 4 <= b1 <= b2 <= b3 <= 16 and b2 >= 6
            thermal = kind not in ("m", "v")
            if thermal:
                assert b1 >= 6
                vars_seen.add(c + (999,))
            if kind == "b":
                js = [4]
            elif kind == "p":
                js = [16]
            elif kind == "m":
                i = args[0]
                assert 6 <= i < 16
                js = [i, i + 1]
            elif kind == "v":
                i = args[0]
                assert (6 if b1 < 6 else 4) <= i <= 14
                js = [i, i + 1, i + 2]
            elif kind == "s":
                i = args[0]
                js = [i, i + 1]
            elif kind == "g":
                i, step = args[0], args[1]
                js = [i, i + step, i + 2 * step]
            else:
                raise AssertionError(f"Unknown row kind {kind}")
            for j in js:
                vars_seen.add(tuple(sorted((*c, j))))
        for tup in vars_seen:
            n_inf = sum(1 for val in tup if val == 999)
            assert n_inf <= 1, f"Two inf slots in {tup}"
            if n_inf == 1:
                finites = [val for val in tup if val != 999]
                assert all(6 <= val <= 16 for val in finites), f"Inf-variable with slot <6 or >16: {tup}"
            else:
                assert all(4 <= val <= 16 for val in tup), f"Finite variable out of [4,16]: {tup}"
                n_lt6 = sum(1 for val in tup if val < 6)
                assert n_lt6 <= 1, f"Finite variable with >=2 slots <6: {tup}"
        witness_checks[str(units)] = {
            "rows": len(w["rows"]),
            "distinct_variables": len(vars_seen),
            "all_domain_invariants_ok": True,
        }

    # 4. 500-trial random probability-list stress-test of #337 §3 5-line binary comparison proof
    rng = np.random.default_rng(175337)
    max_above_violation = 0.0
    max_below_violation = 0.0
    min_p1_minus_q = 1e9
    valid_trials = 0
    while valid_trials < 500:
        m_atoms = int(rng.integers(3, 12))
        p_lead = float(rng.uniform(0.55, 0.995))
        rem = rng.dirichlet(np.ones(m_atoms - 1)) * (1.0 - p_lead)
        p = np.concatenate([[p_lead], rem])
        v_ord = float(rng.uniform(1.2, 3.0))
        S_v = float(np.sum(p ** v_ord))
        # Premise of #337 §3: state H_v <= h_v(a z) with z > 0 => S_v = e^{-H_v} > 2^{1-v}
        if S_v <= 2.0 ** (1.0 - v_ord) + 1e-8:
            continue
        valid_trials += 1
        # Solve q^v + (1-q)^v = S_v for q in (0.5, 1.0) by bisection
        lo, hi = 0.5, 1.0
        for _ in range(70):
            mid = 0.5 * (lo + hi)
            if mid ** v_ord + (1.0 - mid) ** v_ord < S_v:
                lo = mid
            else:
                hi = mid
        q = 0.5 * (lo + hi)
        assert abs(q ** v_ord + (1.0 - q) ** v_ord - S_v) < 1e-13
        min_p1_minus_q = min(min_p1_minus_q, p_lead - q)
        assert p_lead >= q - 1e-12
        # w > v: H_w <= h_w(xi) <=> sum p^w >= q^w + (1-q)^w
        w_hi = v_ord + float(rng.uniform(0.1, 2.5))
        diff_hi = (q ** w_hi + (1.0 - q) ** w_hi) - float(np.sum(p ** w_hi))
        max_above_violation = max(max_above_violation, diff_hi)
        assert diff_hi <= 1e-13
        # 1 < w < v: H_w >= h_w(xi) <=> sum p^w <= q^w + (1-q)^w
        w_lo = float(rng.uniform(1.05, v_ord - 0.05))
        diff_lo = float(np.sum(p ** w_lo)) - (q ** w_lo + (1.0 - q) ** w_lo)
        max_below_violation = max(max_below_violation, diff_lo)
        assert diff_lo <= 1e-13

    return {
        "sympy_B_derivs_and_tangent_exact": True,
        "downward_bound_265bit_upper": float(downward.upper()),
        "upward_bound_265bit_upper": float(upward.upper()),
        "witness_domain_checks": witness_checks,
        "binary_comparison_500_trials": {
            "min_p1_minus_q": min_p1_minus_q,
            "max_above_violation": max_above_violation,
            "max_below_violation": max_below_violation,
        },
    }


# ---------------------------------------------------------------------------
# BLOCK 3B: #338 (WILSON_ENDPOINT_RECOVERY)
# ---------------------------------------------------------------------------
def audit_338() -> dict:
    # Exact rational surplus
    A_rat = sp.Rational(103, 10000)
    B_rat = sp.Rational(1043, 100000)
    R_rat = sp.Rational(1036262, 100000000)
    surplus = sp.simplify(A_rat * B_rat - R_rat ** 2)
    expected = sp.Rational(112766839, 2500000000000000)
    assert surplus == expected and surplus > 0, f"Surplus mismatch: {surplus}"

    # 200-trial codimension-1 interlacing stress-test:
    # For PSD Q with top eig 1, ANY unit vector v (NOT necessarily top eigenvector),
    # P = I - v v^T satisfies ||P Q^2 P||_HS^2 >= Tr(Q^4) - 1 = U_4.
    rng = np.random.default_rng(175338)
    min_interlacing_gap = 1e9
    for _ in range(200):
        dim = int(rng.integers(3, 12))
        eigs = np.concatenate([[1.0], rng.uniform(0.0, 0.98, size=dim - 1)])
        G = rng.standard_normal((dim, dim))
        U, _ = np.linalg.qr(G)
        Q = U @ np.diag(eigs) @ U.T
        Q2 = Q @ Q
        U4 = float(np.sum(eigs[1:] ** 4))
        v = rng.standard_normal(dim)
        v /= np.linalg.norm(v)
        P = np.eye(dim) - np.outer(v, v)
        C2 = P @ Q2 @ P
        hs2 = float(np.sum(C2 * C2))
        min_interlacing_gap = min(min_interlacing_gap, hs2 - U4)
        assert hs2 >= U4 - 1e-12
    return {
        "exact_rational_surplus": str(surplus),
        "interlacing_200_trials_min_gap": min_interlacing_gap,
    }


# ---------------------------------------------------------------------------
# BLOCK 3C: #339 (WILSON_UNPINNED_RATIO)
# ---------------------------------------------------------------------------
def audit_339() -> dict:
    rng = np.random.default_rng(175339)

    # 1. 100-trial non-symmetric, non-PSD positive kernel test of Eq. (1)
    max_err_step1 = -1e9
    max_err_step2 = -1e9
    max_err_step3 = -1e9
    for _ in range(100):
        n = int(rng.integers(4, 9))
        # Deliberately strongly non-symmetric positive kernel
        K = np.exp(rng.uniform(-2.5, 2.5, size=(n, n)))
        # Ensure non-symmetric
        K[0, 1] *= 3.7
        K[1, 0] *= 0.21
        dx = 1.0 / n
        Z2 = float(np.sum(K * K.T)) * (dx ** 2)
        K2 = K @ K * dx
        Z4 = float(np.sum(K2 * K2.T)) * (dx ** 2)
        w = (K * K.T) / (Z2 / (dx ** 2))  # discrete probability matrix sum(w) = 1
        assert abs(float(np.sum(w)) - 1.0) < 1e-12
        M = np.sqrt(w)
        # Operator norm of M on L^2(dx) equals spectral norm of M with discrete sum=1 scaling!
        # Check: <sqrt(a), M sqrt(b)>_{dx} = sum_{x,y} sqrt(a_x dx) sqrt(w_{xy}) sqrt(b_y dx)
        # where w_{xy} = w(x,y) dx^2. So discrete matrix M_{xy} = sqrt(w_{xy}) has exact ||M||_{2->2}!
        op_norm = float(np.linalg.norm(M, 2))
        tr_M4 = float(np.trace(M @ M @ M @ M))
        lhs = math.log((Z2 ** 2) / Z4)
        mid1 = -math.log(tr_M4)
        mid2 = -4.0 * math.log(op_norm)
        # Random product distribution a x b
        a = rng.dirichlet(np.ones(n))
        b = rng.dirichlet(np.ones(n))
        ab = np.outer(a, b)
        D_half = -2.0 * math.log(float(np.sum(np.sqrt(ab * w))))
        D_kl = float(np.sum(ab * np.log(ab / w)))
        assert lhs <= mid1 + 1e-12
        assert mid1 <= mid2 + 1e-12
        assert mid2 <= 2.0 * D_half + 1e-12
        assert 2.0 * D_half <= 2.0 * D_kl + 1e-12
        max_err_step1 = max(max_err_step1, lhs - mid2)
        max_err_step2 = max(max_err_step2, mid2 - 2.0 * D_half)
        max_err_step3 = max(max_err_step3, 2.0 * D_half - 2.0 * D_kl)

    # Check rank-2 sharpness example: eigenvalues 1, eps
    sharpness = {}
    for eps in [1e-1, 1e-2, 1e-3, 1e-4]:
        # K = [[(1+eps)/2, (1-eps)/2], [(1-eps)/2, (1+eps)/2]] * 2 on dx=1/2 -> Z2 = 1+eps^2, Z4 = 1+eps^4
        Z2_s = 1.0 + eps ** 2
        Z4_s = 1.0 + eps ** 4
        lhs_s = math.log(Z2_s ** 2 / Z4_s)
        # M = sqrt(w) where w_{ij} = K_{ij}^2 / (4 Z2)
        a_val = 0.5 * (1.0 + eps)
        b_val = 0.5 * (1.0 - eps)
        # Wait: w = K^2 / (4 Z2) -> M_{00} = M_{11} = a_val / sqrt(4 Z2), M_{01} = M_{10} = b_val / sqrt(4 Z2)
        # Top eigenvalue of M is (a_val + b_val) / (2 sqrt(Z2)) = 1 / (2 sqrt(Z2))?
        # Wait: K_{00} = (1+eps), K_{01} = (1-eps) with dx = 1/2 -> sum_{x,y} K_{xy}^2 / 4 = ((1+eps)^2 + (1-eps)^2)/2 = 1+eps^2 = Z2!
        # Then w_{xy} = K_{xy}^2 / (4 Z2), so M_{xy} = K_{xy} / (2 sqrt(Z2)), row sum = 2 / (2 sqrt(Z2)) = 1/sqrt(Z2)!
        op_s = 1.0 / math.sqrt(Z2_s)
        rhs_s = -4.0 * math.log(op_s)
        sharpness[f"eps={eps}"] = {"lhs": lhs_s, "rhs": rhs_s, "ratio": lhs_s / rhs_s}
    assert abs(sharpness["eps=0.0001"]["ratio"] - 1.0) < 1e-7

    # 2. 100-trial Chebyshev operator-norm bound stress-test (§4)
    # || 1/2 (e^{gamma T} A e^{-gamma T} + e^{-gamma T} A e^{gamma T}) - A ||_op <= M (cosh(r gamma) - 1)
    max_cheb_ratio = 0.0
    for _ in range(100):
        n = int(rng.integers(6, 14))
        r_band = int(rng.integers(1, 5))
        gamma = float(rng.choice([0.1, 0.3, 0.7]))
        # Random complex Hermitian r-banded matrix A with zero diagonal (and also test nonzero diagonal!)
        R_mat = rng.standard_normal((n, n)) + 1j * rng.standard_normal((n, n))
        A_mat = 0.5 * (R_mat + R_mat.conj().T)
        for i in range(n):
            for j in range(n):
                if abs(i - j) > r_band:
                    A_mat[i, j] = 0.0
        M_norm = float(np.linalg.norm(A_mat, 2))
        t_idx = np.arange(n, dtype=float)
        # Symmetrized conjugation multiplies entry (i,j) by cosh(gamma * (i - j))
        cosh_diff = np.cosh(gamma * (t_idx[:, None] - t_idx[None, :]))
        diff_op = (cosh_diff - 1.0) * A_mat
        op_err = float(np.linalg.norm(diff_op, 2))
        bound = M_norm * (math.cosh(r_band * gamma) - 1.0)
        ratio = op_err / bound if bound > 0 else 0.0
        max_cheb_ratio = max(max_cheb_ratio, ratio)
        assert op_err <= bound + 1e-11, f"Chebyshev op-norm bound violated: {op_err} > {bound}"

    # SymPy verification of Chebyshev identity & mixed-sign formula
    g = sp.symbols("g", real=True)
    for r_k in range(1, 5):
        assert sp.simplify(sp.chebyshevt(r_k, sp.cosh(g)) - sp.cosh(r_k * g)) == 0

    return {
        "non_sym_kernel_100_trials": {
            "max_lhs_minus_4logM": max_err_step1,
            "max_4logM_minus_2Dhalf": max_err_step2,
            "max_2Dhalf_minus_2Dkl": max_err_step3,
        },
        "rank2_sharpness": sharpness,
        "chebyshev_op_norm_100_trials_max_ratio": max_cheb_ratio,
    }


# ---------------------------------------------------------------------------
# BLOCK 3D: #340 (WILSON_LOCAL_FLOW_GAP)
# ---------------------------------------------------------------------------
def audit_340() -> dict:
    s, t, M, lam, theta, R, d0, p = sp.symbols("s t M lam theta R d0 p", positive=True)

    # Eq. (4) integral: int_0^t 4 d0^2 M^2 e^{2 M s - 2 theta R} ds = 2 d0^2 M (e^{2 M t} - 1) e^{-2 theta R}
    I_u2 = sp.integrate(4 * d0**2 * M**2 * sp.exp(2 * M * s - 2 * theta * R), (s, 0, t))
    expected_I = 2 * d0**2 * M * (sp.exp(2 * M * t) - 1) * sp.exp(-2 * theta * R)
    assert sp.simplify(I_u2 - expected_I) == 0

    # Hypercontractivity q(s) = 1 + (p - 1) e^{2 lam s}: q'(s) = 2 lam (q - 1)
    q = 1 + (p - 1) * sp.exp(2 * lam * s)
    assert sp.simplify(sp.diff(q, s) - 2 * lam * (q - 1)) == 0

    # Eq. (6) -> Eq. (2) at p = 2, t = theta R / (M + lam):
    # 2/q = 2 / (1 + e^{2 lam t}) <= 2 e^{-2 lam t}, and 2 M t - 2 theta R = -2 lam t
    t_opt = theta * R / (M + lam)
    exp1 = sp.simplify(2 * M * t_opt - 2 * theta * R)
    exp2 = sp.simplify(-2 * lam * t_opt)
    assert sp.simplify(exp1 - exp2) == 0
    assert sp.simplify(exp2 + 2 * lam * theta * R / (M + lam)) == 0

    # Eq. (5) N_eff geometric series: two collars of width h, plus 4 exterior half-lines sum_{d>=1} e^{-2 theta d}
    # 4 * e^{-2 theta} / (1 - e^{-2 theta}) = 4 / (e^{2 theta} - 1)
    tail_sum = 4 * sp.exp(-2 * theta) / (1 - sp.exp(-2 * theta))
    assert sp.simplify(tail_sum - 4 / (sp.exp(2 * theta) - 1)) == 0

    # Direct SU(2) left-multiplication bi-invariant distance preservation stress-test
    # Left multiplying x, y in SU(2) by the same random U in SU(2) preserves geodesic distance dist(x, y) = 2 arccos(|<x,y>|) or arccos(Re Tr(x^-1 y)/2)
    rng = np.random.default_rng(175340)
    max_dist_err = 0.0
    for _ in range(100):
        # Represent SU(2) as unit quaternions in R^4
        def qmul(a, b):
            w1, x1, y1, z1 = a
            w2, x2, y2, z2 = b
            return np.array([
                w1*w2 - x1*x2 - y1*y2 - z1*z2,
                w1*x2 + x1*w2 + y1*z2 - z1*y2,
                w1*y2 - x1*z2 + y1*w2 + z1*x2,
                w1*z2 + x1*y2 - y1*x2 + z1*w2,
            ])
        x_q = rng.standard_normal(4); x_q /= np.linalg.norm(x_q)
        y_q = rng.standard_normal(4); y_q /= np.linalg.norm(y_q)
        u_q = rng.standard_normal(4); u_q /= np.linalg.norm(u_q)
        d_before = math.acos(max(-1.0, min(1.0, float(np.dot(x_q, y_q)))))
        d_after = math.acos(max(-1.0, min(1.0, float(np.dot(qmul(u_q, x_q), qmul(u_q, y_q))))))
        max_dist_err = max(max_dist_err, abs(d_before - d_after))
    assert max_dist_err < 1e-13

    return {
        "sympy_gronwall_integral_exact": True,
        "sympy_hypercontractivity_exact": True,
        "sympy_optimal_time_exponent_exact": True,
        "sympy_Neff_geometric_sum_exact": True,
        "su2_biinvariant_left_mult_max_err": max_dist_err,
    }


# ---------------------------------------------------------------------------
# BLOCK 3E: #341 (WILSON_PERIODIC_HEAT_BATH)
# ---------------------------------------------------------------------------
def audit_341() -> dict:
    # 1. SymPy checks: binary Pinsker second derivative >= 4, sweep contraction, Eq. (6) rate, 36 b_W
    u_s, w_s, lam_s, M_s, r_s, ell_s = sp.symbols("u w lam M r ell", positive=True)
    # K(u, w) = u log(u/w) + (1-u) log((1-u)/(1-w))
    K_bin = u_s * sp.log(u_s / w_s) + (1 - u_s) * sp.log((1 - u_s) / (1 - w_s))
    K_pp = sp.simplify(sp.diff(K_bin, u_s, 2))
    assert sp.simplify(K_pp - 1 / (u_s * (1 - u_s))) == 0
    # Rate check: -1/(2 n ell) log(kappa^{n/(2 r)}) = log(1 + 4 lam / M^2) / (4 r ell)
    kappa = M_s**2 / (M_s**2 + 4 * lam_s)
    rate_calc = sp.simplify(-sp.log(kappa) / (4 * r_s * ell_s))
    rate_note = sp.log(1 + 4 * lam_s / M_s**2) / (4 * r_s * ell_s)
    assert sp.simplify(rate_calc - rate_note) == 0

    # 2. Direct continuous 3-variable coupled periodic density test on (S^1)^3 (exact spectral grid N=48)
    # Hamiltonian: H(t1, t2, t3) = -a12 cos(t1 - t2) - a23 cos(t2 - t3) - a13 cos(t1 - t3) - h1 cos(t1)
    # Note: d/dt_i H(t) = a_{ij} sin(t_i - t_j) + ...
    # Exact diam_{t_j} {d_i H(t)} = 2 |a_{ij}| for i != j!
    N = 48
    grid = np.linspace(0.0, 2.0 * np.pi, N, endpoint=False)
    t1, t2, t3 = np.meshgrid(grid, grid, grid, indexing="ij")
    a12, a23, a13 = 0.85, 1.15, 0.65
    h1, h2, h3 = 0.4, -0.3, 0.25
    H = (
        -a12 * np.cos(t1 - t2)
        - a23 * np.cos(t2 - t3)
        - a13 * np.cos(t1 - t3)
        - h1 * np.cos(t1)
        - h2 * np.cos(t2)
        - h3 * np.cos(t3)
    )
    W_unnorm = np.exp(-H)
    Z = float(np.mean(W_unnorm))
    mu = W_unnorm / Z  # normalized against product uniform measure (mean(mu) = 1)

    # Exact C_{ij} = sup_{x_{-j}} diam_{x_j} {d_i H(x)} = 2 * |a_{ij}| (since sin(t_i - t_j) ranges over [-1, 1])
    C_mat = np.array([
        [0.0, 2.0 * abs(a12), 2.0 * abs(a13)],
        [2.0 * abs(a12), 0.0, 2.0 * abs(a23)],
        [2.0 * abs(a13), 2.0 * abs(a23), 0.0],
    ])
    C_plus = np.triu(C_mat, k=1)
    M_op = float(np.linalg.norm(C_plus, 2))

    # Exact spectral derivative along axis ax on periodic [0, 2pi)
    freqs = np.fft.fftfreq(N, d=1.0 / N)  # integer frequencies k
    def deriv(arr, ax):
        F = np.fft.fftn(arr)
        shape = [1, 1, 1]
        shape[ax] = N
        ik = (1j * freqs).reshape(shape)
        return np.fft.ifftn(F * ik).real

    def kl_div(f_dens):
        return float(np.mean(mu * f_dens * np.log(f_dens)))

    def fisher_i(f_dens, ax):
        df = deriv(f_dens, ax)
        return float(np.mean(mu * (df ** 2) / f_dens))

    def apply_Pj(f_dens, ax):
        # Conditional mean of f under mu given all axes != ax:
        # (mean_ax(mu * f)) / (mean_ax(mu))
        num = np.mean(mu * f_dens, axis=ax, keepdims=True)
        den = np.mean(mu, axis=ax, keepdims=True)
        return np.broadcast_to(num / den, f_dens.shape).copy()

    # Smooth strictly positive initial density f0 (relative to mu, mean(mu * f0) = 1)
    raw_f0 = np.exp(
        0.9 * np.cos(t1 + 0.3)
        - 0.7 * np.sin(t2 - 0.5)
        + 0.8 * np.cos(t3 - 0.2)
        + 0.5 * np.cos(t1 - 2.0 * t3)
        - 0.4 * np.sin(t1 + t2)
    )
    f0 = raw_f0 / float(np.mean(mu * raw_f0))

    # Perform ordered sweep S = P_3 P_2 P_1 and check Eq. (3) at EVERY step j=0,1,2 and EVERY i!=j
    D_start = kl_div(f0)
    g_cur = f0
    step_checks = []
    for j in range(3):
        I_before = [fisher_i(g_cur, i) for i in range(3)]
        D_before = kl_div(g_cur)
        h_cur = apply_Pj(g_cur, j)
        I_after = [fisher_i(h_cur, i) for i in range(3)]
        D_after = kl_div(h_cur)
        delta_j = D_before - D_after
        assert delta_j >= -1e-13
        assert I_after[j] < 1e-12, f"I_j(P_j g) not reset to 0: {I_after[j]}"
        for i in range(3):
            if i == j:
                continue
            lhs_3 = math.sqrt(max(0.0, I_after[i]))
            rhs_3 = math.sqrt(max(0.0, I_before[i])) + C_mat[i, j] * math.sqrt(max(0.0, delta_j) / 2.0)
            assert lhs_3 <= rhs_3 + 1e-10, f"Eq. (3) failed at j={j}, i={i}: {lhs_3} > {rhs_3}"
            step_checks.append({
                "j": j + 1, "i": i + 1,
                "sqrt_Ii_h": round(lhs_3, 8),
                "rhs_eq3": round(rhs_3, 8),
                "ratio": round(lhs_3 / rhs_3 if rhs_3 > 0 else 0.0, 6),
            })
        g_cur = h_cur

    D_end = kl_div(g_cur)
    I_end = sum(fisher_i(g_cur, i) for i in range(3))
    rhs_eq1 = 0.5 * (M_op ** 2) * (D_start - D_end)
    assert I_end <= rhs_eq1 + 1e-10, f"Eq. (1) failed: {I_end} > {rhs_eq1}"

    return {
        "sympy_pinsker_and_rate_exact": True,
        "continuous_S1_cube_N48": {
            "M_op": round(M_op, 8),
            "D_f": round(D_start, 8),
            "D_Sf": round(D_end, 8),
            "I_Sf": round(I_end, 8),
            "eq1_rhs": round(rhs_eq1, 8),
            "eq1_ratio": round(I_end / rhs_eq1, 6),
            "step_eq3_checks": step_checks,
        },
    }


# ---------------------------------------------------------------------------
# BLOCK 3F: #342 (WILSON_ONE_SIDED_RETURN)
# ---------------------------------------------------------------------------
def _test_ring_chain(d: int, n_trials: int, seed: int) -> dict:
    """Exact finite alternating Markov ring of 2d binary blocks (2^(2d) exact states)."""
    rng = np.random.default_rng(seed)
    L = 2 * d
    n_states = 1 << L
    # Decode states into bits: bits[s, b] in {0, 1}
    states = np.arange(n_states, dtype=np.int32)
    bits = ((states[:, None] >> np.arange(L)[None, :]) & 1).astype(np.int32)
    even_cols = np.arange(0, L, 2)
    odd_cols = np.arange(1, L, 2)
    # Encode even-block index and odd-block index
    even_id = np.sum(bits[:, even_cols] << np.arange(d)[None, :], axis=1)
    odd_id = np.sum(bits[:, odd_cols] << np.arange(d)[None, :], axis=1)
    b0 = bits[:, 0]
    bd = bits[:, d]

    m = d // 2
    max_eq4_valid_err = 0.0
    min_eq4_invalid_err = 1e9
    max_eq2_excess = -1e9
    max_eq3_christoffel_excess = -1e9
    max_eq3_cheb_excess = -1e9

    for _ in range(n_trials):
        # Random nearest-neighbor ring potentials phi_k(x_k, x_{k+1})
        log_w = np.zeros(n_states, dtype=np.float64)
        for k in range(L):
            J_pot = rng.uniform(-1.1, 1.1, size=(2, 2))
            log_w += J_pot[bits[:, k], bits[:, (k + 1) % L]]
        # Random local likelihood on block 0 (representing conditioning on A!)
        log_w += rng.uniform(-0.5, 0.5, size=2)[b0]
        log_w -= np.max(log_w)
        mu = np.exp(log_w)
        mu /= np.sum(mu)

        # Build exact conditional expectation helpers P_E and P_O on vectors of length n_states
        mu_even = np.bincount(even_id, weights=mu, minlength=1 << d)
        mu_odd = np.bincount(odd_id, weights=mu, minlength=1 << d)

        def P_E(vec):
            num = np.bincount(even_id, weights=mu * vec, minlength=1 << d)
            return (num / mu_even)[even_id]

        def P_O(vec):
            num = np.bincount(odd_id, weights=mu * vec, minlength=1 << d)
            return (num / mu_odd)[odd_id]

        def R_A(vec):
            return P_E(P_O(P_E(vec)))

        # Binary channel X from block 0: k_{s}(x_0) for s in {0, 1} against uniform ds (1/2, 1/2)
        # So P(X=s | x_0) = p_X[x_0, s], and density against ds=(1/2,1/2) is k_s(x_0) = 2 * p_X[x_0, s]
        p0 = float(rng.uniform(0.15, 0.85))
        p1 = float(rng.uniform(0.15, 0.85))
        while abs(p0 - p1) < 0.2:
            p1 = float(rng.uniform(0.15, 0.85))
        k_dens = np.array([[2.0 * p0, 2.0 * (1.0 - p0)], [2.0 * p1, 2.0 * (1.0 - p1)]])
        H_e = float(np.max(k_dens))

        # Independent binary channel Y from block d: P(Y=y | x_d)
        q0 = float(rng.uniform(0.1, 0.9))
        q1 = float(rng.uniform(0.1, 0.9))
        while abs(q0 - q1) < 0.25:
            q1 = float(rng.uniform(0.1, 0.9))
        pY_given_xd = np.array([[q0, 1.0 - q0], [q1, 1.0 - q1]])  # shape (2, 2)

        # Compute E[vec | Y=y] for y in {0, 1}
        pY = np.array([
            float(np.sum(mu * pY_given_xd[bd, 0])),
            float(np.sum(mu * pY_given_xd[bd, 1])),
        ])
        def cond_Y(vec):
            return np.array([
                float(np.sum(mu * pY_given_xd[bd, 0] * vec)) / pY[0],
                float(np.sum(mu * pY_given_xd[bd, 1] * vec)) / pY[1],
            ])

        # Exact mutual information I(X; Y)
        pXY = np.zeros((2, 2))
        for s_idx in range(2):
            for y_idx in range(2):
                pXY[s_idx, y_idx] = float(np.sum(mu * (0.5 * k_dens[b0, s_idx]) * pY_given_xd[bd, y_idx]))
        pX = np.sum(pXY, axis=1)
        I_XY = 0.0
        for s_idx in range(2):
            for y_idx in range(2):
                I_XY += pXY[s_idx, y_idx] * math.log(pXY[s_idx, y_idx] / (pX[s_idx] * pY[y_idx]))

        # Compute moments m_r = int x^r d omega(x) for r = 0..2m and check Eq. (4) for j = 0..m+1
        moments = np.zeros(2 * m + 1, dtype=np.float64)
        trial_invalid_err = 0.0
        for s_idx in range(2):
            k_vec = k_dens[b0, s_idx]
            r_s = float(np.sum(mu * k_vec))
            F_vec = (k_vec - r_s) / math.sqrt(r_s)
            base_cY = cond_Y(F_vec)
            cur = F_vec.copy()
            for j in range(2 * m + 1):
                # <F, R_A^j F> weighted by ds = 1/2
                moments[j] += 0.5 * float(np.sum(mu * F_vec * cur))
                if j <= m:
                    err = float(np.max(np.abs(cond_Y(cur) - base_cY)))
                    max_eq4_valid_err = max(max_eq4_valid_err, err)
                    assert err < 1e-12, f"Eq. (4) failed for d={d}, j={j}: {err}"
                elif j == m + 1:
                    err = float(np.max(np.abs(cond_Y(cur) - base_cY)))
                    trial_invalid_err = max(trial_invalid_err, err)
                cur = R_A(cur)
        min_eq4_invalid_err = min(min_eq4_invalid_err, trial_invalid_err)

        # Eq. (2): moments[0] <= H_e - 1
        max_eq2_excess = max(max_eq2_excess, moments[0] - (H_e - 1.0))
        assert moments[0] <= H_e - 1.0 + 1e-12

        # Eq. (3): Christoffel function L_m(omega) = min_{a: 1^T a = 1} a^T H a
        H_mat = np.array([[moments[i + j] for j in range(m + 1)] for i in range(m + 1)])
        ones = np.ones(m + 1)
        # Handle possible numerical near-singularity via pseudoinverse or solve
        eigvals, eigvecs = np.linalg.eigh(H_mat)
        if eigvals[0] > 1e-13 * max(1.0, eigvals[-1]):
            L_m = 1.0 / float(ones @ np.linalg.solve(H_mat, ones))
        else:
            # Project onto nonzero eigenspace
            mask = eigvals > 1e-13 * max(1.0, eigvals[-1])
            null_vecs = eigvecs[:, ~mask]
            if np.linalg.norm(null_vecs.T @ ones) > 1e-10:
                L_m = 0.0
            else:
                V = eigvecs[:, mask]
                L_m = 1.0 / float((V.T @ ones) @ ((V.T @ ones) / eigvals[mask]))
        max_eq3_christoffel_excess = max(max_eq3_christoffel_excess, I_XY - L_m)
        assert I_XY <= L_m + 1e-11, f"Eq. (3) violated: I={I_XY} > L_m={L_m}"

        # Explicit §3 Chebyshev test polynomial p(x) = T_m(2 x / c^2 - 1) / T_m(2 / c^2 - 1) for c = 0.75
        c_thr = 0.75
        # Expand T_m(alpha x - 1) in monomials
        x_sym = sp.Symbol("x")
        p_expr = sp.expand(sp.chebyshevt(m, 2 * x_sym / (c_thr ** 2) - 1) / sp.chebyshevt(m, 2 / (c_thr ** 2) - 1))
        poly = sp.Poly(p_expr, x_sym)
        a_cheb = np.array([float(poly.nth(k)) for k in range(m + 1)])
        assert abs(float(np.sum(a_cheb)) - 1.0) < 1e-13
        cheb_val = float(a_cheb @ H_mat @ a_cheb)
        max_eq3_cheb_excess = max(max_eq3_cheb_excess, I_XY - cheb_val)
        assert I_XY <= cheb_val + 1e-11

    return {
        "d": d,
        "m": m,
        "n_trials": n_trials,
        "max_eq4_valid_err": max_eq4_valid_err,
        "min_eq4_j_eq_m_plus_1_err": min_eq4_invalid_err,
        "max_eq2_excess": max_eq2_excess,
        "max_eq3_christoffel_excess": max_eq3_christoffel_excess,
        "max_eq3_cheb_excess": max_eq3_cheb_excess,
    }


def audit_342() -> dict:
    # 1. Alternating Markov chain stress-tests for BOTH even d=4 and odd d=3
    res_d4 = _test_ring_chain(d=4, n_trials=20, seed=1753424)
    res_d3 = _test_ring_chain(d=3, n_trials=20, seed=1753423)
    assert res_d4["min_eq4_j_eq_m_plus_1_err"] > 1e-5, "Expected sharpness failure at j=m+1 for d=4"
    assert res_d3["min_eq4_j_eq_m_plus_1_err"] > 1e-5, "Expected sharpness failure at j=m+1 for d=3"

    # 2. SymPy + 265-bit Arb verification of §3 Chebyshev identity & bound
    c_sym = sp.symbols("c", positive=True)
    # cosh(2 arcosh(1/c)) = 2 cosh^2(arcosh(1/c)) - 1 = 2/c^2 - 1
    assert sp.simplify(sp.expand_trig(sp.cosh(2 * sp.acosh(1 / c_sym))) - (2 / c_sym**2 - 1)) == 0

    ctx.prec = 265
    for c_val in [arb("0.2"), arb("0.5"), arb("0.85")]:
        u_val = arb(2) / (c_val ** 2) - arb(1)
        phi = (arb(1) / c_val).acosh()
        assert abs(u_val - (arb(2) * phi).cosh()) < arb("1e-70")
        for m_deg in [1, 3, 7]:
            # T_m(u_val) = cosh(m * 2 * phi) >= 1/2 exp(2 m phi)
            Tm_val = (arb(2 * m_deg) * phi).cosh()
            assert arb(1) / Tm_val <= arb(2) * (-arb(2 * m_deg) * phi).exp()

    # 3. SymPy + 265-bit Arb verification of §4 Eq. (7) S^3 cap normalizer
    # Exact Z_tilde(a) = (2/pi) int_0^pi sin^2(theta) exp(-a(1 - cos theta)) d theta = e^{-a} * 2 I_1(a) / a (1 for a=0)
    # Lower bound on cap [0, 1/sqrt(1+a)]: (8 / (3 pi^3 sqrt(e))) (1 + a)^(-3/2)
    # Reciprocal: H_e = (3 pi^3 sqrt(e) / 8) (1 + a)^(3/2)
    a_sym, th = sp.symbols("a th", positive=True)
    cap_int = sp.integrate(sp.Rational(2, 1) / sp.pi * (2 * th / sp.pi)**2 * sp.exp(-sp.Rational(1, 2)),
                           (th, 0, 1 / sp.sqrt(1 + a_sym)))
    H_e_sym = sp.simplify(1 / cap_int)
    H_e_note = 3 * sp.pi**3 * sp.sqrt(sp.E) / 8 * (1 + a_sym)**sp.Rational(3, 2)
    assert sp.simplify(H_e_sym - H_e_note) == 0, f"H_e formula mismatch: {H_e_sym}"

    # Verify 1 / Z_tilde(a) <= H_e across 30 points a in [0, 1000] using 265-bit Arb exact Bessel I_1(a)
    pi_arb = arb.pi()
    e_arb = arb(1).exp()
    c_pref = arb(3) * (pi_arb ** 3) * e_arb.sqrt() / arb(8)
    test_as = [0, 0.01, 0.1, 0.25, 0.5, 1, 2, 3, 5, 8, 12, 20, 35, 50, 75,
               100, 150, 200, 300, 400, 500, 600, 700, 800, 900, 1000]
    min_ratio = 1e9
    max_ratio = 0.0
    for a_num in test_as:
        a_arb = arb(str(a_num))
        if a_num == 0:
            Z_tilde = arb(1)
        else:
            Z_tilde = (-a_arb).exp() * arb(2) * a_arb.bessel_i(arb(1)) / a_arb
        H_e_val = c_pref * ((arb(1) + a_arb) ** (arb(3) / arb(2)))
        true_max_dens = arb(1) / Z_tilde
        assert true_max_dens < H_e_val, f"H_e failed at a={a_num}: {true_max_dens} >= {H_e_val}"
        ratio = float((H_e_val / true_max_dens).mid())
        min_ratio = min(min_ratio, ratio)
        max_ratio = max(max_ratio, ratio)

    return {
        "ring_d4_even": res_d4,
        "ring_d3_odd": res_d3,
        "sympy_cheb_and_He_exact": True,
        "He_265bit_arb_26_points": {
            "min_He_over_true_max_dens": round(min_ratio, 6),
            "max_He_over_true_max_dens": round(max_ratio, 6),
            "all_strictly_gt_1": True,
        },
    }


def main():
    t_start = time.perf_counter()
    print("=== WAVE 175 NUCLEAR RED-TEAM VERIFICATION ===", flush=True)

    # 0. Lock all 24 external read-only targets BEFORE
    before_locks = {}
    for p in EXTERNAL_FILES:
        assert p.exists(), f"Missing external file: {p}"
        before_locks[str(p)] = file_fingerprint(p)
    print(f"[0] Locked {len(before_locks)} external read-only files.", flush=True)

    # 1. Independent adversarial math stress-tests of #336-#342 (fast fail-first)
    print("[1] Independent SymPy / 265-bit Arb / numerical stress-tests of #336-#342...", flush=True)
    st_336_337 = audit_336_337()
    print("    #336-#337 stress-test: PASS", flush=True)
    st_338 = audit_338()
    print("    #338 stress-test:      PASS", flush=True)
    st_339 = audit_339()
    print("    #339 stress-test:      PASS", flush=True)
    st_340 = audit_340()
    print("    #340 stress-test:      PASS", flush=True)
    st_341 = audit_341()
    print("    #341 stress-test:      PASS", flush=True)
    st_342 = audit_342()
    print("    #342 stress-test:      PASS", flush=True)

    # 2. Read-only replays of all 4 root scripts (5 invocations incl. --replay)
    print("[2] Read-only replays of all 4 root scripts...", flush=True)
    replays = []
    for label, cmd in [
        ("wilson_pressure_program", [sys.executable, "-B", str(ROOT / "scripts/wilson_pressure_program.py")]),
        ("wilson_pressure_growth", [sys.executable, "-B", str(ROOT / "scripts/wilson_pressure_growth.py")]),
        ("wilson_endpoint_recovery_fast", [sys.executable, "-B", str(ROOT / "scripts/wilson_endpoint_recovery.py")]),
        ("wilson_endpoint_recovery_replay", [sys.executable, "-B", str(ROOT / "scripts/wilson_endpoint_recovery.py"), "--replay"]),
        ("wilson_joint_heat_gap", [sys.executable, "-B", str(ROOT / "scripts/wilson_joint_heat_gap.py")]),
    ]:
        res = run_readonly_script(cmd, label)
        replays.append(res)
        print(f"    {label}: EXIT 0 ({res['elapsed_s']} s)", flush=True)

    # 3. Fresh-source lock-free Lean 4.28.0 certification (+33 theorems, parallel isolated tmp dirs)
    print("[3] Fresh-source lock-free Lean 4.28.0 certification (2 isolated workers)...", flush=True)
    mathlib_lp = get_mathlib_only_lean_path()
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        f_pp = pool.submit(check_lean_module, "WilsonPressureProgram", 16, mathlib_lp)
        f_jh = pool.submit(check_lean_module, "WilsonJointHeatGap", 17, mathlib_lp)
        lean_pp = f_pp.result()
        lean_jh = f_jh.result()
    print(f"    WilsonPressureProgram.lean: {lean_pp['theorem_count']}/16 PASS ({lean_pp['elapsed_s']} s)", flush=True)
    print(f"    WilsonJointHeatGap.lean:    {lean_jh['theorem_count']}/17 PASS ({lean_jh['elapsed_s']} s)", flush=True)

    # 4. Assert ALL 24 external read-only targets unchanged
    after_locks = {}
    for p in EXTERNAL_FILES:
        fp = file_fingerprint(p)
        assert fp == before_locks[str(p)], f"EXTERNAL FILE MUTATED: {p}!\nBefore: {before_locks[str(p)]}\nAfter:  {fp}"
        after_locks[str(p)] = fp
    print(f"[4] All {len(after_locks)}/{len(before_locks)} external locks INTACT bit-for-bit!", flush=True)

    total_elapsed = round(time.perf_counter() - t_start, 3)
    report = {
        "wave": 175,
        "verdict": "FULL PASS",
        "elapsed_s": total_elapsed,
        "external_files_locked": len(before_locks),
        "external_locks_intact": True,
        "lean_certification": {
            "WilsonPressureProgram": lean_pp,
            "WilsonJointHeatGap": lean_jh,
            "wave175_new_theorems": lean_pp["theorem_count"] + lean_jh["theorem_count"],
            "cumulative_on_disk": 4872 + 33,
            "cumulative_total_cleared": 4903 + 33,
        },
        "openai_coverage": {
            "wave175_notes": ["#336", "#337", "#338", "#339", "#340", "#341", "#342"],
            "cumulative_openai_full_pass": "342 / 342 (100.0%)",
        },
        "readonly_replays": replays,
        "adversarial_stress_tests": {
            "336_337": st_336_337,
            "338": st_338,
            "339": st_339,
            "340": st_340,
            "341": st_341,
            "342": st_342,
        },
    }
    OUT_JSON.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"=== WAVE 175 COMPLETE: EXIT 0 in {total_elapsed} s -> {OUT_JSON} ===", flush=True)


if __name__ == "__main__":
    main()
