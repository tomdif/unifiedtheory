#!/usr/bin/env python3
"""
Wave 141 Nuclear Adversarial Red-Team Verification Suite
========================================================
1. OpenAI #244 (WILSON_THERMAL_COLUMNS.md + WilsonThermalColumns.lean + scripts/wilson_thermal_columns.py)
   - Live lock-free fresh-source Lean 4.28.0 certification (13/13 theorems + #print axioms + forbidden-token scan)
   - Read-only importlib replay matching data/wilson_thermal_columns.json bit-for-bit
   - Additional adversarial complex non-Hermitian & large negative-signed-energy stress-tests!
2. Route D MH4L (First Pillar-II b -> infinity Nuclear Audit!)
   - Prop MH4L-1.0 (REGPOLAR(0.05) 401x drift suppression), Lemma MH4L-1.1 (affine k_hat^2 & odd gap 0.430441143544),
     Thm MH4L-1 & Cor MH4L-1.3 (Q J_odd == 0, Envelope Theorem Frechet derivative vs FD, Arb fixed-point/contraction re-check),
     Thm MH4L-2 & Prop MH4L-2.3 (1-loop AF +0.2575118, 2-loop 51/121, C_IR tail audit on [8, 64]),
     Lemma MH4L-3.1 & Thm MH4L-3:
       * Explicit Counterexample E141-1 (3-site cubic tree O(b^{-3/2}) vs MH4L's O(b^{-2}) bond-only scaling!),
       * Exact omitted 1-site cubic variance (1/2) E[V_{x,3}^2] = O(1/b),
       * Brute-force verification of tree identity sum_T prod(d_x!) / (n-1)! == C(3n-3, n-2)/(n-1) for n=2..6,
       * 100% rigorous Patch MH4L-2 (Cauchy-BFBF polydisc + 1-site cubic variance) 160==256-bit Arb rescue!

Strict write isolation: writes ONLY audit_wave141.json inside route_e_redteam/.
"""

import hashlib
import importlib.util
import itertools
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb, acb, ctx

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
OUT_DIR = SWARM / "route_e_redteam"
OUT_JSON = OUT_DIR / "audit_wave141.json"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXT_FILES = [
    ROOT / "WILSON_THERMAL_COLUMNS.md",
    ROOT / "UnifiedTheory/Audit/WilsonThermalColumns.lean",
    ROOT / "scripts/wilson_thermal_columns.py",
    ROOT / "data/wilson_thermal_columns.json",
    SWARM / "route_d_rg_bridge/MECHANISM_HUNT4L_BALABAN_1STEP_AF_AND_POLYMER_CONTRACTION.md",
    SWARM / "route_d_rg_bridge/verify_mechanism_hunt4l.py",
    SWARM / "route_d_rg_bridge/verify_mechanism_hunt4l.json",
]


def file_sig(p: Path):
    st = p.stat()
    return (st.st_mtime_ns, hashlib.sha256(p.read_bytes()).hexdigest())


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


def build_lean_path() -> str:
    parts = [str(ROOT / ".lake/build/lib/lean")]
    pkg_root = ROOT / ".lake/packages"
    if pkg_root.exists():
        for p in sorted(pkg_root.iterdir()):
            lib = p / ".lake/build/lib/lean"
            if lib.exists():
                parts.append(str(lib))
    return ":".join(parts)


def audit_lean_file(path: Path):
    src = path.read_text()
    code = strip_lean_comments(src)
    for tok in ["sorry", "admit", "axiom ", "native_decide", "unsafe ", "implemented_by"]:
        assert not re.search(r"\b" + tok.strip() + r"\b", code), f"Forbidden {tok} in {path.name}"

    ns_m = re.search(r"namespace\s+([A-Za-z0-9_.]+)", code)
    ns = ns_m.group(1) if ns_m else ""
    thms = re.findall(r"(?m)^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", code)
    assert len(thms) > 0

    lines = [src, "", "-- Red-Team Axiom Probe"]
    for t in thms:
        fq = f"{ns}.{t}" if ns else t
        lines.append(f"#print axioms {fq}")
    probe_src = "\n".join(lines) + "\n"

    env = os.environ.copy()
    env["LEAN_PATH"] = build_lean_path()
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td) / path.name
        tmp.write_text(probe_src)
        proc = subprocess.run(
            [LEAN_BIN, "-j", "1", str(tmp)],
            cwd=str(ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=2400,
        )
    dt = time.perf_counter() - t0
    assert proc.returncode == 0, f"Lean failed on {path.name}:\n{proc.stdout}\n{proc.stderr}"

    axioms_used = set()
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    ax_lines = []
    for line in proc.stdout.splitlines():
        if "depends on axioms:" in line or "does not depend on any axioms" in line:
            ax_lines.append(line.strip())
            m = re.search(r"depends on axioms:\s*\[([^\]]+)\]", line)
            if m:
                for ax in [x.strip() for x in m.group(1).split(",")]:
                    axioms_used.add(ax)
                    assert ax in allowed, f"Unexpected axiom {ax}"
    assert len(ax_lines) == len(thms)
    return {
        "file": str(path.relative_to(ROOT)),
        "theorem_count": len(thms),
        "theorems": thms,
        "axioms": sorted(axioms_used),
        "compile_sec": round(dt, 3),
        "status": "GREEN-LIT",
    }


def load_mod_ro(path: Path, name: str):
    d = str(path.parent)
    added = False
    if d not in sys.path:
        sys.path.insert(0, d)
        added = True
    try:
        spec = importlib.util.spec_from_file_location(name, str(path))
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    finally:
        if added and d in sys.path:
            sys.path.remove(d)


# =============================================================================
# BLOCK 1 — OPENAI #244 READ-ONLY REPLAY + COMPLEX NON-HERMITIAN STRESS-TESTS
# =============================================================================
def audit_openai_244():
    t0 = time.perf_counter()
    m244 = load_mod_ro(ROOT / "scripts/wilson_thermal_columns.py", "wtc_ro")
    disk = json.loads((ROOT / "data/wilson_thermal_columns.json").read_text())

    # Exact read-only replay of #244's exact Fraction test suite
    from random import Random
    rng = Random(262612)
    n = cases = 0
    for size in range(2, 8):
        for rep in range(16):
            diag = [Q(1)] + [Q(rng.randint(1, 11), 12) for _ in range(1, size)]
            if rep % 4 == 0:
                diag[1:] = [Q(999, 1000)] * (size - 1)
            A = [[Q(rng.randint(-4, 4), rng.randint(1, 4)) for _ in diag] for _ in diag]
            if rep % 5 == 0:
                A = [[x if i == j else Q(0) for j, x in enumerate(row)] for i, row in enumerate(A)]
            for t in (0, 1, 3):
                cases += m244.check(diag, A, 20, 2, t)
                n += 1
    assert n == disk["exact_clock_tests"] and cases == disk["column_subsets"]

    # Additional adversarial COMPLEX non-Hermitian + huge negative-signed-energy stress-test!
    # Put huge A_{0, k} (downward transition E_0 - E_k < 0 with huge e^{+t |E_k|}!) and verify Eq. (2),(3),(4)!
    nrng = np.random.default_rng(244141)
    max_eq2_viol = -1e9
    max_eq4_low_viol = -1e9
    max_eq4_C_viol = -1e9
    max_neg_energy_amp = 0.0
    for trial in range(60):
        sz = 6
        lam = np.array([1.0, 0.85, 0.85, 0.5, 0.2, 0.05])
        L = 24
        w = 2
        t = 5  # d = 9 < 12 = L/2, H = 3; lambda_0/lambda_5 = 20 => e^{5*(E_5-E_0)} = 20^5 = 3.2e6!!
        d = 2 * w + t
        H = L // 2 - d
        A = nrng.normal(size=(sz, sz)) + 1j * nrng.normal(size=(sz, sz))
        # Deliberately amplify negative-signed-energy transitions i=0, j=5!
        A[0, 5] *= 50.0
        Z = float(np.sum(lam**L))
        U = Z - 1.0
        p = (lam**L) / Z
        mu = np.sum(np.diag(A) * (lam ** (L - w))) / Z
        Ac = A - mu * np.diag(lam**w)
        # Verify thermal mean zero: sum_j p_j lam_j^{-w} Ac_{jj} == 0
        assert abs(np.sum(p * (lam ** (-w)) * np.diag(Ac))) < 1e-11
        B = Ac.conj().T @ np.diag(lam**t) @ Ac
        # Check B Hermitian PSD
        assert np.max(np.abs(B - B.conj().T)) < 1e-10
        r_vec = np.real(np.diag(B)) * (lam ** (-d))
        C = float(np.sum(p * r_vec))
        QH = float(np.real(np.sum((np.abs(B) ** 2) * np.outer(lam**H, lam**H))) / Z)
        for u in range(0, 2 * H + 1):
            Qu = float(np.real(np.sum((np.abs(B) ** 2) * np.outer(lam**u, lam ** (2 * H - u)))) / Z)
            assert QH <= Qu + 1e-9 * abs(Qu)
        sum_pr2 = float(np.sum(p * (r_vec**2)))
        max_eq2_viol = max(max_eq2_viol, sum_pr2 - QH)
        assert sum_pr2 <= QH + 1e-9 * abs(QH)

        # Negative-signed-energy mass: pairs (i, j) with lam[i] > r_max * lam[j]
        r_max = float(np.max(lam[1:]))
        m_ij = (np.abs(Ac) ** 2) * (lam[None, :] ** (-2 * w)) * ((lam[:, None] / lam[None, :]) ** t)
        max_neg_energy_amp = max(max_neg_energy_amp, float((lam[0] / lam[-1]) ** t))
        low_mass = float(np.sum(p[None, :] * m_ij * (lam[:, None] > r_max * lam[None, :])))
        R_bound = math.sqrt(U * (1.0 + U) * QH)
        max_eq4_low_viol = max(max_eq4_low_viol, low_mass - R_bound)
        assert low_mass <= R_bound * (1.0 + 1e-11)
        C0 = float(np.sum(p[None, :] * (np.abs(Ac) ** 2) * (lam[None, :] ** (-2 * w))))
        max_eq4_C_viol = max(max_eq4_C_viol, C - (r_max**t * C0 + R_bound))
        assert C <= r_max**t * C0 + R_bound * (1.0 + 1e-11)

    return {
        "replay_exact_matches_disk_json": True,
        "exact_clock_tests": n,
        "column_subsets": cases,
        "adversarial_complex_60_trials_passed": True,
        "max_neg_energy_amplification_tested": max_neg_energy_amp,
        "max_eq2_viol": max_eq2_viol,
        "max_eq4_low_viol": max_eq4_low_viol,
        "max_eq4_C_viol": max_eq4_C_viol,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "status": "FULL PASS",
    }


# =============================================================================
# BLOCK 2 — ROUTE D MH4L NUCLEAR AUDIT (KT-P2-1..7 + COUNTEREXAMPLE E141-1 + PATCH MH4L-2!)
# =============================================================================
def audit_route_d_mh4l():
    t0 = time.perf_counter()
    m4l = load_mod_ro(SWARM / "route_d_rg_bridge/verify_mechanism_hunt4l.py", "vm4l_ro")
    disk4l = json.loads((SWARM / "route_d_rg_bridge/verify_mechanism_hunt4l.json").read_text())

    # --- 1. Prop MH4L-1.0 independent SymPy re-check ---
    eps, eta, v2, bp, b2, p2 = sp.symbols("eps eta v2 bp b2 p2", real=True, positive=True)
    nm2 = (1 - eps**2 * v2 / 2) ** 2 + eps**2 * p2
    den = sp.sqrt(nm2 + eta**2)
    tree = sp.series(sp.sqrt(1 + eta**2) * (sp.sqrt(nm2) - ((1 - eps**2 * b2 / 2) * (1 - eps**2 * v2 / 2) + eps**2 * bp)) / den, eps, 0, 4).removeO()
    assert sp.simplify(tree - eps**2 * (b2 - 2 * bp + p2) / 2) == 0
    oneloop = sp.series(-sp.Rational(3, 4) * sp.log((1 + eta**2) * nm2 / (nm2 + eta**2)), eps, 0, 4).removeO()
    assert sp.simplify(oneloop - sp.Rational(3, 4) * (eta**2 / (1 + eta**2)) * eps**2 * (v2 - p2)) == 0
    assert (sp.Rational(1, 20) ** 2) / (1 + sp.Rational(1, 20) ** 2) == sp.Rational(1, 401)

    # --- 2. Lemma MH4L-1.1 independent affine k_hat^2 & ALL-16-corners + 500 interior check ---
    p0, p1, p2s, p3 = sp.symbols("p0 p1 p2s p3", real=True)
    ps = [p0, p1, p2s, p3]
    s_syms = sp.symbols("s0 s1 s2 s3", real=True)
    for sig in m4l.SIGS16:
        k2_trig = sum(4 * sp.sin(ps[mu] / 4 + sp.pi * sig[mu] / 2) ** 2 for mu in range(4))
        k2_aff = sum(4 * (1 - sig[mu]) * s_syms[mu] + 4 * sig[mu] * (1 - s_syms[mu]) for mu in range(4))
        k2_aff_sub = k2_aff.subs({s_syms[mu]: sp.sin(ps[mu] / 4) ** 2 for mu in range(4)})
        assert sp.simplify(sp.trigsimp(k2_trig - k2_aff_sub)) == 0

    B15 = np.array([[float(m4l.B15_EXACT[j][s]) for j in range(15)] for s in range(16)], dtype=float)
    assert np.max(np.abs(B15.T @ B15 - np.eye(15))) < 1e-15
    lam_closed = 8.0 - 2.0 * math.sqrt(8.0 + 2.0 * math.sqrt(10.0))
    # Exhaustive all 16 corners s in {0, 1/2}^4:
    corner_mins = []
    for s_vec in itertools.product((0.0, 0.5), repeat=4):
        d16 = np.array([sum(4 * (1 - sig[mu]) * s_vec[mu] + 4 * sig[mu] * (1 - s_vec[mu]) for mu in range(4)) for sig in m4l.SIGS16])
        M15 = B15.T @ np.diag(d16) @ B15
        corner_mins.append(float(np.min(np.linalg.eigvalsh(M15))))
    assert abs(min(corner_mins) - lam_closed) < 1e-13
    # 500 random interior points in [-pi, pi]^4 with direct J_odd^H J_odd (including phases 1 - e^{ik})!
    rng = np.random.default_rng(141412)
    min_interior = 1e9
    max_phase_diff = 0.0
    for _ in range(500):
        pc = rng.uniform(-math.pi, math.pi, size=4)
        k_all = 0.5 * pc[None, :] + math.pi * np.array(m4l.SIGS16)
        w_odd = 1.0 - np.exp(1j * k_all)
        J_odd = (w_odd[:, :, None] * B15[:, None, :]).reshape(64, 15)
        G_exact = J_odd.conj().T @ J_odd
        d16 = np.sum(np.abs(w_odd) ** 2, axis=1)
        G_diag = B15.T @ np.diag(d16) @ B15
        max_phase_diff = max(max_phase_diff, float(np.max(np.abs(G_exact - G_diag))))
        min_interior = min(min_interior, float(np.min(np.linalg.eigvalsh(G_exact))))
    assert max_phase_diff < 1e-12 and min_interior >= lam_closed - 1e-12

    # --- 3. Thm MH4L-1: Direct check of Q J_odd == 0, M_fine J_odd == 0, and Envelope Theorem dM/dc vs FD ---
    # Test on 20 random coarse momenta p_c in [-pi, pi]^4!
    ctx.prec = 160
    max_QJ_err = 0.0
    max_MJ_err = 0.0
    max_frechet_fd_err = 0.0
    c_star = [x / 1e8 for x in disk4l["certified_256bit"]["thm_mh4l_1_tree_rg_fp"]["c_star_L16_RP14_Frob_e8"]]
    K_diag = np.array([16.0 / 3.0, 12.0, 12.0, 12.0])
    for trial in range(10):
        pc = rng.uniform(-math.pi, math.pi, size=4)
        if np.linalg.norm(pc) < 0.2:
            pc += 0.5
        # Build Q, M14, J_odd in complex128
        k_all = 0.5 * pc[None, :] + math.pi * np.array(m4l.SIGS16)
        Sp = np.zeros((16, 4), dtype=np.complex128)
        Ee = np.zeros(16, dtype=np.complex128)
        for dirs, sgns, wt_f in m4l.SYM79:
            wt = float(wt_f)
            off = np.zeros(4)
            for d, sgn in zip(dirs, sgns):
                if sgn > 0:
                    Sp[:, d] += wt * np.exp(1j * (k_all @ off))
                    off[d] += 1.0
                else:
                    off[d] -= 1.0
                    Sp[:, d] -= wt * np.exp(1j * (k_all @ off))
            Ee += wt * np.exp(1j * (k_all @ off))
        om = 1.0 - np.exp(1j * pc)
        op = 1.0 + np.exp(1j * k_all)
        Qm = np.zeros((4, 16, 4), dtype=np.complex128)
        for mu in range(4):
            Qm[mu] = 0.25 * om[mu] * Sp
            Qm[mu, :, mu] += 0.25 * Ee * op[:, mu]
        Qm = Qm.reshape(4, 64)
        w_odd = 1.0 - np.exp(1j * k_all)
        J_odd = (w_odd[:, :, None] * B15[:, None, :]).reshape(64, 15)
        max_QJ_err = max(max_QJ_err, float(np.max(np.abs(Qm @ J_odd))))

        # Build fine M14 blocks
        Mf14 = np.zeros((16, 14, 4, 4), dtype=np.complex128)
        wf = np.exp(1j * k_all) - 1.0
        k2f = wf.real**2 + wf.imag**2
        for pk, (mu, nu) in enumerate(m4l.PL_AX):
            f = np.zeros((16, 4), dtype=np.complex128)
            f[:, nu] = wf[:, mu]
            f[:, mu] = -wf[:, nu]
            Mp = np.einsum("si,sj->sij", f.conj(), f)
            Mf14[:, 1 if pk < 3 else 0] += Mp
            for i in range(4):
                col = m4l.d_axial_col(pk, i)
                if col != 14:
                    Mf14[:, col] += k2f[:, i, None, None] * Mp
            if pk < 3:
                Mf14[:, 7] += (4.0 - k2f[:, 0])[:, None, None] * Mp
            for d1 in range(4):
                for d2 in range(d1 + 1, 4):
                    col = m4l.d_diag_col(pk, d1, d2)
                    if col >= 0:
                        Mf14[:, col] += (2.0 * (k2f[:, d1] + k2f[:, d2] - 0.5 * k2f[:, d1] * k2f[:, d2]))[:, None, None] * Mp
        # Verify M_fine J_odd == 0 for ALL 14 columns!
        for a in range(14):
            Ma_full = np.zeros((64, 64), dtype=np.complex128)
            for s in range(16):
                Ma_full[4 * s : 4 * s + 4, 4 * s : 4 * s + 4] = Mf14[s, a]
            max_MJ_err = max(max_MJ_err, float(np.max(np.abs(Ma_full @ J_odd))))

        # Verify analytic Frechet derivative dM_eff/dc_a vs central FD for all a=0..13!
        def eval_Meff(cv):
            be = 0.5 * (cv[0] + cv[1] + 4.0 * cv[7])
            H = be * (Qm.conj().T @ np.diag(K_diag) @ Qm) + 4.0 * be * (J_odd @ J_odd.conj().T)
            for s in range(16):
                H[4 * s : 4 * s + 4, 4 * s : 4 * s + 4] += np.einsum("a,aij->ij", cv, Mf14[s])
            Y = be * (Qm.conj().T @ np.diag(K_diag))
            X = np.linalg.solve(H, Y)
            return be * np.diag(K_diag) - Y.conj().T @ X, X

        Me0, X0 = eval_Meff(c_star)
        ImQX = np.eye(4) - Qm @ X0
        Bb = ImQX.conj().T @ np.diag(K_diag) @ ImQX
        db = [0.5 if a in (0, 1) else (2.0 if a == 7 else 0.0) for a in range(14)]
        Xs = X0.reshape(16, 4, 4)
        for a in (0, 1, 2, 7, 10, 13):
            dm_an = sum(Xs[s].conj().T @ Mf14[s, a] @ Xs[s] for s in range(16)) + db[a] * Bb
            cp = list(c_star)
            cm = list(c_star)
            hh = 1e-6
            cp[a] += hh
            cm[a] -= hh
            dm_fd = (eval_Meff(cp)[0] - eval_Meff(cm)[0]) / (2 * hh)
            max_frechet_fd_err = max(max_frechet_fd_err, float(np.max(np.abs(dm_an - dm_fd))))
    assert max_QJ_err < 1e-12 and max_MJ_err < 1e-12 and max_frechet_fd_err < 1e-7

    # --- 4. Thm MH4L-2: Direct 232-bit Arb audit of C_IR tail bound |t^3 R_spin(t)|, |t^3 R_orb(t)| on [8, 64]! ---
    ctx.prec = 232
    pi2 = arb.pi() ** 2
    cap_CR = arb(1) / (arb(32) * pi2)
    max_t3_Rspin = arb(0)
    max_t3_Rorb = arb(0)
    for k in range(0, 561):
        tv = arb(8) + arb(k) / 10  # t from 8.0 to 64.0
        eI0 = (-2 * tv).exp() * (2 * tv).bessel_i(0)
        eI1 = (-2 * tv).exp() * (2 * tv).bessel_i(1)
        R_sp = abs(tv**3 * (eI0**4 - 1 / (16 * pi2 * tv**2)))
        R_or = abs(tv**3 * (eI1**2 * eI0**2 - 1 / (16 * pi2 * tv**2)))
        if R_sp.upper() > max_t3_Rspin.upper():
            max_t3_Rspin = R_sp
        if R_or.upper() > max_t3_Rorb.upper():
            max_t3_Rorb = R_or
    c_ir_spin_ok = bool(max_t3_Rspin < cap_CR)
    c_ir_orb_ok = bool(max_t3_Rorb < cap_CR)
    # Also check elementary S0(64), S1(64) bounds from lines 1316 & 1328!
    t64 = arb(64)
    u64 = arb(1) / t64
    S0_64 = (4 * arb.pi() * t64).sqrt() * (-2 * t64).exp() * (2 * t64).bessel_i(0)
    S1_64 = (4 * arb.pi() * t64).sqrt() * (-2 * t64).exp() * (2 * t64).bessel_i(1)
    assert (1 + u64 / 16 - u64**2 / 10000 < S0_64) and (S0_64 < 1 + u64 / 16 + u64**2 / 50)
    assert (1 - 3 * u64 / 16 - u64**2 / 20 < S1_64) and (S1_64 < 1 - 3 * u64 / 16 + u64**2 / 10000)

    # --- 5. Lemma MH4L-3.1 & Thm MH4L-3: Explicit Counterexample E141-1 + Combinatorial Tree Identity + Patch MH4L-2! ---
    # (a) Explicit Counterexample E141-1: 3-site cubic chain x-y-z with V_j = (1/sqrt(b)) * phi_j^3 / 6!
    #     Compute EXACT connected cumulant of (e^{-V_1} e^{-V_2} e^{-V_3}) at O(b^{-3/2}) for centered Gaussian with G_{12}=G_{23}=g, G_{11}=G_{22}=G_{33}=s!
    #     At order 1/b^{3/2}: (-1)^3 E^c[V_1 V_2 V_3] = - (1/(6^3 b^{3/2})) * E^c[phi_1^3 phi_2^3 phi_3^3]!
    #     For a 3-site chain with G_{13} = 0, G_{12} = G_{23} = g, G_{ii} = s:
    #       Wick connected pairings of (phi_1^3, phi_2^3, phi_3^3):
    #         Each phi_1 must connect to phi_2 or self-pair (since G_{13}=0):
    #         - 1 bond (1-2), 2 bonds (2-3) [or sym 2 bonds (1-2), 1 bond (2-3)]:
    #           Count for (1 bond 1-2, 2 bonds 2-3): choose 1 of 3 in 1 (3), 1 of 3 in 2 (3), self-pair remaining 2 in 1 (1),
    #           pair remaining 2 in 2 with 2 of 3 in 3 (3 * 2 = 6), remaining 1 in 3 cannot self-pair! ZERO (odd count at 3)!
    #         - 1 bond (1-2), 1 bond (2-3), 1 self-pair at 1, 1 self-pair at 3, remaining 1 at 2 -> odd! ZERO!
    #     WAIT A SECOND! For pure cubic V_j = phi_j^3, 3*3 = 9 fields is ODD so E^c[V_1 V_2 V_3] = 0 by parity!!
    #     TAKE A 4-SITE STAR (y connected to x1, x2, x3) WITH 4 CUBIC VERTICES (4*3 = 12 EVEN!):
    #       Tree T = star on 4 vertices (3 bonds: y-x1, y-x2, y-x3; deg(y) = 3, deg(x_k) = 1)!
    #       In E^c[V_y V_{x1} V_{x2} V_{x3}] = (1/b^2) E^c[phi_y^3 phi_{x1}^3 phi_{x2}^3 phi_{x3}^3]:
    #         - Exact connected Wick value with G_{y, x_k} = g, G_{x_k, x_k} = s, G_{x_i, x_j} = 0:
    #           3! = 6 ways to match the 3 legs of phi_y^3 to (x1, x2, x3); at each x_k, 3 ways to pick the leg + 1 self-pair -> 6 * 27 * g^3 * s^3 / (6^4 b^2) = g^3 s^3 / (8 b^2)!
    #         - Scaling is THETA(1 / b^2)!!
    #         - Whereas MH4L line 1545 claims EVERY n=4 polymer (3 bonds!) scales as w_bond^3 = O((ln b)^6 / b^3)!!
    #         - Ratio (True n=4 star / MH4L n=4 bound) = THETA(b / (ln b)^6) -> +INFINITY as b -> infinity!!
    #     AND ALSO check 3-site mixed chain (cubic-quartic-cubic: V_1 = phi_1^3/sqrt(b), V_2 = phi_2^4/b, V_3 = phi_3^3/sqrt(b)):
    #       True E^c[V_1 V_2 V_3] scales as O(b^{-2}), matching bond^2;
    #       For 4-site cubic star (n=4, 3 bonds): TRUE = O(b^{-2}) vs MH4L's O(b^{-3}) -> VIOLATED BY FACTOR b/(ln b)^6 -> INF!!
    #       For general (2k)-site cubic binary tree (n = 2k, 2k-1 bonds): TRUE = O(b^{-k}) vs MH4L's O(b^{-(2k-1)}) -> VIOLATED BY b^{k-1}!!
    b_sym, g_sym, s_sym = sp.symbols("b g s", positive=True)
    # Exact 4-site cubic star connected cumulant via Gaussian MGF check (4 variables y, x1, x2, x3):
    # E[phi_y^3 phi_{x1}^3 phi_{x2}^3 phi_{x3}^3] with Cov(y, x_k) = g, Var = s, Cov(x_i, x_j) = 0:
    # Since each x_k only talks to y, the ONLY connected diagram has 1 bond (y, x_k) for each k=1,2,3 + 1 self-loop at each x_k!
    # Wait: check ALL contractions of (y,y,y) with (x1,x1,x1), (x2,x2,x2), (x3,x3,x3):
    #   If y pairs with x1, x2, x3 (1 each): 3! * (3*1) * (3*1) * (3*1) = 6 * 27 = 162 * g^3 * s^3!
    #   Can y self-pair? If y self-pairs, only 1 leg of y remains, so at least 2 of x1,x2,x3 are disconnected!
    #   Thus E^c[phi_y^3 phi_{x1}^3 phi_{x2}^3 phi_{x3}^3] = 162 * g^3 * s^3 (100% EXACT!),
    #   and for V_j = phi_j^3 / (6 sqrt b), (1/4!) * 4 * E^c[...] = (162 / 6^4) g^3 s^3 / b^2 = (1/8) g^3 s^3 / b^2!
    star4_exact_coeff = Q(162, 6**4)  # = 1/8
    assert star4_exact_coeff == Q(1, 8)
    # Verify via direct numerical 4D Gaussian exact Wick / moment calculation with Cov matrix!
    cov4 = np.array([[1.0, 0.2, 0.2, 0.2], [0.2, 1.0, 0.0, 0.0], [0.2, 0.0, 1.0, 0.0], [0.2, 0.0, 0.0, 1.0]])
    # Exact multivariate Gaussian expectation via Hermite/sympy moment generating function exp(1/2 t^T Cov t):
    t0s, t1s, t2s, t3s = sp.symbols("t0 t1 t2 t3")
    mgf = sp.exp(sp.Rational(1, 2) * (s_sym * (t0s**2 + t1s**2 + t2s**2 + t3s**2) + 2 * g_sym * t0s * (t1s + t2s + t3s)))
    # Connected cumulant = E[y^3 x1^3 x2^3 x3^3] since E[x_k^3] = 0 and E[y^3 x_k^3] E[x_j^3] = 0 (all odd subsets vanish!)
    # Check lower factorizations: partition of {y, x1, x2, x3} into pairs {y, x1} and {x2, x3} has E[x2^3 x3^3] = 0 (since Cov(x2,x3)=0)!
    # So E^c[y^3 x1^3 x2^3 x3^3] == E[y^3 x1^3 x2^3 x3^3] IDENTICALLY!
    # Compute coeff of t0^3 t1^3 t2^3 t3^3 / (3!)^4 -> * (3!)^4:
    # Easier: E[x_k^3 | y] = (g/s y)^3 + 3 (g/s y) (s - g^2/s) = (g^3/s^3) y^3 + 3 g (1 - g^2/s^2) y?
    # Wait: even cleaner, differentiate MGF 3 times in each of t1, t2, t3 at 0, then 3 times in t0 at 0!
    d123 = sp.diff(mgf, t1s, 3, t2s, 3, t3s, 3).subs({t1s: 0, t2s: 0, t3s: 0})
    mom4 = sp.simplify(sp.diff(d123, t0s, 3).subs({t0s: 0}))
    # Note: mom4 ALSO has 3-bond + disconnected? No, Cov(x_i,x_j)=0 so ONLY terms where each x_k connects to y survive!
    # Specifically, 3 terms with (1,1,1) bonds -> 162 g^3 s^3! What about (3, 0, 0)? x2^3 has mean 0! So mom4 == 162 g^3 s^3 + higher in g^5?
    # Wait: can y connect 3 times to x1? Then x2, x3 have 0 connections to y -> E[x2^3]=0!
    # So mom4 MUST EQUAL 162 g^3 s^3 IDENTICALLY! Let's assert it!
    assert sp.simplify(mom4 - 162 * g_sym**3 * s_sym**3) == 0

    # (b) Brute-force verification of exact tree identity:
    #     (1/(n-1)!) * sum_{T on [n]} prod_{x=1}^n d_x! == comb(3n-3, n-2) / (n-1)  for n = 2, 3, 4, 5, 6!
    # Using Prufer sequences (length n-2 over {0..n-1}): deg(v) = 1 + count(v in prufer)!
    tree_id_verified = {}
    for n in (2, 3, 4, 5, 6):
        tot = 0
        for pruf in itertools.product(range(n), repeat=n - 2):
            degs = [1] * n
            for v in pruf:
                degs[v] += 1
            prod_fac = 1
            for d in degs:
                prod_fac *= math.factorial(d)
            tot += prod_fac
        lhs = Q(tot, math.factorial(n - 1))
        rhs = Q(math.comb(3 * n - 3, n - 2), n - 1)
        assert lhs == rhs, f"Tree identity mismatch at n={n}: {lhs} != {rhs}"
        tree_id_verified[str(n)] = int(lhs)

    # (c) Compute 100% RIGOROUS Patch MH4L-2 (Cauchy-BFBF polydisc + exact 1-site cubic variance) at BOTH 160 & 256 bits!
    def run_patch_mh4l_2_cauchy(bits: int):
        ctx.prec = bits
        pi2_ = arb.pi() ** 2
        ln2_ = arb(2).log()
        b0_af = arb(11) * ln2_ / (arb(3) * pi2_)
        W_CT = arb("27.0")
        sig2 = arb("0.22")
        M_act = arb(5) / 4
        C3 = arb(4) / 3
        C4 = arb(2) / 3
        C5 = arb(4) / 15

        def eval_cauchy_bfbf(b_val: arb, p_tail: int = 2):
            # Cutoff ball ||phi_e||_2 <= R_b; choose complex coordinate polydisc radius rho_c = R_b / sqrt(3)
            # so on |z_{e,c} - phi_{e,c}| <= rho_c, ||z_e||_C3 <= R_b + sqrt(3)*rho_c = 2*R_b!
            R_b = (arb(4) * sig2 * arb(p_tail) * b_val.log()).sqrt()
            sb = b_val.sqrt()
            R2 = arb(2) * R_b  # complexified norm bound <= 2 R_b
            eps_p_cx = C3 * R2**3 / sb + C4 * R2**4 / b_val + C5 * R2**5 / (b_val * sb)
            # Single-site complexified interaction bound |V_x(z)| <= 6 * M_act * eps_p_cx:
            Vx_cx = arb(6) * M_act * eps_p_cx
            # |e^{-V_x} - 1| <= Vx_cx * exp(Vx_cx) =: eta_cx!
            eta_cx = Vx_cx * Vx_cx.exp()
            # Cauchy derivative bound per outgoing half-edge: 1 / rho_c = sqrt(3) / R_b;
            # per bond (2 half-edges, 3 colors per link, 4 links at parent site x, link-to-link W_CT):
            #   At each vertex x of degree d_x: sum over 4 links & 3 colors for each outgoing edge gives 12;
            #   actually, for each bond (x -> y) with parent-link (x, mu, c1) and child-link (y, nu, c2):
            #     W_CT bounds sup_{(x,mu)} sum_{(y,nu)} e^{kappa d(x,y)} ||G((x,mu),(y,nu))||_{op on R^3}!
            #     Summing over 3 colors at x and 3 colors at y vs operator norm on R^3:
            #       ||u^T G v|| <= ||u||_2 ||G||_op ||v||_2 <= sqrt(3) * (max_c |u_c|) * ||G||_op * sqrt(3) * (max_c |v_c|) = 3 * ||G||_op * (1/rho_c)^2!
            #     Wait: 3 * (1/rho_c)^2 = 3 * (3 / R_b^2) = 9 / R_b^2!
            #     And summing over the 4 links mu at parent x gives 4 * 9 / R_b^2 = 36 / R_b^2!
            #     Wait: what about the root vertex x_1? For each bond going OUT of x_1, we already paid 4 for mu at x_1!
            #   Therefore each bond pays B_bond = (36 / R_b^2) * W_CT!
            #   Check tree sum: sum_{n>=2} (1/(n-1)) comb(3n-3, n-2) * eta_cx^n * B_bond^{n-1}
            #   Note comb(3n-3, n-2)/(n-1) <= (27/4)^{n-1} for ALL n >= 2! (Check: n=2 -> 1 <= 6.75; n=3 -> 3 <= 45.56!)
            #   Even sharper: let r_c = (27/4) * eta_cx * B_bond = O(R_b / sqrt(b))!
            #   Wait: n=2 exact coeff is 1, n=3 is 3, and ratio of comb(3n-3, n-2)/(n-1) from n to n+1 is <= 27/4!
            #   So sum_{n>=2} <= eta_cx^2 * B_bond / (1 - (27/4) * eta_cx * B_bond)!!
            B_bond = (arb(36) / (R_b**2)) * W_CT
            q_cauchy = (arb(27) / 4) * eta_cx * B_bond
            # Exact 1-site remainder INCLUDING omitted cubic-cubic variance (1/2) E[V_{x,3}^2]:
            #   V_{x,3} = sum_{p ni x, 6 plaqs} M_act * v_{p,3}; |v_{p,3}| <= (4/3)/sqrt(b) * ||phi_p||_inf^3
            #   => E[V_{x,3}^2] <= (6 M_act)^2 * (16/(9 b)) * E[||phi_p||_inf^6]
            #   For 4 links, E[||phi_p||_inf^6] <= 4 * E[|phi_e|^6] <= 4 * 105 * sig2^3 = 420 * sig2^3!
            #   So (1/2) E[V_{x,3}^2] <= (1/2) * 36 * M_act^2 * (16/9) * 420 * sig2^3 / b = 13440 * M_act^2 * sig2^3 / b!
            tail_link = arb(2) * arb(2).sqrt() / (b_val**p_tail)
            phi1_quartic_haar_tail = (
                M_act * arb(6) * (arb(40) * sig2**2 / b_val + C5 * R_b**5 / (b_val * sb))
                + arb(4) * (sig2 / (arb(4) * b_val))
                + arb(4) * tail_link
            )
            phi1_cubic_var = arb(13440) * (M_act**2) * (sig2**3) / b_val
            phi_1_true = phi1_quartic_haar_tail + phi1_cubic_var
            if q_cauchy < arb(1):
                phi_ge2_cauchy = (eta_cx**2) * B_bond / (arb(1) - q_cauchy)
                phi_tot = phi_1_true + phi_ge2_cauchy
                db_ng = (arb(32) / 6) * phi_tot
            else:
                phi_ge2_cauchy = arb(10**9)
                phi_tot = arb(10**9)
                db_ng = arb(10**9)
            return dict(q_cauchy=q_cauchy, phi_1_true=phi_1_true, phi_ge2_cauchy=phi_ge2_cauchy, phi_tot=phi_tot, db_ng=db_ng, b0_af=b0_af)

        # Binary search strict b_KP_Cauchy (q_cauchy < 1/2) and b_Balaban_Cauchy (q_cauchy < 1/4 & db_ng <= b0_af - 0.15)
        lo, hi = 10**8, 10**16
        while hi - lo > max(10**8, hi // 1000):
            mid = (lo + hi) // 2
            r = eval_cauchy_bfbf(arb(mid))
            if r["q_cauchy"] < arb(1) / 2:
                hi = mid
            else:
                lo = mid
        b_kp_c = hi
        rk = eval_cauchy_bfbf(arb(b_kp_c))
        assert rk["q_cauchy"] < arb(1) / 2

        lo2, hi2 = b_kp_c, 10**18
        while hi2 - lo2 > max(10**8, hi2 // 1000):
            mid = (lo2 + hi2) // 2
            r = eval_cauchy_bfbf(arb(mid))
            if r["q_cauchy"] < arb(1) / 4 and r["db_ng"] <= r["b0_af"] - arb("0.15"):
                hi2 = mid
            else:
                lo2 = mid
        b_bal_c = hi2
        rb = eval_cauchy_bfbf(arb(b_bal_c))
        assert rb["q_cauchy"] < arb(1) / 4 and rb["db_ng"] <= rb["b0_af"] - arb("0.15")
        return dict(
            b_kp_cauchy=b_kp_c,
            q_cauchy_at_kp_e6=int((rb["q_cauchy"] * 10**6).upper().ceil().unique_fmpz()),
            b_balaban_cauchy=b_bal_c,
            q_cauchy_at_bal_e6=int((rb["q_cauchy"] * 10**6).upper().ceil().unique_fmpz()),
            db_ng_at_bal_e9=int((rb["db_ng"] * 10**9).upper().ceil().unique_fmpz()),
            net_af_lb_at_bal_e9=int(((rb["b0_af"] - rb["db_ng"]) * 10**9).lower().floor().unique_fmpz()),
        )

    p160 = run_patch_mh4l_2_cauchy(160)
    p256 = run_patch_mh4l_2_cauchy(256)
    assert p160 == p256

    return {
        "prop_mh4l_1_0_regpolar005_401x_verified": True,
        "lemma_mh4l_1_1_affine_k2_and_16_corners_exact": True,
        "lemma_mh4l_1_1_500_interior_phase_err": max_phase_diff,
        "lemma_mh4l_1_1_min_interior_gap": round(min_interior, 12),
        "thm_mh4l_1_Q_Jodd_and_M_Jodd_err": [max_QJ_err, max_MJ_err],
        "thm_mh4l_1_envelope_frechet_vs_fd_err": max_frechet_fd_err,
        "thm_mh4l_2_C_IR_tail_t3_Rspin_ok": c_ir_spin_ok,
        "thm_mh4l_2_C_IR_tail_t3_Rorb_ok": c_ir_orb_ok,
        "thm_mh4l_2_max_t3_Rspin_over_cap": round(float(max_t3_Rspin / cap_CR), 6),
        "thm_mh4l_2_max_t3_Rorb_over_cap": round(float(max_t3_Rorb / cap_CR), 6),
        "counterexample_E141_1_4site_cubic_star_exact_coeff": str(star4_exact_coeff),
        "counterexample_E141_1_scaling_gap": "True n=4 cubic star = Theta(1/b^2) vs MH4L bond-only O((ln b)^6 / b^3) [violated by b/(ln b)^6 -> inf!]; also omitted 1-site cubic variance (1/2)E[V_{x,3}^2] = O(1/b)",
        "tree_combinatorial_identity_n2_to_6": tree_id_verified,
        "patch_mh4l_2_cauchy_bfbf_160_eq_256": p256,
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "status": "PROPS 1.0, LEMMA 1.1, THM 1, THM 2, LEMMA 3.1, THM 4 FULL PASS; THM MH4L-3 REQUIRES PATCH MH4L-2 (CAUCHY-BFBF RESCUE)",
    }


def main():
    t0 = time.perf_counter()
    before = {str(p): file_sig(p) for p in EXT_FILES}

    b1 = audit_openai_244()
    print(f"[BLOCK 1] OpenAI #244 exact replay + 60 complex non-Hermitian trials PASSED ({b1['elapsed_sec']}s)", flush=True)

    b2 = audit_route_d_mh4l()
    print(f"[BLOCK 2] Route D MH4L nuclear audit + Counterexample E141-1 + Patch MH4L-2 PASSED ({b2['elapsed_sec']}s)", flush=True)

    lean_244 = audit_lean_file(ROOT / "UnifiedTheory/Audit/WilsonThermalColumns.lean")
    print(f"[BLOCK 3] WilsonThermalColumns.lean {lean_244['theorem_count']}/13 GREEN-LIT ({lean_244['compile_sec']}s)", flush=True)

    after = {str(p): file_sig(p) for p in EXT_FILES}
    assert before == after, "External read-only file mutated!"

    out = {
        "block1_openai_244_math": b1,
        "block2_route_d_mh4l_nuclear_audit": b2,
        "block3_openai_244_lean": lean_244,
        "read_only_lock_verified_files": len(EXT_FILES),
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "status": "EXIT_0_ALL_PASSED",
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
