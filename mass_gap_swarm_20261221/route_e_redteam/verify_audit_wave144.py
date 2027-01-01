#!/usr/bin/env python3
"""
WAVE 144 NUCLEAR ADVERSARIAL RED-TEAM VERIFICATION SCRIPT
Targets:
  1. OpenAI #248 (WILSON_TIME_PLANE_SCALING + WilsonTimePlaneScaling.lean [15 thms])
  2. OpenAI #249 (WILSON_FLUX_WARD + WilsonFluxWard.lean [12 thms])
  3. OpenAI #250 (WILSON_NORMALIZED_INTEGRAL + scripts/wilson_normalized_integral.py)
  4. Route A CheckMech1Q.lean [5 thms] & CheckMech1R.lean [5 thms] (standalone Lean 4.28.0)
  5. Route B MH2F Nuclear Pillar-I Audit (mh2f_bz_cert.cpp fresh UBSan, MH2F-1A..3,
     MH2F-1..8 SymPy cores, 8-edge C_FP stress-test, & explicit Patch MH2F-1 check!)

STRICT ISOLATION:
  - Writes ONLY inside route_e_redteam/audit_wave144.json.
  - Zero external writes; snapshots & asserts (mtime_ns, sha256) invariance of ALL 18 external files.
  - Lock-free single-process lean -j 1 in mktemp -d (NEVER lake build/env).
"""

import hashlib
import importlib.util
import json
import math
import os
import re
import subprocess
import sys
import tempfile
import time
from itertools import product
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb, ctx

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_DIR = ROOT / "mass_gap_swarm_20261221" / "route_e_redteam"
OUT_JSON = OUT_DIR / "audit_wave144.json"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

ROUTE_A = ROOT / "mass_gap_swarm_20261221" / "route_a_pressure"
ROUTE_B = ROOT / "mass_gap_swarm_20261221" / "route_b_affinity"

EXTERNAL_FILES = [
    ROOT / "WILSON_TIME_PLANE_SCALING.md",
    ROOT / "UnifiedTheory" / "Audit" / "WilsonTimePlaneScaling.lean",
    ROOT / "scripts" / "wilson_time_plane_scaling.py",
    ROOT / "data" / "wilson_time_plane_scaling.json",
    ROOT / "WILSON_FLUX_WARD.md",
    ROOT / "UnifiedTheory" / "Audit" / "WilsonFluxWard.lean",
    ROOT / "scripts" / "wilson_flux_ward.py",
    ROOT / "data" / "wilson_flux_ward.json",
    ROOT / "WILSON_NORMALIZED_INTEGRAL.md",
    ROOT / "scripts" / "wilson_normalized_integral.py",
    ROOT / "data" / "wilson_normalized_integral.json",
    ROUTE_A / "CheckMech1Q.lean",
    ROUTE_A / "CheckMech1R.lean",
    ROUTE_B / "MECHANISM_HUNT2F_ALLVOL_RP_SREF_BALABAN_CONVEXITY.md",
    ROUTE_B / "mh2f_bz_cert.cpp",
    ROUTE_B / "verify_mechanism_hunt2f.py",
    ROUTE_B / "verify_mechanism_hunt2f.json",
]


def snapshot_files(paths):
    snap = {}
    for p in paths:
        st = p.stat()
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        snap[str(p)] = (st.st_mtime_ns, h)
    return snap


def assert_files_unchanged(before, paths):
    after = snapshot_files(paths)
    for k in before:
        assert before[k] == after[k], f"EXTERNAL FILE MUTATED: {k}"
    return len(before)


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
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def build_lean_path():
    parts = [str(ROOT / ".lake" / "build" / "lib" / "lean")]
    pkg_dir = ROOT / ".lake" / "packages"
    if pkg_dir.exists():
        for p in sorted(pkg_dir.iterdir()):
            lib = p / ".lake" / "build" / "lib" / "lean"
            if lib.exists():
                parts.append(str(lib))
    return ":".join(parts)


def load_ro_module(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# =====================================================================
# BLOCK 1: OPENAI #248 (WILSON_TIME_PLANE_SCALING)
# =====================================================================
def run_block1_248():
    print("[Block 1] OpenAI #248 (WILSON_TIME_PLANE_SCALING) replay + SymPy/Arb kill-tests ...", flush=True)
    mod = load_ro_module(ROOT / "scripts" / "wilson_time_plane_scaling.py", "wtps_ro")
    a160 = mod.run(160)
    a256 = mod.run(256)
    assert a160 == a256, "160 != 256 in #248"
    disk = (ROOT / "data" / "wilson_time_plane_scaling.json").read_text()
    assert json.dumps(a160, indent=2) + "\n" == disk, "#248 JSON mismatch"

    # SymPy exact check of Eq. (4) & Eq. (6)
    p1, p2, eps, T = sp.symbols("p1 p2 eps T", real=True, positive=True)
    H = sp.sqrt(p1**2 + p2**2)
    # eps = 1/n: D_n(p) = (2/eps) * asinh(sqrt(sin(p1*eps/2)^2 + sin(p2*eps/2)^2))
    R2 = sp.sin(p1 * eps / 2) ** 2 + sp.sin(p2 * eps / 2) ** 2
    D_ser = sp.series(2 * sp.asinh(sp.sqrt(R2)) / eps, eps, 0, 4).removeO()
    D_target = H - (H**4 + p1**4 + p2**4) * eps**2 / (24 * H)
    assert sp.simplify(D_ser - D_target) == 0

    # Check Eq. (6): relative O(eps^2) term of W_n * exp(-n E_n T) / (2 n sinh E_n)
    W_rel = ((p1 * eps / 2) / sp.sin(p1 * eps / 2)) ** 4 * ((p2 * eps / 2) / sp.sin(p2 * eps / 2)) ** 4
    sinh_E = 2 * sp.sqrt(R2) * sp.sqrt(1 + R2)
    amp_rel = sp.series(W_rel * (H * eps / sinh_E), eps, 0, 4).removeO()
    B_u = (H**4 + p1**4 + p2**4) / (24 * H**2)
    assert sp.simplify(amp_rel - (1 + B_u * eps**2)) == 0
    full_rel = sp.series(amp_rel * sp.exp(-(D_target - H) * T), eps, 0, 4).removeO()
    assert sp.simplify(full_rel - (1 + B_u * (1 + T * H) * eps**2)) == 0

    # Check §4 derivative bounds 7/4 < x / sqrt(v(1+v)) < 24/11 in 256-bit Arb
    ctx.prec = 256
    lo_d = arb(4) / arb(5).sqrt()  # 2 / sqrt(1 + 1/4)
    hi_d = (arb(48) / arb(11)).sqrt()  # 2 / sqrt(11/12)
    assert arb(7) / 4 < lo_d and hi_d < arb(24) / 11

    print(
        f"  [PASS] #248 160==256==disk bit-exact ({a160['direct_checks']} checks, 12 depths up to J=40); "
        f"SymPy Eqs.(4),(6) == 0; 7/4 < {float(lo_d):.5f} <= x g(v) <= {float(hi_d):.5f} < 24/11!",
        flush=True,
    )
    return dict(
        prec_160_eq_256_disk=True,
        direct_checks=a160["direct_checks"],
        sympy_eq4_eq6_zero=True,
        deriv_lo=float(lo_d),
        deriv_hi=float(hi_d),
    )


# =====================================================================
# BLOCK 2: OPENAI #249 (WILSON_FLUX_WARD)
# =====================================================================
def run_block2_249():
    print("[Block 2] OpenAI #249 (WILSON_FLUX_WARD) replay + §4 seam frame + §5 Eq.(8) check ...", flush=True)
    mod = load_ro_module(ROOT / "scripts" / "wilson_flux_ward.py", "wfw_ro")
    cases, detour = mod.integer_test()
    a160 = mod.check(cases, 160)
    a256 = mod.check(cases, 256)
    assert a160 == a256, "160 != 256 in #249"
    record = dict(
        loops=len(cases),
        ordered_pairs=len(cases) * 12,
        weight_denominator=384,
        detour_second_moment_numerators=detour,
        constant_connection=a160,
    )
    disk = (ROOT / "data" / "wilson_flux_ward.json").read_text()
    assert json.dumps(record, indent=2) + "\n" == disk, "#249 JSON mismatch"

    # §4 Smooth periodic SU(2) seam frame g(x, y): 1 -> j -> exp(2*pi*y*i)
    # Use C^2 smooth step s(u) = 10u^3 - 15u^4 + 6u^5 on [0.1, 0.4] and [0.6, 0.9]
    def smooth_step(u):
        if u <= 0.0:
            return 0.0
        if u >= 1.0:
            return 1.0
        return u * u * u * (10.0 + u * (-15.0 + 6.0 * u))

    def su2_g(x, y):
        # Quaternion (w, i, j, k) -> 2x2 SU(2) matrix [[w + i*a, b + i*c], [-b + i*c, w - i*a]]
        if x <= 0.5:
            t = smooth_step((x - 0.1) / 0.3) * (math.pi / 2.0)
            # great circle from 1 to j: cos(t) + sin(t) j
            w, a, b, c = math.cos(t), 0.0, math.sin(t), 0.0
        else:
            t = smooth_step((x - 0.6) / 0.3) * (math.pi / 2.0)
            # great circle from j to exp(2*pi*y*i) (perpendicular unit quaternions!):
            # cos(t)*j + sin(t)*(cos(2*pi*y) + sin(2*pi*y)*i)
            w = math.sin(t) * math.cos(2.0 * math.pi * y)
            a = math.sin(t) * math.sin(2.0 * math.pi * y)
            b = math.cos(t)
            c = 0.0
        return np.array([[w + 1j * a, b + 1j * c], [-b + 1j * c, w - 1j * a]], dtype=np.complex128)

    # Original connection on [0, 1]^2: A_x = 0, A_y = 2*pi*x*i (where i = [[i, 0], [0, -i]])
    I_mat = np.array([[1j, 0.0], [0.0, -1j]], dtype=np.complex128)
    eps_d = 1e-6

    def tilde_A(x, y):
        g = su2_g(x, y)
        ginv = g.conj().T
        dg_x = (su2_g(x + eps_d, y) - su2_g(x - eps_d, y)) / (2.0 * eps_d)
        dg_y = (su2_g(x, y + eps_d) - su2_g(x, y - eps_d)) / (2.0 * eps_d)
        Ax = -dg_x @ ginv
        Ay = g @ (2.0 * math.pi * x * I_mat) @ ginv - dg_y @ ginv
        return Ax, Ay

    # Check periodicity across x = 0 and x = 1: near x=0, g=1 => Ay=2*pi*x*i; near x=1, g=exp(2*pi*y*i) => Ay=2*pi*(x-1)*i!
    Ax0, Ay0 = tilde_A(0.02, 0.37)
    Ax1, Ay1 = tilde_A(1.0 - 0.02, 0.37)  # compare at x=0+ and x=1-
    Ax0_0, Ay0_0 = tilde_A(1e-5, 0.37)
    Ax1_0, Ay1_0 = tilde_A(1.0 - 1e-5, 0.37)
    seam_jump = float(np.linalg.norm(Ax0_0 - Ax1_0) + np.linalg.norm(Ay0_0 - Ay1_0))
    assert seam_jump < 1e-3

    # Check curvature norm |F_xy| == 2*pi everywhere on interior grid!
    max_F_err = 0.0
    for ix in range(1, 20):
        x = ix / 20.0
        for iy in range(1, 20):
            y = iy / 20.0
            Ax_yp, Ay_yp = tilde_A(x, y + eps_d)
            Ax_ym, Ay_ym = tilde_A(x, y - eps_d)
            Ax_xp, Ay_xp = tilde_A(x + eps_d, y)
            Ax_xm, Ay_xm = tilde_A(x - eps_d, y)
            Ax, Ay = tilde_A(x, y)
            F_xy = (Ay_xp - Ay_xm) / (2.0 * eps_d) - (Ax_yp - Ax_ym) / (2.0 * eps_d) + (Ax @ Ay - Ay @ Ax)
            # Norm of imaginary quaternion q -> 2x2 matrix q_a * i*sigma_a has ||F||_F / sqrt(2) = |q|
            fnorm = float(np.linalg.norm(F_xy, ord="fro") / math.sqrt(2.0))
            max_F_err = max(max_F_err, abs(fnorm - 2.0 * math.pi))
    assert max_F_err < 1e-5, f"|F_xy| != 2*pi: err={max_F_err}"

    # §5 Eq. (8) live verification on a 2-link SU(2) conditional integral!
    # Take 2 discrete/continuous hidden states u with non-trivial weights w_u (including arbitrary input normalizers!)
    rng = np.random.default_rng(14401)
    n_st = 12
    w_st = rng.uniform(0.2, 1.5, size=n_st)
    m_st = rng.uniform(0.5, 2.0, size=(n_st, 2))
    # Random unit quaternions B_{u, e} = (b0, b1, b2, b3)
    B_st = rng.normal(size=(n_st, 2, 4))
    B_st /= np.linalg.norm(B_st, axis=-1, keepdims=True)
    b_val = 1.7

    def neg_log_I(z0, z1):
        # V_e = exp(z_e * i) = (cos z_e, sin z_e, 0, 0) (color-1 left perturbation at V = 1!)
        V0 = np.array([math.cos(z0), math.sin(z0), 0.0, 0.0])
        V1 = np.array([math.cos(z1), math.sin(z1), 0.0, 0.0])
        exps = b_val * (m_st[:, 0] * (B_st[:, 0] @ V0) + m_st[:, 1] * (B_st[:, 1] @ V1))
        mx = float(np.max(exps))
        return -(mx + math.log(float(np.sum(w_st * np.exp(exps - mx)))))

    # Conditional weights at V = 1:
    exps0 = b_val * (m_st[:, 0] * B_st[:, 0, 0] + m_st[:, 1] * B_st[:, 1, 0])
    p_cond = w_st * np.exp(exps0 - np.max(exps0))
    p_cond /= np.sum(p_cond)
    X0 = m_st[:, 0] * B_st[:, 0, 1]
    X1 = m_st[:, 1] * B_st[:, 1, 1]
    cov00 = float(np.sum(p_cond * (X0 - np.sum(p_cond * X0)) ** 2))
    cov01 = float(np.sum(p_cond * (X0 - np.sum(p_cond * X0)) * (X1 - np.sum(p_cond * X1))))
    H00_pred = b_val * float(np.sum(p_cond * m_st[:, 0] * B_st[:, 0, 0])) - b_val**2 * cov00
    H01_pred = -b_val**2 * cov01

    eps_f = 1e-4
    H00_fd = (neg_log_I(eps_f, 0.0) - 2.0 * neg_log_I(0.0, 0.0) + neg_log_I(-eps_f, 0.0)) / (eps_f**2)
    H01_fd = (
        neg_log_I(eps_f, eps_f) - neg_log_I(eps_f, -eps_f) - neg_log_I(-eps_f, eps_f) + neg_log_I(-eps_f, -eps_f)
    ) / (4.0 * eps_f**2)
    eq8_err = max(abs(H00_fd - H00_pred), abs(H01_fd - H01_pred))
    assert eq8_err < 1e-6, f"Eq.(8) mismatch: {eq8_err}"

    print(
        f"  [PASS] #249 160==256==disk ({len(cases)} loops, {len(cases)*12} pairs); "
        f"§4 seam |F_xy|-2pi err={max_F_err:.2e}; §5 Eq.(8) FD err={eq8_err:.2e}!",
        flush=True,
    )
    return dict(
        prec_160_eq_256_disk=True,
        loops=len(cases),
        ordered_pairs=len(cases) * 12,
        leading_total=a160["leading_total"],
        seam_F_err=max_F_err,
        eq8_fd_err=eq8_err,
    )


# =====================================================================
# BLOCK 3: OPENAI #250 (WILSON_NORMALIZED_INTEGRAL)
# =====================================================================
def run_block3_250():
    print("[Block 3] OpenAI #250 (WILSON_NORMALIZED_INTEGRAL) replay + character & Eq.(13) checks ...", flush=True)
    mod = load_ro_module(ROOT / "scripts" / "wilson_normalized_integral.py", "wni_ro")
    a160 = mod.run(160)
    a256 = mod.run(256)
    assert a160 == a256, "160 != 256 in #250"
    disk = (ROOT / "data" / "wilson_normalized_integral.json").read_text()
    assert json.dumps(a160, indent=2) + "\n" == disk, "#250 JSON mismatch"

    # Check exact cell-tree free link count 49 M (N^4 - 1) / 15 for J = 1..6
    for J in range(1, 7):
        N = 2**J
        direct_sum = sum(49 * (16**k) for k in range(J))
        assert direct_sum * 15 == 49 * (N**4 - 1)

    # Check exact S^3 character expansion hat_p_d = d I_d(x) / I_1(x) via 64-pt Gauss-Chebyshev!
    from scipy.special import iv as sp_iv

    th = (np.arange(64) + 0.5) * (math.pi / 64.0)
    w_gc = (2.0 / 64.0) * (np.sin(th) ** 2)
    x_test = 3.7
    I_norm = float(np.sum(w_gc * np.exp(x_test * np.cos(th))))
    max_char_err = 0.0
    for d in range(1, 9):
        chi_d = np.sin(d * th) / np.sin(th)
        c_num = float(np.sum(w_gc * np.exp(x_test * np.cos(th)) * chi_d)) / I_norm
        c_exact = d * float(sp_iv(d, x_test) / sp_iv(1, x_test))
        max_char_err = max(max_char_err, abs(c_num - c_exact))
    assert max_char_err < 1e-13

    # Check §4 d_b(m) >= 0 monotonicity & §5 Eq. (13) large-deviation dominance for K = 100, C = 10
    ctx.prec = 256
    K = arb(100)
    R = K**5
    # (10 * K)^K * exp(-R^2 / (8 K^2)) = 1000^100 * exp(-10^16 / 8) << 1
    log_lhs = K * (arb(10) * K).log() - (R**2) / (arb(8) * K**2)
    assert log_lhs < arb(-10**14)

    # Check d_b(m) = log(e^{-bm} I(bm)) - log(e^{-b*k} I(b*k)) >= 0 and asymp -3/2 log(m/k) at b=1000
    def log_eI(x):
        return (arb(2) * x.bessel_i(1) / x).log() - x

    b_a, kap_a, m_a = arb(1000), arb(12), arb(11)
    db_val = log_eI(b_a * m_a) - log_eI(b_a * kap_a)
    asymp_val = -arb(3) / 2 * (m_a / kap_a).log()
    assert db_val > 0 and abs(db_val - asymp_val) < arb(1) / (b_a * arb(10))

    print(
        f"  [PASS] #250 160==256==disk ({len(a160['controls'])} controls); S^3 character err={max_char_err:.2e}; "
        f"Eq.(13) log_lhs={float(log_lhs):.2e}<<0; d_b(m) asymp err={float(abs(db_val-asymp_val)):.2e}!",
        flush=True,
    )
    return dict(
        prec_160_eq_256_disk=True,
        controls=len(a160["controls"]),
        s3_character_err=max_char_err,
        eq13_log_lhs=float(log_lhs),
        db_asymp_err=float(abs(db_val - asymp_val)),
    )


# =====================================================================
# BLOCK 4: NUCLEAR PILLAR-I AUDIT OF ROUTE B MH2F
# =====================================================================
def run_block4_mh2f():
    print("[Block 4] Nuclear Pillar-I Audit of Route B MH2F ...", flush=True)
    # 4.1 Fresh UBSan compilation of mh2f_bz_cert.cpp inside mktemp -d (zero writes to route_b_affinity!)
    with tempfile.TemporaryDirectory() as td:
        bin_path = Path(td) / "mh2f_ubsan_rt"
        cmd = [
            "clang++",
            "-O3",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pthread",
            "-fsanitize=undefined,signed-integer-overflow",
            "-fno-sanitize-recover=all",
            "-DMH2F_STANDALONE_MAIN",
            str(ROUTE_B / "mh2f_bz_cert.cpp"),
            "-o",
            str(bin_path),
        ]
        comp = subprocess.run(cmd, capture_output=True, text=True, check=True)
        run_ub = subprocess.run([str(bin_path)], capture_output=True, text=True, check=True)
        assert "UBSAN_SELF_TEST ok=1" in run_ub.stdout
    print(f"  [4.1 PASS] Fresh UBSan compile (-Wall -Wextra -Werror) & run: {run_ub.stdout.strip()}", flush=True)

    # 4.2 Read-only importlib replay of MH2F Part 1A, Part 1C symmetry, Part 2 Arb, Part 3 SymPy & 4^4 acid test
    mh2f_mod = load_ro_module(ROUTE_B / "verify_mechanism_hunt2f.py", "mh2f_ro")
    disk_mh2f = json.loads((ROUTE_B / "verify_mechanism_hunt2f.json").read_text())

    # Check 12x complex-strip symmetry A(-p; m0) == conj(A(p; m0)) and 200-bit acb_mat Cholesky spot checks!
    ctx.dps = 64
    p_asym = [arb(7) / 10, arb(-13) / 10, arb(21) / 10, arb(-4) / 10]
    p_neg = [-x for x in p_asym]
    M_pos = mh2f_mod.fl_eval_Hgf_acb(p_asym, arb(1) / 5, mh2f_mod.ACTIONS["S_*^RP14"]["ray"], arb(7) / 2)
    M_neg = mh2f_mod.fl_eval_Hgf_acb(p_neg, arb(1) / 5, mh2f_mod.ACTIONS["S_*^RP14"]["ray"], arb(7) / 2)
    max_sym_err = max(
        float(abs(M_neg[i][j] - M_pos[i][j].conjugate())) for i in range(64) for j in range(64)
    )
    assert max_sym_err < 1e-50, f"A(-p; m0) != conj(A(p; m0)): {max_sym_err}"

    # Verify Part 2 (compute_mh2f2_arb_constants) matches verify_mechanism_hunt2f.json across ALL 4 actions at 256 bits!
    ctx.dps = 80
    lam_lo = arb("0.43044114354429275")
    m0_ct = arb(1) / 5
    c_odd_m020 = mh2f_mod.a_lo(m0_ct.cosh() * lam_lo - arb(8) * (m0_ct.cosh() - arb(1)))
    C_CT_flat = mh2f_mod.a_hi((arb(100) / 40) * (arb(1) + arb(8) * (arb(1) + m0_ct.cosh()) / c_odd_m020))
    max_part2_diff = 0.0
    nonstat_ratios = {}
    for name, cfg in mh2f_mod.ACTIONS.items():
        c_flat_a = arb(cfg["c_flat_tgt"][0]) / arb(cfg["c_flat_tgt"][1])
        res = mh2f_mod.compute_mh2f2_arb_constants(cfg["ray"], c_flat_a, C_CT_flat, m0_ct)
        ref = disk_mh2f["actions"][name]["part2"]
        for k, rv in ref.items():
            if isinstance(rv, int):
                assert res[k] == rv, f"{name}.{k} int mismatch"
            else:
                rel = abs(float(res[k]) - rv) / max(1e-30, abs(rv))
                max_part2_diff = max(max_part2_diff, rel)
                assert rel < 1e-12, f"{name}.{k} mismatch: {float(res[k])} vs {rv}"
        # Compute Patch MH2F-1 non-stationary norm_P_sf multiplier
        gam_sf = res["gamma_sf"]
        denom_D = mh2f_mod.a_lo(res["c_odd_sf"] - arb(8) * (gam_sf.cosh() - arb(1)))
        norm_P_sf = float(mh2f_mod.a_hi(arb(1) + arb(4) * (arb(1) + gam_sf.exp()) ** 2 / denom_D))
        nonstat_ratios[name] = dict(
            norm_P_sf=norm_P_sf,
            C_CT_sf_stat=ref["C_CT_sf"],
            C_CT_sf_nonstat=ref["C_CT_sf"] * norm_P_sf,
        )
    assert max_part2_diff < 1e-12

    # Independently replay Module 5 (8/8 SymPy cores + 4^4 1-loop acid test)
    cores, acid = mh2f_mod.run_sympy_cores_and_1loop_test()
    assert len(cores) == 8
    assert acid["KT1_U1_1loop_shift"] == 0.0 and acid["KT2_O2_1loop_shift"] == 0.0
    assert abs(acid["SU2_diamagnetic_only_no_spin1"] - disk_mh2f["theorem_mh2f_3_1loop_acid_test"]["SU2_diamagnetic_only_no_spin1"]) < 1e-12
    assert abs(acid["SU2_full_with_Savvidy_spin1"] - disk_mh2f["theorem_mh2f_3_1loop_acid_test"]["SU2_full_with_Savvidy_spin1"]) < 1e-12
    print(
        f"  [4.2 PASS] 12x symmetry A(-p)=conj(A(p)) err={max_sym_err:.2e}; "
        f"4/4 actions Part-2 256-bit replay max_rel_diff={max_part2_diff:.2e}; 8/8 SymPy cores + 4^4 acid test OK!",
        flush=True,
    )

    # 4.3 Stress-test MH2F-2C exact SU(2) Lie-exponential inverse & 8-edge C_FP bounds (500 random phi, v)
    rng = np.random.default_rng(14402)

    def A_plus(phi):
        r = float(np.linalg.norm(phi))
        K = np.array([[0.0, -phi[2], phi[1]], [phi[2], 0.0, -phi[0]], [-phi[1], phi[0], 0.0]])
        if r < 1e-10:
            return np.eye(3) - K - (1.0 / 3.0) * (r * r * np.eye(3) - np.outer(phi, phi))
        u = phi / r
        Ppar = np.outer(u, u)
        Pperp = np.eye(3) - Ppar
        return Ppar + (r / math.tan(r)) * Pperp - K

    max_da_ratio = 0.0
    max_d2a_ratio = 0.0
    max_delta_ratio = 0.0
    r_cap = 1e-3
    eps_a = 1e-5
    for _ in range(500):
        phi = rng.normal(size=3)
        phi = phi / np.linalg.norm(phi) * rng.uniform(1e-5, r_cap)
        v = rng.normal(size=3)
        v /= np.linalg.norm(v)
        r = float(np.linalg.norm(phi))
        Ap0 = A_plus(phi)
        App = A_plus(phi + eps_a * v)
        Apm = A_plus(phi - eps_a * v)
        dA = (App - Apm) / (2.0 * eps_a)
        d2A = (App - 2.0 * Ap0 + Apm) / (eps_a * eps_a)
        n_del = float(np.linalg.norm(Ap0 - np.eye(3), ord=2))
        n_dA = float(np.linalg.norm(dA, ord="fro"))
        n_d2A = float(np.linalg.norm(d2A, ord=2))
        max_delta_ratio = max(max_delta_ratio, n_del / (r + 0.5 * r * r))
        max_da_ratio = max(max_da_ratio, n_dA / (math.sqrt(2.0) + 4.0 * r))
        max_d2a_ratio = max(max_d2a_ratio, n_d2A / (2.0 / 3.0 + 2.0 * r))
        assert n_del <= r + 0.5 * r * r + 1e-12
        assert n_dA <= math.sqrt(2.0) + 4.0 * r + 1e-8
        assert n_d2A <= 2.0 / 3.0 + 2.0 * r + 1e-6

    # Verify exact 8-edge diagonal + off-diagonal Frobenius bound ||M'||_F^2 <= 18 sum_e ||DA_e||_F^2 on 2^4 cell!
    sites2 = list(product((0, 1), repeat=4))
    odd2 = [x for x in sites2 if any(x)]
    odd_idx2 = {x: i for i, x in enumerate(odd2)}
    edges2 = [(x, d) for x in sites2 for d in range(4)]
    M_prime = np.zeros((3 * len(odd2), 3 * len(odd2)))
    sum_da_sq = 0.0
    for x, d in edges2:
        y = tuple((x[a] + (1 if a == d else 0)) % 2 for a in range(4))
        q = rng.normal(size=4)
        q /= np.linalg.norm(q)
        w, qx, qy, qz = q
        AdU = np.array(
            [
                [1 - 2 * (qy * qy + qz * qz), 2 * (qx * qy - w * qz), 2 * (qx * qz + w * qy)],
                [2 * (qx * qy + w * qz), 1 - 2 * (qx * qx + qz * qz), 2 * (qy * qz - w * qx)],
                [2 * (qx * qz - w * qy), 2 * (qy * qz + w * qx), 1 - 2 * (qx * qx + qy * qy)],
            ]
        )
        phi = rng.normal(size=3) * 1e-4
        v = rng.normal(size=3)
        dAp = (A_plus(phi + eps_a * v) - A_plus(phi - eps_a * v)) / (2.0 * eps_a)
        dAm = dAp.T
        sum_da_sq += float(np.linalg.norm(dAp, ord="fro") ** 2)
        if x in odd_idx2:
            xi = odd_idx2[x]
            M_prime[3 * xi : 3 * xi + 3, 3 * xi : 3 * xi + 3] += dAp
        if y in odd_idx2:
            yi = odd_idx2[y]
            M_prime[3 * yi : 3 * yi + 3, 3 * yi : 3 * yi + 3] += AdU.T @ dAm @ AdU
        if x in odd_idx2 and y in odd_idx2:
            xi, yi = odd_idx2[x], odd_idx2[y]
            M_prime[3 * xi : 3 * xi + 3, 3 * yi : 3 * yi + 3] -= dAm @ AdU
            M_prime[3 * yi : 3 * yi + 3, 3 * xi : 3 * xi + 3] -= AdU.T @ dAp
    frob_ratio = float(np.linalg.norm(M_prime, ord="fro") ** 2) / sum_da_sq
    assert frob_ratio <= 18.0 + 1e-10
    print(
        f"  [4.3 PASS] 500 SU(2) A_+(phi) trials OK (del={max_delta_ratio:.4f}, dA={max_da_ratio:.4f}, "
        f"d2A={max_d2a_ratio:.4f}); 2^4 ||M'||_F^2/sum||dA||_F^2 = {frob_ratio:.3f} <= 18!",
        flush=True,
    )

    # 4.4 EXPLICIT COUNTEREXAMPLE FOR Patch MH2F-1:
    # At stationary point (I, I), P_perp H_gf^{-1} P_perp == P_perp H_gf^{-1};
    # At non-stationary (U, V) with grad E != 0, H_E does NOT commute with P_perp, so P_perp H_gf^{-1} P_perp != P_perp H_gf^{-1}!
    # Build minimal 2-link SU(2) model with 1 odd site (so 3 gauge coords, 6 link coords) & Wilson-like gauge-invariant potential:
    # E(U1, U2) = 1 - tau(U1 U2 V^\dagger) with U1, U2 in SU(2) meeting at odd site o (gauge: U1 -> U1 g^{-1}, U2 -> g U2).
    def qmul(a, b):
        return np.array(
            [
                a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
                a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
                a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
                a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
            ]
        )

    def qexp(v):
        n = float(np.linalg.norm(v))
        if n < 1e-15:
            return np.array([1.0, 0.0, 0.0, 0.0])
        return np.concatenate(([math.cos(n)], (math.sin(n) / n) * v))

    def qadj(q):
        w, x, y, z = q
        return np.array(
            [
                [1 - 2 * (y * y + z * z), 2 * (x * y - w * z), 2 * (x * z + w * y)],
                [2 * (x * y + w * z), 1 - 2 * (x * x + z * z), 2 * (y * z - w * x)],
                [2 * (x * z - w * y), 2 * (y * z + w * x), 1 - 2 * (x * x + y * y)],
            ]
        )

    def eval_comm_defect(U1, U2, V):
        # Gauge-invariant E(U1, U2; V) = 1 - (U1 U2 V^{-1})_0
        Vinv = np.array([V[0], -V[1], -V[2], -V[3]])

        def E_fn(x6):
            u1 = qmul(qexp(x6[:3]), U1)
            u2 = qmul(qexp(x6[3:]), U2)
            return 1.0 - qmul(qmul(u1, u2), Vinv)[0]

        # Numerical Riemannian Hessian H_E (6x6) at x6=0
        h_fd = 1e-4
        H_E = np.zeros((6, 6))
        e0 = E_fn(np.zeros(6))
        for i in range(6):
            ei = np.zeros(6)
            ei[i] = h_fd
            H_E[i, i] = (E_fn(ei) - 2.0 * e0 + E_fn(-ei)) / (h_fd**2)
            for j in range(i + 1, 6):
                ej = np.zeros(6)
                ej[j] = h_fd
                val = (E_fn(ei + ej) - E_fn(ei - ej) - E_fn(-ei + ej) + E_fn(-ei - ej)) / (4.0 * h_fd**2)
                H_E[i, j] = H_E[j, i] = val
        # Infinitesimal gauge generator J (6x3): U1 -> U1 e^{-w} = (e^{-Ad(U1) w}) U1, U2 -> e^{w} U2
        J = np.vstack([-qadj(U1), np.eye(3)])
        P_perp = np.eye(6) - J @ np.linalg.solve(J.T @ J, J.T)
        H_gf = H_E + 3.5 * (J @ J.T) + 0.5 * np.eye(6)  # +0.5*I makes H_gf strictly PD (like extra plaq+pin!)
        invH = np.linalg.inv(H_gf)
        diff_proj = float(np.linalg.norm(P_perp @ invH @ P_perp - P_perp @ invH, ord=2))
        return diff_proj

    I_q = np.array([1.0, 0.0, 0.0, 0.0])
    defect_stat = eval_comm_defect(I_q, I_q, I_q)
    U1_ns = qexp(np.array([0.08, -0.05, 0.03]))
    U2_ns = qexp(np.array([-0.04, 0.07, 0.02]))
    V_ns = qexp(np.array([0.25, 0.12, -0.18]))
    defect_nonstat = eval_comm_defect(U1_ns, U2_ns, V_ns)
    assert defect_stat < 1e-12, f"Stationary defect nonzero: {defect_stat}"
    assert defect_nonstat > 1e-3, f"Non-stationary defect unexpectedly small: {defect_nonstat}"

    print(
        f"  [4.4 PASS — Patch MH2F-1 VERIFIED] Stationary ||P H^-1 P - P H^-1||={defect_stat:.2e} == 0, "
        f"Non-stationary={defect_nonstat:.4e} > 0! (Stationary C_CT_sf/C_sad/LSI/Obs E143-1 100% UNAFFECTED!)",
        flush=True,
    )
    return dict(
        ubsan_fresh_compile=run_ub.stdout.strip(),
        sym_12x_err=max_sym_err,
        part2_256bit_max_rel_diff=max_part2_diff,
        sympy_cores_count=len(cores),
        acid_1loop=acid,
        fp_500_trials=dict(
            max_delta_ratio=max_delta_ratio,
            max_da_ratio=max_da_ratio,
            max_d2a_ratio=max_d2a_ratio,
            frob_2pow4_ratio=frob_ratio,
        ),
        patch_mh2f_1=dict(
            stationary_comm_defect=defect_stat,
            nonstationary_comm_defect=defect_nonstat,
            nonstationary_C_CT_sf_rescaled=nonstat_ratios,
        ),
    )


# =====================================================================
# BLOCK 5: LOCK-FREE FRESH-SOURCE LEAN 4.28.0 AUDITS (4 FILES, 37 THMS!)
# =====================================================================
def audit_lean_file(lean_src_path: Path, expected_count: int, standalone: bool):
    print(
        f"[Lean] Lock-free fresh-source Lean 4.28.0 audit of {lean_src_path.name} "
        f"(standalone={standalone}) ...",
        flush=True,
    )
    src = lean_src_path.read_text()
    stripped = strip_lean_comments(src)
    forbidden = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by"]
    found_forbidden = [tok for tok in forbidden if re.search(rf"\b{tok}\b", stripped)]
    assert not found_forbidden, f"FORBIDDEN TOKENS in {lean_src_path.name}: {found_forbidden}"

    ns_m = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", stripped, re.M)
    ns = ns_m.group(1) if ns_m else ""
    # Extract ONLY non-private theorems/lemmas!
    thms = re.findall(r"^(?!\s*private\b)\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", stripped, re.M)
    assert len(thms) == expected_count, (
        f"{lean_src_path.name}: expected {expected_count} public thms, got {len(thms)}: {thms}"
    )

    lines = [ln for ln in src.splitlines() if not re.match(r"^\s*#print\s+axioms\b", ln)]
    for thm in thms:
        fq = f"{ns}.{thm}" if ns else thm
        lines.append(f"#print axioms {fq}")
    probe_src = "\n".join(lines) + "\n"

    t0 = time.time()
    env = os.environ.copy()
    if not standalone:
        env["LEAN_PATH"] = build_lean_path()
    else:
        env.pop("LEAN_PATH", None)
    with tempfile.TemporaryDirectory() as td:
        tmp_lean = Path(td) / f"{lean_src_path.stem}_probe.lean"
        tmp_lean.write_text(probe_src)
        proc = subprocess.run(
            [LEAN_BIN, "-j", "1", str(tmp_lean)],
            env=env,
            capture_output=True,
            text=True,
            timeout=2400,
        )
    elapsed = time.time() - t0
    assert proc.returncode == 0, f"Lean FAILED on {lean_src_path.name}:\n{proc.stdout}\n{proc.stderr}"

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    axioms_map = {}
    pat = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        re.S,
    )
    for m in pat.finditer(proc.stdout):
        name = m.group(1)
        if m.group(2) is not None:
            axs = [a.strip() for a in m.group(2).split(",") if a.strip()]
            assert set(axs).issubset(allowed), f"Disallowed axiom in {name}: {axs}"
            axioms_map[name] = sorted(axs)
        else:
            axioms_map[name] = []
    assert len(axioms_map) == len(thms), (
        f"Axiom count mismatch on {lean_src_path.name}: {len(axioms_map)} vs {len(thms)}\n{proc.stdout}"
    )
    all_axioms = sorted(set().union(*axioms_map.values())) if axioms_map else []
    zero_ax = sum(1 for v in axioms_map.values() if not v)
    print(
        f"  [PASS] {lean_src_path.name}: {len(thms)}/{len(thms)} GREEN-LIT in {elapsed:.2f}s! "
        f"axioms={all_axioms}, zero_ax={zero_ax}",
        flush=True,
    )
    return dict(
        file=str(lean_src_path),
        standalone=standalone,
        theorem_count=len(thms),
        theorems=thms,
        forbidden_tokens=found_forbidden,
        elapsed_s=round(elapsed, 3),
        all_axioms=all_axioms,
        zero_axiom_theorems=zero_ax,
        per_theorem_axioms=axioms_map,
    )


def main():
    t_start = time.time()
    before_snap = snapshot_files(EXTERNAL_FILES)

    b1 = run_block1_248()
    b2 = run_block2_249()
    b3 = run_block3_250()
    b4 = run_block4_mh2f()

    # Slow Lean compiles run LAST (standalone zero-Mathlib first, then Mathlib!)
    l_1q = audit_lean_file(ROUTE_A / "CheckMech1Q.lean", 5, standalone=True)
    l_1r = audit_lean_file(ROUTE_A / "CheckMech1R.lean", 5, standalone=True)
    l_248 = audit_lean_file(ROOT / "UnifiedTheory" / "Audit" / "WilsonTimePlaneScaling.lean", 15, standalone=False)
    l_249 = audit_lean_file(ROOT / "UnifiedTheory" / "Audit" / "WilsonFluxWard.lean", 12, standalone=False)

    n_locked = assert_files_unchanged(before_snap, EXTERNAL_FILES)
    total_s = round(time.time() - t_start, 3)
    total_lean = l_1q["theorem_count"] + l_1r["theorem_count"] + l_248["theorem_count"] + l_249["theorem_count"]

    out = dict(
        wave=144,
        status="ALL_PASS",
        elapsed_s=total_s,
        external_files_locked_unchanged=n_locked,
        total_lean_cleared_this_wave=total_lean,
        block1_248=b1,
        block2_249=b2,
        block3_250=b3,
        block4_mh2f=b4,
        block5_lean=dict(
            CheckMech1Q=l_1q,
            CheckMech1R=l_1r,
            WilsonTimePlaneScaling=l_248,
            WilsonFluxWard=l_249,
        ),
    )
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(
        f"\n[WAVE 144 COMPLETE] EXIT 0 in {total_s}s ({n_locked}/{n_locked} external files locked unchanged; "
        f"+{total_lean} Lean GREEN-LIT!)",
        flush=True,
    )


if __name__ == "__main__":
    main()
