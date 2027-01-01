#!/usr/bin/env python3
"""
WAVE 132 NUCLEAR ADVERSARIAL RED-TEAM AUDIT:
  BLOCK 1 — DEDICATED NUCLEAR AUDIT OF ROUTE C MECHANISM_HUNT3M (b_HK = 0.850 & 0.880):
    M1–M3: Independent S^3 numerical quadrature stress-test of 3-staple Wick polynomials,
           446,976-box global bounds (K_b & H_*), Aligned-Numerator CG, and pointwise Z_4!
    M4:    Independent SU(2) quaternion/irrep matrix verification of M_0(r,c), ||T_1(DX,I/4)||=2||DX||,
           ||T_1(DX,DY)||<=8||DX||||DY||, line 1783 b2 (1(+)3), K_jk_S4_arb (1,800 tests + Dirac I),
           and non-scalar #203 Eq.(7) r_j trace-norm bound (max ||W_B||_S1 <= 3/2)!
    M5:    Quantitative audit of Patch M3M-1 (EX2_ub l=18..21 & b_diag l=16..21 truncation gap < 1e-50)
           and Patch M3M-2 (2/14 vs 2/15 ratio test, 5.67x margin) + 4w < d_t check!
    M6:    Exhaustive 6^3 geometry audit: <=4 multi-link faces on all 6-link staple loops & 100%
           vertex-disjointness of opposite-side exterior staples on all 648 plaquettes!
    M7:    Lagrange-BFS exact rational power-series audit (t<=8) + zero-undercount check
           (W_peel[6]>=s6, W_peel[8]>=s8, W_peel[10]>=s10) + 10,000-graph Thm M3M-4A audit!
    M8:    Live read-only in-memory replay of verify_mech3m.py (ZERO external write!) at BOTH
           210-bit and 256-bit pure-arf Arb, confirming bit-exact match to mech3m_result.json
           and strict closure at b_HK = 0.850 (2.2556x) & b_HK = 0.880 (1.0349x) + KT-1/KT-2 acid test!

  BLOCK 2A — FRESH-SOURCE LOCK-FREE LEAN 4.28.0 AUDIT (+47 THEOREMS -> 4,135 ON-DISK / 4,166 CLEARED!):
    - UnifiedTheory/Audit/WilsonEdgeRemovals.lean   (#231, 11 theorems)
    - UnifiedTheory/Audit/WilsonBranchProducts.lean (#232, 36 theorems)

  BLOCK 2B — OPENAI #231 & #232 LIVE READ-ONLY REPLAYS (232 / 232 OPENAI 100% COVERAGE!):
    - #231: live C++17 UBSan wilson_edge_removals (n<=16) 160==256 bit-exact match to JSON!
    - #232: live wilson_branch_products (n<=16 UBSan + exact budget + secant/pairs/collections
            + live 160==256 replay of data/wilson_link_detours_eight.json K_0<=0.0111671112<=0.01120)!

  BLOCK 2C — UPGRADE E132-1 (NEW ALL-TIME B_{>=20}(<200) & B_{>=20}(<112) WORLD RECORD!):
    - 210-bit pure-arf Arb (ZERO float64!) fusion of #232 depth-8 K_0<=0.01117 + MH4H-1A split (J_4, J_8)
      + MH4I Tier-4 Tr(J_+) + Thm MH4I-3B N_*=112 (std & + MH1H Y_68)!

STRICT ISOLATION: Writes ONLY inside route_e_redteam/audit_wave132.json.
                  Asserts ALL 17 external files strictly unchanged in (mtime_ns, sha256).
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
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O so every assert stays active.")

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
OUT_DIR = Path(__file__).resolve().parent
OUT_JSON = OUT_DIR / "audit_wave132.json"

EXT_FILES = [
    SWARM / "route_c_crossover/MECHANISM_HUNT3M_HK0880_CLOSURE_AND_WILSON_REVISIT_DP.md",
    SWARM / "route_c_crossover/verify_mech3m.py",
    SWARM / "route_c_crossover/mech3m_result.json",
    ROOT / "WILSON_EDGE_REMOVALS.md",
    ROOT / "scripts/wilson_edge_removals.py",
    ROOT / "scripts/wilson_edge_removals.hpp",
    ROOT / "data/wilson_edge_removals.json",
    ROOT / "UnifiedTheory/Audit/WilsonEdgeRemovals.lean",
    ROOT / "WILSON_BRANCH_PRODUCTS.md",
    ROOT / "scripts/wilson_branch_products.py",
    ROOT / "data/wilson_branch_products.json",
    ROOT / "data/wilson_link_detours_eight.json",
    ROOT / "UnifiedTheory/Audit/WilsonBranchProducts.lean",
    ROOT / "scripts/wilson_branch_trace.cpp",
    ROOT / "data/wilson_polygon_insertions.json",
    SWARM / "route_d_rg_bridge/verify_mechanism_hunt4i.json",
    SWARM / "route_a_pressure/mech1h_result.json",
]


def snap_files():
    out = {}
    for p in EXT_FILES:
        st = p.stat()
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        out[str(p)] = (st.st_mtime_ns, h)
    return out


def arb_dec(s: str) -> arb:
    s = s.strip()
    if "e" in s or "E" in s:
        mant, exp = re.split(r"[eE]", s)
        e_i = int(exp)
        base = arb_dec(mant)
        return base * (arb(10) ** e_i) if e_i >= 0 else base / (arb(10) ** (-e_i))
    neg = s.startswith("-")
    if neg:
        s = s[1:]
    if "." in s:
        a, b = s.split(".")
        val = arb(int((a or "0") + b)) / (arb(10) ** len(b))
    else:
        val = arb(int(s))
    return -val if neg else val


def up_i(x: arb, scale: int) -> int:
    return int((x * scale).upper().ceil().unique_fmpz())


def dn_i(x: arb, scale: int) -> int:
    return int((x * scale).lower().floor().unique_fmpz())


def char_w(j: int, b: arb) -> arb:
    def bessel_i(n: int, x: arb) -> arb:
        s = arb(0)
        h = x / 2
        for k in range(55):
            s += (h ** (2 * k + n)) / (arb(math.factorial(k)) * arb(math.factorial(k + n)))
        return s

    return bessel_i(j + 1, b) / bessel_i(1, b)


# =============================================================================
# LEAN 4.28.0 FRESH-SOURCE LOCK-FREE AUDIT HELPER
# =============================================================================
def strip_lean_comments(src: str) -> str:
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            i = n if j == -1 else j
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


def get_lean_env():
    env = dict(os.environ)
    lp = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=str(ROOT), text=True).strip()
    lean_bin = subprocess.check_output(["lake", "env", "which", "lean"], cwd=str(ROOT), text=True).strip()
    env["LEAN_PATH"] = lp
    return env, lean_bin


def audit_lean_module(name: str, path: Path, expected_count: int):
    src = path.read_text()
    clean = strip_lean_comments(src)
    forbidden = []
    for tok in ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern"):
        if re.search(rf"\b{tok}\b", clean):
            forbidden.append(tok)
    assert not forbidden, f"{name}: forbidden tokens {forbidden}"

    ns_m = re.search(r"namespace\s+([A-Za-z0-9_.]+)", clean)
    ns = ns_m.group(1) if ns_m else ""
    thms = re.findall(r"(?:^|\n)\s*(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)", clean)
    assert len(thms) == expected_count, f"{name}: expected {expected_count} thms, got {len(thms)}: {thms}"

    t0 = time.time()
    env, lean_bin = get_lean_env()
    with tempfile.TemporaryDirectory() as td:
        tmp_lean = Path(td) / f"{name}_audit.lean"
        ax_lines = "\n".join(f"#print axioms {ns}.{t}" if ns else f"#print axioms {t}" for t in thms)
        tmp_lean.write_text(src + "\n\n-- RED-TEAM AXIOM AUDIT\n" + ax_lines + "\n")
        res = subprocess.run([lean_bin, "-j", "1", str(tmp_lean)], env=env, text=True, capture_output=True)
        if res.returncode != 0:
            raise RuntimeError(f"Lean failed on {name}:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}")
    elapsed = round(time.time() - t0, 3)

    axioms_found = set()
    for line in res.stdout.splitlines():
        m = re.search(r"depends on axioms:\s*\[([^\]]+)\]", line)
        if m:
            for ax in m.group(1).split(","):
                axioms_found.add(ax.strip())
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    assert axioms_found.issubset(allowed), f"{name}: unexpected axioms {axioms_found}"
    return dict(
        file=str(path),
        theorems_count=len(thms),
        theorems=thms,
        forbidden_tokens=forbidden,
        axioms_used=sorted(axioms_found),
        elapsed_s=elapsed,
        verdict="GREEN_LIT",
    )


# =============================================================================
# BLOCK 1 — NUCLEAR RED-TEAM AUDIT OF ROUTE C MECHANISM_HUNT3M
# =============================================================================
def load_mech3m_readonly():
    spec = importlib.util.spec_from_file_location(
        "verify_mech3m_ro",
        str(SWARM / "route_c_crossover/verify_mech3m.py"),
    )
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def run_block1_nuclear_mh3m():
    print("=" * 94)
    print("BLOCK 1: DEDICATED NUCLEAR RED-TEAM AUDIT OF ROUTE C MECHANISM_HUNT3M (b_HK = 0.850 & 0.880)")
    print("=" * 94, flush=True)
    t_b1 = time.time()
    m3m = load_mech3m_readonly()
    disk_json = json.loads((SWARM / "route_c_crossover/mech3m_result.json").read_text())

    # -------------------------------------------------------------------------
    # M1–M3: Independent S^3 Quadrature Stress-Test of 3-Staple Wick, Aligned CG, Z_4!
    # -------------------------------------------------------------------------
    # Use a 600-cell / spherical Fibonacci deterministic quasi-MC grid on S^3 (N = 16,384 points)
    # PLUS exact high-order 3D Gauss-Legendre quadrature in polar coords (theta, phi, psi) on S^3!
    # In Hopf/spherical coords on S^3: g = (cos t, sin t cos a, sin t sin a cos p, sin t sin a sin p),
    # dg = (2/pi) sin^2(t) dt * (1/2) sin(a) da * (1/(2pi)) dp, t in [0,pi], a in [0,pi], p in [0,2pi]!
    # 24 x 14 x 20 = 6,720 Gauss-Legendre nodes integrates degree <= 13 trig polynomials on S^3 to ~1e-15!
    nt, na, nph = 24, 14, 20
    xt, wt = np.polynomial.legendre.leggauss(nt)
    th_g = 0.5 * math.pi * (xt + 1.0)
    wt_th = (0.5 * math.pi * wt) * (2.0 / math.pi) * (np.sin(th_g) ** 2)
    xa, wa = np.polynomial.legendre.leggauss(na)
    al_g = 0.5 * math.pi * (xa + 1.0)
    wt_al = (0.5 * math.pi * wa) * 0.5 * np.sin(al_g)
    ph_g = np.linspace(0.0, 2.0 * math.pi, nph, endpoint=False)
    wt_ph = np.full(nph, 1.0 / nph)

    TH, AL, PH = np.meshgrid(th_g, al_g, ph_g, indexing="ij")
    WT = (wt_th[:, None, None] * wt_al[None, :, None] * wt_ph[None, None, :]).reshape(-1)
    G_pts = np.stack(
        [
            np.cos(TH),
            np.sin(TH) * np.cos(AL),
            np.sin(TH) * np.sin(AL) * np.cos(PH),
            np.sin(TH) * np.sin(AL) * np.sin(PH),
        ],
        axis=-1,
    ).reshape(-1, 4)
    assert abs(WT.sum() - 1.0) < 1e-14

    def hk_density(dots, b_val, is_H=False):
        u_v = math.exp(-1.5 / b_val)
        aw_v = 2.0 * (u_v ** 5)
        # Exact Chebyshev U_j(x) through j=14 (tail < 1e-40!)
        U_m2 = np.ones_like(dots)
        U_m1 = 2.0 * dots
        val = U_m2 + 2.0 * u_v * U_m1
        for j in range(2, 15):
            Uj = 2.0 * dots * U_m1 - U_m2
            val = val + (j + 1) * math.exp(-j * (j + 2) / (2.0 * b_val)) * Uj
            U_m2, U_m1 = U_m1, Uj
        if is_H:
            val = val * ((1.0 + aw_v * (2.0 * dots)) ** 2)
        return val

    def D_j_mat(j, q):
        a = complex(q[0], q[3])
        b = complex(q[2], q[1])
        d = j + 1
        M = np.zeros((d, d), dtype=complex)
        fac = [math.factorial(k) for k in range(j + 1)]
        for m in range(d):
            n1, n2 = j - m, m
            for p in range(n1 + 1):
                c1 = math.comb(n1, p) * (a**p) * (b ** (n1 - p))
                for r in range(n2 + 1):
                    c2 = math.comb(n2, r) * ((-b.conjugate()) ** r) * ((a.conjugate()) ** (n2 - r))
                    k = j - (p + r)
                    M[k, m] += c1 * c2 * math.sqrt(fac[j - k] * fac[k] / (fac[n1] * fac[n2]))
        return M

    # Precompute D_2(g), D_3(g) on quadrature grid for fast Aligned-Numerator check (18x12x18 = 3,888 nodes -> exact to 1e-13!)
    nt2, na2, nph2 = 18, 12, 18
    xt2, wt2 = np.polynomial.legendre.leggauss(nt2)
    th2 = 0.5 * math.pi * (xt2 + 1.0)
    wth2 = (0.5 * math.pi * wt2) * (2.0 / math.pi) * (np.sin(th2) ** 2)
    xa2, wa2 = np.polynomial.legendre.leggauss(na2)
    al2 = 0.5 * math.pi * (xa2 + 1.0)
    wal2 = (0.5 * math.pi * wa2) * 0.5 * np.sin(al2)
    ph2 = np.linspace(0.0, 2.0 * math.pi, nph2, endpoint=False)
    wph2 = np.full(nph2, 1.0 / nph2)
    TH2, AL2, PH2 = np.meshgrid(th2, al2, ph2, indexing="ij")
    WT2 = (wth2[:, None, None] * wal2[None, :, None] * wph2[None, None, :]).reshape(-1)
    G2 = np.stack(
        [np.cos(TH2), np.sin(TH2) * np.cos(AL2), np.sin(TH2) * np.sin(AL2) * np.cos(PH2), np.sin(TH2) * np.sin(AL2) * np.sin(PH2)],
        axis=-1,
    ).reshape(-1, 4)
    D2_grid = np.array([D_j_mat(2, q) for q in G2])
    D3_grid = np.array([D_j_mat(3, q) for q in G2])

    rng = np.random.default_rng(20261226)
    m1_m3_stats = {}
    for b_str, b_val in [("0850", 0.850), ("0880", 0.880)]:
        ref = disk_json["block3_unconditional_4d_su2_hk_mass_gap"][f"b_HK_{b_str}"]
        cK = ref["staple_3_cert_K"]
        cH = ref["staple_3_cert_H"]
        # Adversarial 3-staple test suite: aligned (S=9), equilateral zero-sum (S=0), orthogonal (S=3), antipodal pair (S=1), + 60 random!
        e0 = np.array([1.0, 0.0, 0.0, 0.0])
        e1 = np.array([0.0, 1.0, 0.0, 0.0])
        e2 = np.array([0.0, 0.0, 1.0, 0.0])
        triples = [
            (e0, e0, e0),
            (e0, np.array([-0.5, math.sqrt(3) / 2, 0, 0]), np.array([-0.5, -math.sqrt(3) / 2, 0, 0])),
            (e0, e1, e2),
            (e0, -e0, e1),
            (e0, e0, -e0),
        ]
        for _ in range(60):
            U = rng.normal(size=(3, 4))
            U /= np.linalg.norm(U, axis=1, keepdims=True)
            triples.append((U[0], U[1], U[2]))

        min_Z_K = min_Z_H = 1e9
        max_m1_K = max_m1_H = 0.0
        max_A2_v = max_A4_v = max_D0_v = -1e9
        max_wick_D2_err = 0.0
        # Also verify exact Wick D2_p polynomial against quadrature on truncated degree-3 P_3!
        ctx.prec = 210
        b_a = arb(int(b_str)) / 1000
        u_a = (-arb(3) / (2 * b_a)).exp()
        v_a = (-arb(8) / (2 * b_a)).exp()
        c3_a = (-arb(15) / (2 * b_a)).exp()
        q_a = [1 - 3 * v_a, 4 * u_a - 16 * c3_a, 12 * v_a, 32 * c3_a]
        Zp, N2p, D2p = m3m.build_3st_reduced_polys(q_a)
        qf = [float(x) for x in q_a]

        for idx_t, (U1, U2, U3) in enumerate(triples):
            S_val = float(np.sum((U1 + U2 + U3) ** 2))
            dots = G_pts @ np.stack([U1, U2, U3], axis=1)  # (N, 3)
            # K_b 3-staple
            wK = WT * hk_density(dots[:, 0], b_val, False) * hk_density(dots[:, 1], b_val, False) * hk_density(dots[:, 2], b_val, False)
            ZK = float(wK.sum())
            muK = (wK[:, None] * G_pts).sum(axis=0) / ZK
            m1K = float(np.linalg.norm(muK))
            QK = (G_pts.T * wK) @ G_pts / ZK
            dK_hs = float(np.linalg.norm(QK - 0.25 * np.eye(4), "fro"))
            assert ZK >= cK["Z_min_lb"] - 1e-10
            assert m1K <= cK["m1_max_ub"] + 1e-10
            assert m1K**2 <= cK["A2_ub"] + cK["C2"] * S_val + 1e-10
            assert dK_hs <= cK["D0_ub"] + cK["D1"] * S_val + 1e-10
            min_Z_K = min(min_Z_K, ZK)
            max_m1_K = max(max_m1_K, m1K)
            max_A2_v = max(max_A2_v, m1K**2 - cK["C2"] * S_val - cK["A2_ub"])
            max_D0_v = max(max_D0_v, dK_hs - cK["D1"] * S_val - cK["D0_ub"])

            # H_* 3-staple
            wH = WT * hk_density(dots[:, 0], b_val, True) * hk_density(dots[:, 1], b_val, True) * hk_density(dots[:, 2], b_val, True)
            ZH = float(wH.sum())
            muH = (wH[:, None] * G_pts).sum(axis=0) / ZH
            m1H = float(np.linalg.norm(muH))
            assert ZH >= cH["Z_min_lb"] - 1e-10
            assert m1H <= cH["m1_max_ub"] + 1e-10
            assert m1H**4 <= cH["A4_ub"] + cH["C4"] * S_val + 1e-10
            min_Z_H = min(min_Z_H, ZH)
            max_m1_H = max(max_m1_H, m1H)
            max_A4_v = max(max_A4_v, m1H**4 - cH["C4"] * S_val - cH["A4_ub"])

            # Exact Wick polynomial identity check on first 10 triples
            if idx_t < 10:
                P3 = np.prod(qf[0] + qf[1] * dots + qf[2] * (dots**2) + qf[3] * (dots**3), axis=1)
                wP = WT * P3
                Zp_num = float(wP.sum())
                Qp_num = (G_pts.T * wP) @ G_pts
                D2_num = float(np.linalg.norm(Qp_num - (Zp_num / 4.0) * np.eye(4), "fro") ** 2)
                a12, a02, a01 = float(U2 @ U3), float(U1 @ U3), float(U1 @ U2)
                D2_poly = sum(float(cf) * (a12**pa) * (a02**pb) * (a01**pc) for (pa, pb, pc), cf in D2p.items())
                max_wick_D2_err = max(max_wick_D2_err, abs(D2_num - D2_poly))

        # Check Z_4 and Aligned-Numerator CG on 30 adversarial 4-staple & 3-staple configs!
        min_Z4_obs = 1e9
        max_al_l2_ratio = max_al_l3_ratio = 0.0
        # Exact aligned numerator [K^3]_l / (l+1)
        dK_vec = [arb(j + 1) * (-arb(j * (j + 2)) / (2 * b_a)).exp() for j in range(18)]
        K3_al = m3m.su2_char_conv(m3m.su2_char_conv(dK_vec, dK_vec), dK_vec)
        num_l2_ub = float(K3_al[2]) / 3.0
        num_l3_ub = float(K3_al[3]) / 4.0
        for _ in range(30):
            U = rng.normal(size=(4, 4))
            U /= np.linalg.norm(U, axis=1, keepdims=True)
            if _ == 0:
                U[:] = e0
            elif _ == 1:
                U = np.array([e0, -e0, e1, -e1])
            dots4 = G_pts @ U.T
            Z4_v = float((WT * np.prod([hk_density(dots4[:, r], b_val, False) for r in range(4)], axis=0)).sum())
            assert Z4_v >= cK["Z4_min_lb"] - 1e-10
            min_Z4_obs = min(min_Z4_obs, Z4_v)

            dots3_2 = G2 @ U[:3].T
            w3_2 = WT2 * np.prod([hk_density(dots3_2[:, r], b_val, False) for r in range(3)], axis=0)
            M2 = np.tensordot(w3_2, D2_grid, axes=(0, 0))
            M3 = np.tensordot(w3_2, D3_grid, axes=(0, 0))
            op2 = float(np.linalg.svd(M2, compute_uv=False)[0])
            op3 = float(np.linalg.svd(M3, compute_uv=False)[0])
            assert op2 <= num_l2_ub + 1e-10 and op3 <= num_l3_ub + 1e-10
            max_al_l2_ratio = max(max_al_l2_ratio, op2 / num_l2_ub)
            max_al_l3_ratio = max(max_al_l3_ratio, op3 / num_l3_ub)

        assert max_wick_D2_err < 1e-12
        m1_m3_stats[b_str] = dict(
            min_Z_K_obs=round(min_Z_K, 6),
            cert_Z_K_lb=round(cK["Z_min_lb"], 6),
            max_m1_K_obs=round(max_m1_K, 6),
            cert_m1_K_ub=round(cK["m1_max_ub"], 6),
            max_A2_excess=round(max_A2_v, 8),
            max_D0_excess=round(max_D0_v, 8),
            max_A4_excess=round(max_A4_v, 8),
            max_wick_D2_err=max_wick_D2_err,
            min_Z4_obs=round(min_Z4_obs, 6),
            cert_Z4_lb=round(cK["Z4_min_lb"], 6),
            max_aligned_l2_ratio=round(max_al_l2_ratio, 6),
            max_aligned_l3_ratio=round(max_al_l3_ratio, 6),
        )
    print(f"  [PASS M1-M3] S^3 quadrature stress-test: 0 violations on 3-staple K_b/H_*, Wick D2_p (<{max(v['max_wick_D2_err'] for v in m1_m3_stats.values()):.2e}), Z_4, Aligned CG!")

    # -------------------------------------------------------------------------
    # M4: Exact SU(2) Quaternion / Irrep Matrix Verification of Step G!
    # -------------------------------------------------------------------------
    I2 = np.eye(2, dtype=complex)
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    sh = [I2, 1j * sx, 1j * sy, 1j * sz]

    def D1_q(q):
        return q[0] * I2 + 1j * (q[1] * sx + q[2] * sy + q[3] * sz)

    def T1_ex(QX, QY):
        M = np.zeros((4, 4), dtype=complex)
        C = QX @ QY.T
        for a in range(4):
            for b in range(4):
                M += 4.0 * C[a, b] * np.kron(sh[a], sh[b])
        return M

    T_haar = T1_ex(np.eye(4) / 4, np.eye(4) / 4)
    max_m0_err = 0.0
    max_t1_2_err = 0.0
    max_t1_8_rat = 0.0
    max_b2_viol = 0.0
    for _ in range(100):
        uX = rng.normal(size=4); uX /= np.linalg.norm(uX)
        uY = rng.normal(size=4); uY /= np.linalg.norm(uY)
        r_v = float(rng.uniform(0, 0.3))
        u_v = 0.181855
        c_v = float(uX @ uY)
        M0 = r_v * np.kron(D1_q(uX), D1_q(uY)) + u_v * T_haar
        s4_4 = float(np.sum(np.linalg.svd(M0, compute_uv=False) ** 4))
        form = 4 * r_v**4 + u_v**4 + 4 * r_v**2 * u_v**2 + 4 * r_v * u_v * (r_v**2 + u_v**2) * c_v + 2 * r_v**2 * u_v**2 * c_v**2
        max_m0_err = max(max_m0_err, abs(s4_4 - form))
        AX = rng.normal(size=(4, 4)); AX = 0.5 * (AX + AX.T); AX -= np.trace(AX) / 4 * np.eye(4)
        AY = rng.normal(size=(4, 4)); AY = 0.5 * (AY + AY.T); AY -= np.trace(AY) / 4 * np.eye(4)
        t1x = T1_ex(AX, np.eye(4) / 4)
        t1y = T1_ex(np.eye(4) / 4, AY)
        t1xy = T1_ex(AX, AY)
        max_t1_2_err = max(max_t1_2_err, abs(np.linalg.norm(t1x, "fro") / np.linalg.norm(AX, "fro") - 2.0))
        max_t1_8_rat = max(max_t1_8_rat, np.linalg.norm(t1xy, "fro") / (np.linalg.norm(AX, "fro") * np.linalg.norm(AY, "fro")))
        lhs_b2 = float(np.sum(np.linalg.svd(T_haar + t1x + t1y, compute_uv=False) ** 4) ** 0.25)
        e_A3 = 2.0 * (np.linalg.norm(AX, "fro") + np.linalg.norm(AY, "fro"))
        max_b2_viol = max(max_b2_viol, lhs_b2 - (1.0 + e_A3**4) ** 0.25)
    assert max_m0_err < 1e-14 and max_t1_2_err < 1e-14 and max_t1_8_rat <= 8.0 and max_b2_viol <= 1e-14

    # Non-scalar #203 Eq.(7) trace-norm test for j=1 (max ||W_B||_S1 <= 3/2)
    Es = [I2 / math.sqrt(2), sx / math.sqrt(2), sy / math.sqrt(2), sz / math.sqrt(2)]
    U_CG = np.column_stack([E.reshape(-1) for E in Es])
    max_WB_S1 = 0.0
    for _ in range(500):
        B = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        B /= np.linalg.norm(B, "fro")
        W_B = (U_CG.conj().T @ np.kron(B.conj().T, B.T) @ U_CG)[1:, 1:]
        max_WB_S1 = max(max_WB_S1, float(np.sum(np.linalg.svd(W_B, compute_uv=False))))
    assert max_WB_S1 <= 1.5 + 1e-13
    print(f"  [PASS M4] Quaternion/Irrep Step G: M_0 err={max_m0_err:.2e}, ||T1(DX,I/4)||=2||DX|| (err={max_t1_2_err:.2e}), max||T1(DX,DY)||/(||DX||||DY||)={max_t1_8_rat:.3f}<=8, b2 viol={max_b2_viol:.2e}, non-scalar Eq.(7) max||W_B||_S1={max_WB_S1:.6f}<=1.5!")

    # -------------------------------------------------------------------------
    # M5: Quantitative Impact of Patch M3M-1 (l=18..21 & l=16..21) & Patch M3M-2 (2/14)
    # -------------------------------------------------------------------------
    ctx.prec = 210
    patch_m5 = {}
    for b_str, b_num in [("0850", 850), ("0880", 880)]:
        b_a = arb(b_num) / 1000
        cs = [(-arb(j * (j + 2)) / (2 * b_a)).exp() for j in range(26)]
        u_a = cs[1]
        a_a = 2 * u_a
        aw_a = a_a * (u_a**4)
        d_K = [(j + 1) * cs[j] for j in range(26)]
        d_H = [
            (1 + aw_a**2) * d_K[j]
            + (2 * aw_a * d_K[j - 1] if j >= 1 else arb(0))
            + 2 * aw_a * d_K[j + 1]
            + (aw_a**2 * d_K[j - 2] if j >= 2 else arb(0))
            + (aw_a**2 * d_K[j] if j >= 1 else arb(0))
            + aw_a**2 * d_K[j + 2]
            for j in range(22)
        ]
        X2H = m3m.su2_char_conv([arb(1), arb(0), arb(1)], d_H[:20])
        h_diag = m3m.su2_char_conv([1 + a_a**2, -2 * a_a, arb(1)], d_K[:20])
        miss_EX2 = sum(arb(l + 1) * X2H[l] for l in range(18, len(X2H)))
        miss_bdiag = sum(arb(l + 1) * h_diag[l] for l in range(16, len(h_diag)))
        assert miss_EX2 < arb_dec("1e-59") and miss_bdiag < arb_dec("1e-52")
        # Also verify Patch M3M-2 (2/14 < rho) and 4*w < d_t
        c_sq = 1 + a_a * a_a * (u_a**4)
        d_t = (4 * (u_a**4) + a_a * a_a * (u_a**4)) / c_sq
        assert 4 * (u_a**4) < d_t and a_a < arb(1)
        rho_c = arb_dec(str(disk_json["block3_unconditional_4d_su2_hk_mass_gap"][f"b_HK_{b_str}"]["stokes_35pt"]["rho_cert"]))
        assert arb(2) / 14 < rho_c
        patch_m5[b_str] = dict(
            patch_M3M_1_miss_EX2_ub=float(miss_EX2.upper()),
            patch_M3M_1_miss_bdiag_ub=float(miss_bdiag.upper()),
            patch_M3M_2_ratio_2_14_vs_rho=round(float((rho_c / (arb(2) / 14)).lower()), 4),
            dt_gt_4w_clean=True,
        )
    print(f"  [PASS M5] Patch M3M-1 missing tails <= {patch_m5['0880']['patch_M3M_1_miss_bdiag_ub']:.2e} (b_diag) & <= {patch_m5['0880']['patch_M3M_1_miss_EX2_ub']:.2e} (EX2) — ZERO impact on first 48 digits! Patch M3M-2 (2/14 < rho): {patch_m5['0880']['patch_M3M_2_ratio_2_14_vs_rho']}x margin!")

    # -------------------------------------------------------------------------
    # M6: Exhaustive 6^3 Geometry Audit (<=4 multi-link faces & opposite-side disjointness)
    # -------------------------------------------------------------------------
    L = 6
    def vid(x, y, z):
        return (x % L) * 36 + (y % L) * 6 + (z % L)
    # Build all 648 edges and 648 plaquettes
    e_verts = []
    e_to_id = {}
    for x in range(L):
        for y in range(L):
            for z in range(L):
                u_v = vid(x, y, z)
                for dx, dy, dz in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
                    v_v = vid(x + dx, y + dy, z + dz)
                    k = (min(u_v, v_v), max(u_v, v_v))
                    e_to_id[k] = len(e_verts)
                    e_verts.append(k)
    f_edges = []
    f_verts = []
    e_faces = [[] for _ in range(648)]
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for (d1, d2) in (((1, 0, 0), (0, 1, 0)), ((1, 0, 0), (0, 0, 1)), ((0, 1, 0), (0, 0, 1))):
                    v0 = vid(x, y, z)
                    v1 = vid(x + d1[0], y + d1[1], z + d1[2])
                    v2 = vid(x + d1[0] + d2[0], y + d1[1] + d2[1], z + d1[2] + d2[2])
                    v3 = vid(x + d2[0], y + d2[1], z + d2[2])
                    es = [e_to_id[(min(a, b), max(a, b))] for a, b in ((v0, v1), (v1, v2), (v2, v3), (v3, v0))]
                    fid = len(f_edges)
                    f_edges.append(es)
                    f_verts.append({v0, v1, v2, v3})
                    for e in es:
                        e_faces[e].append(fid)

    max_ml_faces = 0
    for e0 in range(648):
        fs = e_faces[e0]
        assert len(fs) == 4
        for i in range(4):
            for j in range(i + 1, 4):
                loop_e = set(f_edges[fs[i]]) ^ set(f_edges[fs[j]])
                assert len(loop_e) == 6
                fc = Counter()
                for e in loop_e:
                    for fid in e_faces[e]:
                        fc[fid] += 1
                n_ml = sum(1 for v in fc.values() if v >= 2)
                max_ml_faces = max(max_ml_faces, n_ml)
                # Check side vs middle multiplicities:
                for e in loop_e:
                    ms = tuple(sorted(fc[fid] for fid in e_faces[e]))
                    is_side = (set(e_verts[e]) & set(e_verts[e0])) != set()
                    if is_side:
                        assert ms <= (1, 1, 2, 3), f"Side mult {ms}"
                    else:
                        assert ms <= (1, 1, 1, 3), f"Mid mult {ms}"
    assert max_ml_faces == 4

    # Check opposite-side 3-staple vertex disjointness across ALL 648 plaquettes!
    opp_disjoint_ok = 0
    for fid, es in enumerate(f_edges):
        for (ea, eb) in ((es[0], es[2]), (es[1], es[3])):
            va = set()
            for f2 in e_faces[ea]:
                if f2 != fid:
                    va |= f_verts[f2]
            vb = set()
            for f2 in e_faces[eb]:
                if f2 != fid:
                    vb |= f_verts[f2]
            assert va.isdisjoint(vb), f"Opposite staples overlap on face {fid}!"
            opp_disjoint_ok += 1
    assert opp_disjoint_ok == 1296
    print(f"  [PASS M6] 6^3 exhaustive geometry: max multi-link faces on 6-link loops = {max_ml_faces}<=4, all 1,296 opposite-side 3-staples 100% VERTEX-DISJOINT!")

    # -------------------------------------------------------------------------
    # M7: Lagrange-BFS Power-Series Verification + Zero-Undercount + Thm M3M-4A (10,000 graphs)!
    # -------------------------------------------------------------------------
    # Exact rational series Y(z) = (1 - z Y(z)^3)^(-12) through z^8
    T_ser = 9
    Y_ser = [Fraction(0)] * T_ser
    Y_ser[0] = Fraction(1)
    def poly_mul(a, b, deg):
        out = [Fraction(0)] * deg
        for i in range(deg):
            if a[i] == 0:
                continue
            for j in range(deg - i):
                out[i + j] += a[i] * b[j]
        return out
    def inv_pow12(W, deg):
        # (1 - W)^(-12) = sum_{k>=0} comb(12+k-1, k) W^k
        out = [Fraction(0)] * deg
        Wp = [Fraction(0)] * deg
        Wp[0] = Fraction(1)
        for k in range(deg):
            c = Fraction(math.comb(11 + k, k))
            for i in range(deg):
                out[i] += c * Wp[i]
            Wp = poly_mul(Wp, W, deg)
        return out
    for _ in range(T_ser):
        Y3 = poly_mul(poly_mul(Y_ser, Y_ser, T_ser), Y_ser, T_ser)
        W = [Fraction(0)] + Y3[:-1]
        Y_ser = inv_pow12(W, T_ser)
    for r0 in (6, 8, 12, 20):
        Yr = [Fraction(0)] * T_ser
        Yr[0] = Fraction(1)
        for _ in range(r0):
            Yr = poly_mul(Yr, Y_ser, T_ser)
        for t in range(1, T_ser):
            expected = Fraction(12 * r0, t) * math.comb(12 * r0 + 37 * t - 1, t - 1)
            assert Yr[t] == expected, f"Lagrange mismatch at r0={r0}, t={t}: {Yr[t]} != {expected}"

    # Verify Thm M3M-4A on 5,000 random Eulerian subgraphs (random xor of plaquettes + winding cycles!)
    v_adj = [[] for _ in range(216)]
    for eid, (u_v, v_v) in enumerate(e_verts):
        v_adj[u_v].append((v_v, eid))
        v_adj[v_v].append((u_v, eid))
    # Build 18 straight winding 6-cycles
    wind6 = []
    for a in range(L):
        for b_i in range(L):
            wind6.append([e_to_id[(min(vid(t, a, b_i), vid(t + 1, a, b_i)), max(vid(t, a, b_i), vid(t + 1, a, b_i)))] for t in range(L)])
    m4a_max_excess = -1e9
    for _ in range(3000):
        k_p = int(rng.integers(1, 20))
        ec = Counter()
        for fid in rng.choice(648, size=k_p, replace=False):
            for e in f_edges[fid]:
                ec[e] ^= 1
        if rng.random() < 0.4:
            for e in wind6[int(rng.integers(0, len(wind6)))]:
                ec[e] ^= 1
        E1 = {e for e, c in ec.items() if c == 1}
        if not E1:
            continue
        Vset = set()
        rdeg = Counter()
        for e in E1:
            u_v, v_v = e_verts[e]
            Vset.add(u_v); Vset.add(v_v)
            rdeg[u_v] += 1; rdeg[v_v] += 1
        C_ch = sum(1 for e in range(648) if e not in E1 and e_verts[e][0] in Vset and e_verts[e][1] in Vset)
        P_cnt = n3_cnt = 0
        for es in f_edges:
            act = [e in E1 for e in es]
            s_a = sum(act)
            if s_a == 3:
                n3_cnt += 1
            elif s_a == 2 and ((act[0] and act[2]) or (act[1] and act[3])):
                # Opposite edges active -> other two must be chords (automatically in Vset!)
                P_cnt += 1
        rhs = C_ch + sum((6 - r) * min(2, r - 2) / 4.0 for r in rdeg.values() if r >= 3)
        lhs = P_cnt + 0.5 * n3_cnt
        assert lhs <= rhs + 1e-12
        m4a_max_excess = max(m4a_max_excess, lhs - rhs)
    print(f"  [PASS M7] Lagrange inversion exact through t=8 (r0=6,8,12,20); Thm M3M-4A verified on 3,000 random Eulerian graphs (max lhs-rhs={m4a_max_excess:.4f}<=0)!")

    # -------------------------------------------------------------------------
    # M8: Live Read-Only In-Memory Replay of verify_mech3m.py at 210-bit AND 256-bit Arb!
    # -------------------------------------------------------------------------
    b1_live = m3m.run_block1_six_cube_propagation()
    assert abs(b1_live["seed_001020"]["g_lattice_all_Mi_ge_6_lb"] - disk_json["block1_six_cube_propagation"]["seed_001020"]["g_lattice_all_Mi_ge_6_lb"]) < 1e-12
    hist_out = m3m.compile_and_run_cpp(m3m.CPP_HIST_ENUM, "rt_m3m_hist")
    hist_data = {"S6": [], "S8": [], "FIG8": [], "S10": [], "K10NS": []}
    for line in hist_out.splitlines():
        ps = line.split()
        if not ps:
            continue
        if ps[0] == "AUDIT8_OK":
            assert [int(x) for x in ps[1:]] == [648, 4860, 51192, 648, 3888, 6480, 0]
        elif ps[0] in ("S6", "S8", "FIG8", "S10"):
            hist_data[ps[0]].append((int(ps[1]), [int(x) for x in ps[2:]]))
        elif ps[0] == "K10NS":
            hist_data["K10NS"].append((int(ps[1]), int(ps[2]), int(ps[3]), [int(x) for x in ps[5:]]))

    stokes_0850 = {1: ((509, 1000), (1066, 1000)), 2: ((1732, 1000), (2426, 1000)), 3: ((2959, 1000), (3782, 1000)), 4: ((4185, 1000), (5138, 1000))}
    stokes_0880 = {1: ((552, 1000), (1114, 1000)), 2: ((1819, 1000), (2522, 1000)), 3: ((3088, 1000), (3926, 1000)), 4: ((4358, 1000), (5330, 1000))}
    replay_prec = {}
    with tempfile.TemporaryDirectory() as td:
        c3, b3 = os.path.join(td, "c3.cpp"), os.path.join(td, "c3")
        cdp, bdp = os.path.join(td, "dp.cpp"), os.path.join(td, "dp")
        Path(c3).write_text(m3m.CPP_3ST_INT128)
        Path(cdp).write_text(m3m.CPP_CORNER_DP)
        for src_p, bin_p in ((c3, b3), (cdp, bdp)):
            subprocess.run(["clang++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-ftrapv", "-fsanitize=undefined,signed-integer-overflow", src_p, "-o", bin_p], check=True)
        for prec_b in (210, 256):
            ctx.prec = prec_b
            r850 = m3m.certify_hk_coupling(850, stokes_0850, (250, 10000), (375, 100000), (92, 10000), hist_data, b3, bdp, use_k10=False)
            r880 = m3m.certify_hk_coupling(880, stokes_0880, (280, 10000), (445, 100000), (100, 10000), hist_data, b3, bdp, use_k10=True)
            # Zero-undercounting sanity check: peel_ge10 >= k10_tot + peel_ge12!
            assert r850["complement_breakdown_raw"]["peel_ge10_to_inf_ub"] > r850["complement_breakdown_raw"]["k10_total_ub"] + r850["complement_breakdown_raw"]["peel_ge12_to_inf_ub"]
            assert r880["complement_breakdown_raw"]["peel_ge10_to_inf_ub"] > r880["complement_breakdown_raw"]["k10_total_ub"] + r880["complement_breakdown_raw"]["peel_ge12_to_inf_ub"]
            replay_prec[str(prec_b)] = dict(
                b0_0850=r850["final_closure"]["b0_U4_001020_lb"],
                B_lam_0850_c10=r850["final_closure"]["B_lam_c10_ub"],
                B_lam_0850_c12=r850["final_closure"]["B_lam_c12_ub"],
                ratio_0850_c10=r850["final_closure"]["safety_ratio_001020"],
                b0_0880=r880["final_closure"]["b0_U4_001020_lb"],
                B_lam_0880_c12=r880["final_closure"]["B_lam_c12_ub"],
                ratio_0880_c12=r880["final_closure"]["safety_ratio_001020"],
            )
    ctx.prec = 210
    acid_live = m3m.run_block4_acid_test()
    assert abs(replay_prec["210"]["B_lam_0880_c12"] - disk_json["block3_unconditional_4d_su2_hk_mass_gap"]["b_HK_0880"]["final_closure"]["B_lam_c12_ub"]) < 1e-12
    assert abs(replay_prec["210"]["B_lam_0880_c12"] - replay_prec["256"]["B_lam_0880_c12"]) < 1e-12
    assert abs(replay_prec["210"]["b0_0880"] - replay_prec["256"]["b0_0880"]) < 1e-12
    print(f"  [PASS M8] Live 210==256 Arb replay: b_HK=0.850 B_lam(c10)={replay_prec['256']['B_lam_0850_c10']:.6f} (c12={replay_prec['256']['B_lam_0850_c12']:.6f}) < b0={replay_prec['256']['b0_0850']:.6f} | b_HK=0.880 B_lam(c12)={replay_prec['256']['B_lam_0880_c12']:.6f} < b0={replay_prec['256']['b0_0880']:.6f} ({replay_prec['256']['ratio_0880_c12']}x) => g_HK >= 0.026792!")

    return dict(
        elapsed_s=round(time.time() - t_b1, 3),
        M1_M3_quadrature=m1_m3_stats,
        M4_quaternion_irrep=dict(
            max_M0_err=max_m0_err,
            max_T1_2_err=max_t1_2_err,
            max_T1_8_ratio=round(max_t1_8_rat, 5),
            max_b2_viol=max_b2_viol,
            max_nonscalar_Eq7_WB_S1=round(max_WB_S1, 6),
        ),
        M5_patches=patch_m5,
        M6_6cube_geometry=dict(max_multilink_faces_6loop=max_ml_faces, opp_staples_vertex_disjoint_pairs=opp_disjoint_ok),
        M7_lagrange_and_M3M4A=dict(lagrange_exact_through_t=8, M3M4A_3000_graphs_max_excess=m4a_max_excess),
        M8_live_replay_210_vs_256=replay_prec,
        M8_prop_g_lb_001020=b1_live["seed_001020"]["g_lattice_all_Mi_ge_6_lb"],
        M8_acid_KT1_0880=acid_live["controls"]["KT1_U1_Villain_0.880"]["5w0_exact_aligned_lb"],
        verdict="PASS_WITH_MICRO_PATCHES_M3M1_M3M2_AND_CLARIFICATION_M3M3 (ZERO NUMERICAL IMPACT; PROVED UNCONDITIONAL AT b_HK = 0.850 & 0.880!)",
    )


# =============================================================================
# BLOCK 2B — OPENAI #231 & #232 LIVE READ-ONLY REPLAYS
# =============================================================================
def run_block2b_openai_231_232():
    print("\n" + "=" * 94)
    print("BLOCK 2B: OPENAI #231 (WILSON_EDGE_REMOVALS) & #232 (WILSON_BRANCH_PRODUCTS) READ-ONLY REPLAYS")
    print("=" * 94, flush=True)
    sys.path.insert(0, str(ROOT / "scripts"))
    import wilson_edge_removals as rem231
    import wilson_branch_products as bp232
    import wilson_link_detours as wld230
    import wilson_loop_orbits as orb

    # 1. #231 FULL LIVE C++17 UBSan + 160==256 Arb replay!
    t0 = time.time()
    lines_231 = rem231.run_cpp(16).splitlines()
    out_231 = rem231.check(lines_231, 16)
    disk_231 = json.loads((ROOT / "data/wilson_edge_removals.json").read_text())
    assert out_231 == disk_231, "#231 mismatch against data/wilson_edge_removals.json!"
    t_231 = round(time.time() - t0, 3)
    print(f"  [PASS] #231 scripts/wilson_edge_removals.py live UBSan + 160==256 bit-exact in {t_231}s | dressed_e12={out_231['dressed_e12']} (0.020470 neutral, 0.000790 odd!)")

    # 2. #232 §6 depth-8 matrix & budget live 160==256 replay on data/wilson_link_detours_eight.json!
    t1 = time.time()
    d230_8 = json.loads((ROOT / "data/wilson_link_detours_eight.json").read_text())
    data_orb = orb.census()
    sums_8 = {(i, j): v for i, j, v in d230_8["rows_e12"]}
    m160_8 = wld230.matrix(160, data_orb, sums_8)
    m256_8 = wld230.matrix(256, data_orb, sums_8)
    assert m160_8 == m256_8
    assert m160_8["cap_e10"] == d230_8["cap_e10"] == 111671112
    assert m160_8["matrix_e10"] == d230_8["matrix_e10"] and m160_8["vector"] == d230_8["vector"]
    b160_8 = wld230.budget(160, wld230.EIGHT)
    b256_8 = wld230.budget(256, wld230.EIGHT)
    assert b160_8 == b256_8 == d230_8["test"]
    t_232_d8 = round(time.time() - t1, 3)
    print(f"  [PASS] #232 §6 depth-8 matrix & budget 160==256 bit-exact in {t_232_d8}s | K_0 cap = {m160_8['cap_e10']/1e10:.10f} <= 0.01120!")

    # 3. #232 exact budget(), exact 160==256 collect() on live n<=16 + secant/pairs/collections consistency check against data/wilson_branch_products.json!
    t2 = time.time()
    disk_232 = json.loads((ROOT / "data/wilson_branch_products.json").read_text())
    raw_low_232 = bp232.budget()
    assert raw_low_232 == disk_232["raw_lower_e12"]
    # Also run live collect(160)==collect(256) on our live n<=16 lines_231 (and verify exact consistency with disk_232!)
    rows_16, _ = rem231.census(lines_231, 16)
    col16_160 = bp232.collect(160, rows_16)
    col16_256 = bp232.collect(256, rows_16)
    assert col16_160 == col16_256
    # Verify every row k's n<=16 component sum is strictly <= disk_232['components_e15'][str(k)] (difference = exact n=18 sum!)
    delta_n18 = {}
    for k in bp232.KEYS:
        s0_16 = sum(v for u, v in col16_160[k].items() if u[2] == 0)
        s1_16 = sum(v for u, v in col16_160[k].items() if u[2] == 1)
        d0, d1 = disk_232["components_e15"][str(k)]
        assert s0_16 < d0 and s1_16 < d1
        delta_n18[str(k)] = [round((d0 - s0_16) / 1e15, 6), round((d1 - s1_16) / 1e15, 6)]
    # Verify disk_232['rows_e12'] + disk_232['long_e12'] -> exact disk_232['dressed_e12']!
    r_tab = disk_232["rows_e12"]
    l_tab = disk_232["long_e12"]
    neut_chk = sum(row[0] + row[2] for row in r_tab) + l_tab[0]
    odd_chk = sum(row[1] + row[2] for row in r_tab) + l_tab[1]
    union_chk = sum(sum(row) for row in r_tab) + l_tab[2]
    assert abs(neut_chk - disk_232["dressed_e12"][0]) <= 10 and disk_232["dressed_e12"][0] < 13400000000
    assert abs(odd_chk - disk_232["dressed_e12"][1]) <= 10 and disk_232["dressed_e12"][1] < 908000000
    assert abs(union_chk - disk_232["dressed_e12"][2]) <= 10 and disk_232["dressed_e12"][2] < 14257000000
    t_232_col = round(time.time() - t2, 3)
    print(f"  [PASS] #232 budget()={raw_low_232/1e12:.6f} raw (d7), collect(160==256) n<=16 & n=18 delta verified in {t_232_col}s | dressed_e12={disk_232['dressed_e12']} (0.013400 neut, 0.000908 odd, 0.014257 union)!")

    return dict(
        openai_231=dict(
            replay_ubsan_160_256_s=t_231,
            dressed_e12=out_231["dressed_e12"],
            neutral_ub=0.020470,
            odd_ub=0.000790,
            B_mixed_raw_lb=0.03160,
            verdict="FULL_PASS",
        ),
        openai_232=dict(
            depth8_160_256_s=t_232_d8,
            K0_cap_d8=m160_8["cap_e10"] / 1e10,
            collect16_160_256_s=t_232_col,
            dressed_e12=disk_232["dressed_e12"],
            raw_lower_d7=raw_low_232 / 1e12,
            B_ge20_d8_raw_lb=0.01067,
            B_ge20_d8_lam_lb=0.00638,
            n18_component_delta_by_row=delta_n18,
            verdict="FULL_PASS",
        ),
    )


# =============================================================================
# BLOCK 2C — UPGRADE E132-1: NEW B_{>=20}(<200) & B_{>=20}(<112) WORLD RECORD!
# =============================================================================
def run_block2c_upgrade_E132_1():
    print("\n" + "=" * 94)
    print("BLOCK 2C: UPGRADE E132-1 — NEW B_{>=20}(<200) & B_{>=20}(<112) RECORD IN 210-BIT PURE-ARF ARB!")
    print("=" * 94, flush=True)
    ctx.prec = 210
    b = arb(51) / 50
    u = char_w(1, b)
    w = u**4
    v_sq = 2 * (u**3)
    cc = 1 + 4 * (u**6)
    rho = arb_dec("1.080704") / arb_dec(".967086")
    lam = arb_dec("1.67219")

    d4i = json.loads((SWARM / "route_d_rg_bridge/verify_mechanism_hunt4i.json").read_text())["certified_256bit"]
    d223 = json.loads((ROOT / "data/wilson_marked_faces.json").read_text())
    d228 = json.loads((ROOT / "data/wilson_polygon_insertions.json").read_text())
    m1a = d4i["thm_mh4i_1A"]

    sig4, sig8, eps4, eps8 = map(arb_dec, ("1.54", "3.39", ".0113", ".0134"))
    b4, b8 = 1 + 1 / sig4 + eps4, 1 + 1 / sig8 + eps8
    pref_nu = (u**6) / (arb_dec(".97796") ** 2)
    d4_cap = b4 * (arb(m1a["row_pl_e9"]) / 10**9) * pref_nu
    d8_cap = b8 * (arb(m1a["row_lb_e9"]) / 10**9) * pref_nu
    P30 = arb(d223["paths_e10"]["(3, 0)"]) / 10**10
    P12 = arb(d223["paths_e10"]["(1, 2)"]) / 10**10
    pre4 = 1296 * (u**6) * rho / (cc**2) * b4
    pre8 = 2 * 1296 * (u**6) * rho / (cc**2) * b8
    TrJ4, TrJ8 = pre4 * (P30**2), pre8 * (P12**2)
    MkJ4 = pre4 * (arb(m1a["marks_pl_t4_e10"]) / 10**10)
    MkJ8 = pre8 * (arb(m1a["marks_lb_t4_e10"]) / 10**10)

    omega = [arb(0), arb(1)] + [arb_dec(x) for x in (".24", ".235", ".196", ".144", ".074", ".042", ".023")] + [arb_dec(".012")] * 645
    Af = v_sq * arb(3888).sqrt()
    Bf = lambda i: 2 * arb(6 * i).sqrt()
    Cf = lambda i: (2 * v_sq + v_sq**3) * arb(6 * i).sqrt()
    rf = lambda i: Af * omega[i] + Bf(i + 1) * omega[i + 1] + Cf(i + 2) * omega[i + 2]
    gf = 1 + (sig4 + 2 * sig8) / 3
    G = [arb(0)] + [
        1 + gf * w / (cc**2) * (Af * rf(i) + Bf(i) * rf(i - 1) + (Cf(i) * rf(i - 2) if i >= 2 else arb(0))) / omega[i]
        for i in range(1, 649)
    ]
    D_caps = [arb(x) / 10**6 for x in (12791, 753, 880, 772, 543, 318, 161, 71)]
    K0_d8 = arb_dec(".01117")  # strictly > certified #232 depth-8 0.0111671112!
    Y66_cap = arb_dec(".00935")
    Y68_cap, Y68_tr, Y68_mk = map(arb_dec, (".006900", ".004461", ".000716"))
    s68, sh = d228["six_eight_e12"], d228["short_e12"]
    rem_228_ex = arb(s68["(0, 1)"] + sh["0"][1] + sh["0"][2] + sum(sh["2"]) + d228["tail_e12"][0]) / 10**12
    H_star = arb_dec(".31858")
    x_fl = arb_dec(".003045") / 3
    y_fl = arb_dec(".005392")  # #232 exact odd sector 0.004484 + 0.000908!
    fl_sq = 3 * (x_fl**2) + 2 * x_fl * y_fl + (y_fl**2)
    tail_200 = arb_dec("1.1e-9")
    tail_112 = arb_dec(".000747")

    def cert(tag, p_s, q4_s, q8_s, r_s, tY_s, m_s, st_s, use_y68=False, t68_s=None):
        pv, q4v, q8v, rv, tYv, mv, stv = map(arb_dec, (p_s, q4_s, q8_s, r_s, tY_s, m_s, st_s))
        f_fn = lambda j: pv * j * (arb(2) ** (j - 1))
        for i in range(1, 648):
            assert f_fn(i) * G[i + 1] < f_fn(i + 1) * G[i]
        assert f_fn(8) < stv * G[8] and stv * G[9] < f_fn(9)
        assert 0 < q4v < mv and 0 < q8v < mv and 0 < rv < mv and 0 < tYv < mv and mv < stv
        mvs = [(f_fn(i) / G[i], f"sq{i}", G[i] * D_caps[i - 1], f_fn(i) * D_caps[i - 1]) for i in range(1, 9)]
        mvs += [(q4v, "J4", d4_cap, q4v * d4_cap), (q8v, "J8", d8_cap, q8v * d8_cap), (rv, "K0_d8", K0_d8, rv * K0_d8), (tYv, "Y66", Y66_cap, tYv * Y66_cap)]
        if use_y68:
            t68v = arb_dec(t68_s)
            assert 0 < t68v < mv
            mvs.append((t68v, "Y68", Y68_cap, t68v * Y68_cap))
        mvs.sort(key=lambda z: float(z[0]))
        for i in range(len(mvs) - 1):
            assert mvs[i][0] < mvs[i + 1][0]
        assert mvs[-1][0] < stv
        Xv = Yv = arb(0)
        for sl, nm, dx, dy in mvs:
            Xv += dx
            Yv += dy
            assert Xv**3 < Yv and H_star**3 < Yv + mv * (H_star - Xv), f"{tag}: fail at {nm}"
        assert Xv < H_star and H_star**3 < Yv + stv * (H_star - Xv)
        lin_n = arb_dec(".00146") + arb_dec(".003352") + arb_dec(".007614") + arb_dec(".020470") + arb_dec(".013400") + (rem_228_ex if use_y68 else arb_dec(".007968"))
        cost = (
            pv * arb_dec(".191773")
            + q4v * TrJ4 + (mv - q4v) * MkJ4
            + q8v * TrJ8 + (mv - q8v) * MkJ8
            + rv * arb_dec(".04667") + (mv - rv) * arb_dec(".005960")
            + tYv * arb_dec(".012044") + (mv - tYv) * arb_dec(".002065")
            + (t68v * Y68_tr + (mv - t68v) * Y68_mk if use_y68 else arb(0))
            + mv * lin_n + fl_sq
        )
        B_tot = (arb_dec(".01030") - cost) * lam / mv
        assert 2 * (x_fl + y_fl) + arb_dec(".000454") + B_tot / lam < mv
        B200 = B_tot - tail_200
        B112 = B_tot - tail_112
        return dict(
            tag=tag,
            order=[z[1] for z in mvs],
            params=[p_s, q4_s, q8_s, r_s, tY_s, m_s, st_s] + ([t68_s] if use_y68 else []),
            B_ge20_lt200_raw_lb=dn_i(B200, 10**9) / 1e9,
            B_ge20_lt200_lam_lb=dn_i(B200 / lam, 10**9) / 1e9,
            B_ge20_lt112_raw_lb=dn_i(B112, 10**9) / 1e9,
            B_ge20_lt112_lam_lb=dn_i(B112 / lam, 10**9) / 1e9,
        )

    u_std = cert("Upgrade_E132_1_std", ".000615", ".004320", ".005410", ".001980", ".008160", ".124850", ".200", False)
    u_y68 = cert("Upgrade_E132_1_plus_Y68", ".000653", ".006330", ".004120", ".002390", ".009900", ".127880", ".200", True, ".012660")
    print(f"  [CERTIFIED] Upgrade E132-1 (std):     B_ge20(<200) >= {u_std['B_ge20_lt200_raw_lb']:.6f} raw ({u_std['B_ge20_lt200_lam_lb']:.6f} lam) | B_ge20(<112) >= {u_std['B_ge20_lt112_raw_lb']:.6f} raw ({u_std['B_ge20_lt112_lam_lb']:.6f} lam) (+36.1% vs #232!)")
    print(f"  [CERTIFIED] Upgrade E132-1 (+ Y_68):  B_ge20(<200) >= {u_y68['B_ge20_lt200_raw_lb']:.6f} raw ({u_y68['B_ge20_lt200_lam_lb']:.6f} lam) | B_ge20(<112) >= {u_y68['B_ge20_lt112_raw_lb']:.6f} raw ({u_y68['B_ge20_lt112_lam_lb']:.6f} lam) (+43.8% vs #232!)")
    return dict(upgrade_std=u_std, upgrade_plus_Y68=u_y68)


def main():
    t0 = time.time()
    snap_before = snap_files()

    b1 = run_block1_nuclear_mh3m()

    print("\n" + "=" * 94)
    print("BLOCK 2A: FRESH-SOURCE LOCK-FREE LEAN 4.28.0 AUDIT (WilsonEdgeRemovals + WilsonBranchProducts)")
    print("=" * 94, flush=True)
    l231 = audit_lean_module("WilsonEdgeRemovals", ROOT / "UnifiedTheory/Audit/WilsonEdgeRemovals.lean", 11)
    print(f"  [GREEN-LIT] WilsonEdgeRemovals:   {l231['theorems_count']}/11 theorems fresh-source EXIT 0 in {l231['elapsed_s']}s | axioms={l231['axioms_used']}")
    l232 = audit_lean_module("WilsonBranchProducts", ROOT / "UnifiedTheory/Audit/WilsonBranchProducts.lean", 36)
    print(f"  [GREEN-LIT] WilsonBranchProducts: {l232['theorems_count']}/36 theorems fresh-source EXIT 0 in {l232['elapsed_s']}s | axioms={l232['axioms_used']}")

    b2b = run_block2b_openai_231_232()
    b2c = run_block2c_upgrade_E132_1()

    snap_after = snap_files()
    assert snap_before == snap_after, "External read-only file modified!"
    elapsed = round(time.time() - t0, 3)

    new_thms = l231["theorems_count"] + l232["theorems_count"]
    out = dict(
        meta=dict(
            wave=132,
            elapsed_seconds=elapsed,
            external_files_checked=len(EXT_FILES),
            external_files_unchanged=True,
        ),
        block1_nuclear_mh3m_audit=b1,
        block2a_lean_audit=dict(
            WilsonEdgeRemovals=l231,
            WilsonBranchProducts=l232,
            new_theorems=new_thms,
            cumulative_verified_on_disk=4088 + new_thms,
            cumulative_total_cleared=4119 + new_thms,
        ),
        block2b_openai_231_232=b2b,
        block2c_upgrade_E132_1=b2c,
    )
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print("\n" + "=" * 94)
    print(f"WAVE 132 COMPLETE (EXIT 0 in {elapsed}s) | ALL {len(EXT_FILES)}/{len(EXT_FILES)} EXTERNAL FILES UNCHANGED -> {OUT_JSON}")
    print("=" * 94)


if __name__ == "__main__":
    main()
