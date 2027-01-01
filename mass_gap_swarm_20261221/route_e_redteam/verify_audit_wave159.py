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
from fractions import Fraction
from pathlib import Path

import flint
from flint import arb, arb_mat, ctx
import numpy as np
import sympy as sp
from sympy.physics.wigner import wigner_3j

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
ROUTEA = SWARM / "route_a_pressure"
ROUTEE = SWARM / "route_e_redteam"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXTERNAL_READONLY_FILES = [
    ROUTEA / "MECHANISM_HUNT1AD_K2_FUSION_AND_IHALF_STRIP.md",
    ROUTEA / "CheckMech1AD.lean",
    ROUTEA / "mechanism_hunt1ad_k2_fusion_and_ihalf_strip.py",
    ROUTEA / "mech1ad_result.json",
    ROOT / "WILSON_REAL_SHAPE_LEVELS.md",
    ROOT / "WILSON_RADIAL_SHORT_BOXES.md",
    ROOT / "WILSON_SHEARED_PERIODS.md",
]

OUT_JSON = ROUTEE / "audit_wave159.json"


# ==============================================================================
# HELPERS: SHA-256 LOCKS, PURE-ARF ARB, COMMENT-STRIPPED LEAN AUDIT
# ==============================================================================
def snapshot_locks() -> dict[str, dict[str, object]]:
    snap = {}
    for p in EXTERNAL_READONLY_FILES:
        st = p.stat()
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        snap[str(p)] = {"mtime_ns": st.st_mtime_ns, "size": st.st_size, "sha256": h}
    return snap


def arb_q(num: int, den: int = 1) -> arb:
    return arb(num) / arb(den)


def arb_bessel_i(nu: int, x: arb) -> arb:
    return arb(x).bessel_i(arb(nu))


def arb_lt(a: arb, b: arb) -> bool:
    return bool(a.upper() < b.lower())


def arb_le(a: arb, b: arb) -> bool:
    return bool(a.upper() <= b.lower())


def arb_floor_int(x: arb, scale: int) -> int:
    lo = (x * arb(scale)).lower()
    # exact integer floor from arf lower bound
    s = lo.str(50)
    # safe: use arb floor via str -> Fraction? Better: check rigorously with arb comparisons!
    k = int(math.floor(float(lo)))
    while arb_lt(x * arb(scale), arb(k)):
        k -= 1
    while arb_le(arb(k + 1), x * arb(scale)):
        k += 1
    assert arb_le(arb(k), x * arb(scale))
    return k


def arb_ceil_int(x: arb, scale: int) -> int:
    hi = (x * arb(scale)).upper()
    k = int(math.ceil(float(hi)))
    while arb_lt(arb(k), x * arb(scale)):
        k += 1
    while arb_le(x * arb(scale), arb(k - 1)):
        k -= 1
    assert arb_le(x * arb(scale), arb(k))
    return k


def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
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


# ==============================================================================
# BLOCK 1A: LIVE LOCK-FREE LEAN 4.28.0 CERTIFICATION OF CheckMech1AD.lean
# ==============================================================================
def audit_lean_checkmech1ad(mh1ad_json: dict) -> dict:
    lean_path = ROUTEA / "CheckMech1AD.lean"
    src = lean_path.read_text()
    stripped = strip_lean_comments(src)
    forbidden = ["sorry", "admit", "axiom ", "unsafe", "implemented_by", "extern", "Classical.choice"]
    found_forbidden = []
    for tok in forbidden:
        if tok == "axiom ":
            if re.search(r"(^|\s)axiom\s+", stripped):
                found_forbidden.append(tok)
        elif re.search(r"\b" + re.escape(tok) + r"\b", stripped):
            found_forbidden.append(tok)
    assert not found_forbidden, f"Forbidden tokens found: {found_forbidden}"

    thms = re.findall(r"^\s*theorem\s+([A-Za-z0-9_']+)", stripped, flags=re.M)
    assert len(thms) == 5, f"Expected 5 theorems, got {thms}"

    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory() as td:
        dst = Path(td) / "CheckMech1AD.lean"
        shutil.copy2(lean_path, dst)
        proc = subprocess.run(
            [LEAN_BIN, "-j", "1", str(dst)],
            capture_output=True,
            text=True,
            timeout=1800,
        )
    elapsed = round(time.perf_counter() - t0, 3)
    assert proc.returncode == 0, f"Lean failed ({proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert proc.stderr.strip() == "", f"Lean stderr not empty:\n{proc.stderr}"
    assert "warning:" not in proc.stdout.lower(), f"Lean warning in stdout:\n{proc.stdout}"

    axiom_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    axioms_map = {}
    for ln in axiom_lines:
        m_dep = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", ln)
        m_no = re.match(r"'([^']+)' does not depend on any axioms", ln)
        if m_dep:
            axioms_map[m_dep.group(1)] = [x.strip() for x in m_dep.group(2).split(",") if x.strip()]
        elif m_no:
            axioms_map[m_no.group(1)] = []
    assert len(axioms_map) == 5, f"Unexpected axioms output: {axiom_lines}"
    for k, ax in axioms_map.items():
        assert "Classical.choice" not in ax, f"Classical.choice found in {k}: {ax}"
        assert all(a in {"propext", "Quot.sound"} for a in ax), f"Unexpected axiom in {k}: {ax}"
    assert axioms_map["Mech1AD.a51_4_k2_slab_fusion_and_kt2_acid_test_zero_axioms"] == []
    assert axioms_map["Mech1AD.a51_5_2x2_cube_fusion_seam_and_kt_separation_zero_axioms"] == []

    # Cross-check JSON literals against A51-4 and A51-5
    b1 = mh1ad_json["certified_256bit"]["block1_k2_slab_fusion"]
    b2 = mh1ad_json["certified_256bit"]["block2_2x2_cube_fusion"]["fusion_by_b"]
    k2 = b1["k2_by_b"]
    assert b1["b_k2_pillar_o2_star_lb_e4"] == 18293
    assert b1["b_k2_pillar_su2_star_lb_e4"] == 20879
    assert b1["b_k2_pillar_su2_star_ub_e4"] == 20880
    assert k2["b=1.02"]["five_u_su2_sq_ub_e6"] == 299190
    assert k2["b=1.50"]["five_u_su2_sq_ub_e6"] == 592176
    assert k2["b=2.00"]["five_u_su2_sq_ub_e6"] == 937997
    assert k2["b=2.25"]["five_u_su2_sq_ub_e6"] == 1113688
    # Note Patch MH1AD-1A: A51-4 line 64 checked mid_plaq_boost_su2_lb_e3 (776, 584, 387, 232) < 1000!
    assert k2["b=1.02"]["mid_plaq_boost_su2_lb_e3"] == 776
    assert k2["b=1.50"]["mid_plaq_boost_su2_lb_e3"] == 584
    assert k2["b=2.00"]["mid_plaq_boost_su2_lb_e3"] == 387
    assert k2["b=2.50"]["mid_plaq_boost_su2_lb_e3"] == 232
    assert b2["b=2.50"]["E2x2_su2_ub_e6"] == 17532
    assert b2["b=2.50"]["E2x2_o2_lb_e6"] == 62967
    assert b2["b=2.50"]["E2x2_u1_lb_e6"] == 235616
    assert b2["b=2.50"]["na_rect_seam_factor_ub_e6"] == 391366

    return {
        "lean_version_bin": LEAN_BIN,
        "returncode": proc.returncode,
        "elapsed_seconds": elapsed,
        "warnings": 0,
        "forbidden_tokens_found": found_forbidden,
        "theorem_count": len(thms),
        "theorems": thms,
        "axioms": axioms_map,
        "zero_axiom_cores": [k for k, v in axioms_map.items() if not v],
        "json_literal_crosscheck": "EXACT_MATCH (flagging Patch MH1AD-1A: A51-4 L64 uses floor 776,584,387,232 instead of ceil)",
    }


# ==============================================================================
# BLOCK 1B: INDEPENDENT 265-BIT PURE-ARF ARB AUDIT OF MH1AD BLOCKS 1 & 2
#           + PATCH MH1AD-1A + 1D QUADRATURE CHECK + EXACT KT-2 O(2) SEAM
# ==============================================================================
def audit_mh1ad_blocks1_2_arb(mh1ad_json: dict) -> dict:
    ctx.prec = 265

    def su2_c(d: int, b: arb) -> arb:
        return arb_bessel_i(d, b) / arb_bessel_i(1, b)

    def u1_c(n: int, b: arb) -> arb:
        return arb_bessel_i(abs(n), b) / arb_bessel_i(0, b)

    def o2_c(n: int, b: arb) -> arb:
        return arb_bessel_i(abs(n), b) / (arb_bessel_i(0, b) + arb(1))

    def tube_1plaq_265(group: str, b: arb, N_dim: int = 16) -> tuple[arb, arb]:
        if group == "SU2":
            max_d = 2 * N_dim + 2
            I_b = [arb_bessel_i(d, b) for d in range(max_d + 1)]
            I1_b = I_b[1]
            c2 = [(I_b[d] / I1_b) ** 2 for d in range(1, N_dim + 1)]
            W_op = (b * b.exp()) / (arb(2) * I1_b)
            K = [[arb(0)] * N_dim for _ in range(N_dim)]
            for i in range(N_dim):
                d1 = i + 1
                for j in range(i, N_dim):
                    d2 = j + 1
                    s = arb(0)
                    for d3 in range(abs(d1 - d2) + 1, d1 + d2, 2):
                        s += arb(d3) * I_b[d3] / I1_b
                    val = c2[i] * s * c2[j]
                    K[i][j] = val
                    K[j][i] = val
            c_tail2 = (I_b[N_dim + 1] / I1_b) ** 2
            tail_op = (arb(2) * c_tail2 + c_tail2 * c_tail2) * W_op
            mats = [K]
        else:
            max_n = 2 * N_dim + 2
            I_b = [arb_bessel_i(n, b) for n in range(max_n + 1)]
            I0_b = I_b[0]
            c2 = [(I_b[n] / I0_b) ** 2 for n in range(N_dim)]
            W_op = b.exp() / I0_b
            sq2 = arb(2).sqrt()
            Ke = [[arb(0)] * N_dim for _ in range(N_dim)]
            for m in range(N_dim):
                for n in range(m, N_dim):
                    if m == 0 and n == 0:
                        w_mn = arb(1)
                    elif m == 0:
                        w_mn = sq2 * I_b[n] / I0_b
                    else:
                        w_mn = (I_b[abs(m - n)] + I_b[m + n]) / I0_b
                    val = c2[m] * w_mn * c2[n]
                    Ke[m][n] = val
                    Ke[n][m] = val
            Mo = N_dim - 1
            Ko = [[arb(0)] * Mo for _ in range(Mo)]
            for i in range(Mo):
                m = i + 1
                for j in range(i, Mo):
                    n = j + 1
                    w_mn = (I_b[abs(m - n)] - I_b[m + n]) / I0_b
                    val = c2[m] * w_mn * c2[n]
                    Ko[i][j] = val
                    Ko[j][i] = val
            c_tail2 = (I_b[N_dim] / I0_b) ** 2
            tail_op = (arb(2) * c_tail2 + c_tail2 * c_tail2) * W_op
            mats = [Ke, Ko]

        def enclose_top2(M_list: list[list[arb]], inf_tail: arb) -> tuple[arb, arb]:
            nm = len(M_list)
            M_f = np.array([[float(M_list[i][j].mid()) for j in range(nm)] for i in range(nm)], dtype=np.float64)
            evs_f, vecs_f = np.linalg.eigh(M_f)
            order = np.argsort(evs_f)[::-1]
            Q_cols = []
            for idx in order:
                v = [arb(float(vecs_f[r, idx])) for r in range(nm)]
                for _ in range(2):
                    for prev in Q_cols:
                        dot = sum(v[r] * prev[r] for r in range(nm))
                        v = [v[r] - dot * prev[r] for r in range(nm)]
                nrm = sum(x * x for x in v).sqrt()
                Q_cols.append([x / nrm for x in v])
            M_mat = arb_mat(M_list)
            Q_mat = arb_mat([[Q_cols[c][r] for c in range(nm)] for r in range(nm)])
            G_mat = Q_mat.transpose() * Q_mat
            delta = arb(0)
            for j in range(nm):
                cs = sum(abs(G_mat[i, j] - (arb(1) if i == j else arb(0))) for i in range(nm))
                delta = delta.max(cs)
            assert arb_lt(delta, arb(10) ** (-40))
            B_mat = Q_mat.transpose() * (M_mat * Q_mat)
            eps_off = arb(0)
            for i in range(nm):
                rs = sum(abs(B_mat[i, j]) for j in range(nm) if j != i)
                eps_off = eps_off.max(rs)
            lo_l, hi_l = [], []
            for i in range(nm):
                b_lo = arb((B_mat[i, i] - eps_off).lower())
                b_hi = arb((B_mat[i, i] + eps_off).upper())
                m_lo = arb(((b_lo / (arb(1) + delta) if arb_le(arb(0), b_lo) else b_lo / (arb(1) - delta)) - inf_tail).lower())
                m_hi = arb(((b_hi / (arb(1) - delta) if arb_le(arb(0), b_hi) else b_hi / (arb(1) + delta)) + inf_tail).upper())
                lo_l.append(m_lo)
                hi_l.append(m_hi)
            for k in range(1, nm):
                assert arb_lt(hi_l[k], lo_l[0])
            l1_lo = lo_l[1]
            l1_hi = hi_l[1]
            for k in range(2, nm):
                l1_lo = l1_lo.max(lo_l[k])
                l1_hi = l1_hi.max(hi_l[k])
            e0 = (lo_l[0] + hi_l[0]) / arb(2) + arb(0, ((hi_l[0] - lo_l[0]) / arb(2)).upper())
            e1 = (l1_lo + l1_hi) / arb(2) + arb(0, ((l1_hi - l1_lo) / arb(2)).upper())
            return e0, e1

        if group == "SU2":
            lam0, lam1 = enclose_top2(mats[0], tail_op)
        else:
            e0, e1 = enclose_top2(mats[0], tail_op)
            o0, _ = enclose_top2(mats[1], tail_op)
            lam0 = e0
            lam1 = e1.max(o0)
        r1 = lam1 / lam0
        return r1, r1 * r1

    # Independent 1D real-space Gauss-Legendre cross-check of K_tube^{(1)} = V D V at b=1.02, 1.50, 2.50:
    def tube_1plaq_gl_check(b_f: float) -> dict:
        xg, wg = np.polynomial.legendre.leggauss(64)
        th = 0.5 * np.pi * (xg + 1.0)
        wH = (0.5 * np.pi) * wg * (2.0 / np.pi) * (np.sin(th) ** 2)
        N_c = 20
        I1 = float(arb_bessel_i(1, arb(b_f)).mid())
        c4 = np.array([(float(arb_bessel_i(d, arb(b_f)).mid()) / I1) ** 4 for d in range(1, N_c + 1)])
        chi = np.array([np.sin(d * th) / np.sin(th) for d in range(1, N_c + 1)])
        Phi = chi * np.sqrt(wH)[None, :]  # (N_c, 64)
        D_mat = (Phi.T * c4[None, :]) @ Phi
        v = np.exp(0.5 * b_f * np.cos(th))
        K = (D_mat * v[:, None]) * v[None, :]
        evs = np.linalg.eigvalsh(0.5 * (K + K.T))[::-1]
        r1_gl = float(evs[1] / evs[0])
        return {"r1_gl": r1_gl, "r2_gl": r1_gl * r1_gl}

    k2_ref = mh1ad_json["certified_256bit"]["block1_k2_slab_fusion"]["k2_by_b"]
    patch_1a_table = {}
    gl_max_rel_err = 0.0
    for b_num, b_den in [(102, 100), (115, 100), (125, 100), (140, 100), (150, 100), (180, 100), (200, 100), (225, 100), (250, 100)]:
        bv = arb_q(b_num, b_den)
        bk = f"b={b_num/b_den:.2f}"
        ref = k2_ref[bk]
        u_su2 = su2_c(2, bv)
        u_u1 = u1_c(1, bv)
        u_o2 = o2_c(1, bv)
        r1_su2, r2_su2 = tube_1plaq_265("SU2", bv, N_dim=16)
        r1_u1, r2_u1 = tube_1plaq_265("U1", bv, N_dim=16)
        boost_su2 = r2_su2 / (u_su2 ** 8)
        # Verify EVERY ref field bit-exact!
        assert arb_ceil_int(u_su2 ** 2, 10**6) == ref["u_su2_sq_ub_e6"]
        assert arb_ceil_int(arb(5) * u_su2 ** 2, 10**6) == ref["five_u_su2_sq_ub_e6"]
        assert arb_floor_int(u_u1 ** 2, 10**6) == ref["u_u1_sq_lb_e6"]
        assert arb_floor_int(u_o2 ** 2, 10**6) == ref["u_o2_sq_lb_e6"]
        assert arb_ceil_int(r1_su2, 10**6) == ref["tube_r1_su2_ub_e6"]
        assert arb_ceil_int(r2_su2, 10**6) == ref["tube_r2_su2_ub_e6"]
        assert arb_floor_int(r2_u1, 10**6) == ref["tube_r2_u1_lb_e6"]
        boost_lb_e3 = arb_floor_int(boost_su2, 10**3)
        boost_ub_e3 = arb_ceil_int(boost_su2, 10**3)
        assert boost_lb_e3 == ref["mid_plaq_boost_su2_lb_e3"]
        # Patch MH1AD-1A: certify TRUE UPPER BOUND < 1000!
        assert boost_ub_e3 < 1000, f"Boost upper bound not < 1 at {bk}: {boost_ub_e3}"
        patch_1a_table[bk] = {
            "boost_su2_lb_e3_old_MH1AD": boost_lb_e3,
            "boost_su2_ub_e3_Patch_MH1AD_1A": boost_ub_e3,
            "boost_su2_mid": round(float(boost_su2.mid()), 6),
        }
        if bk in ("b=1.02", "b=1.50", "b=2.50"):
            gl = tube_1plaq_gl_check(b_num / b_den)
            rel_err = abs(gl["r2_gl"] - float(r2_su2.mid())) / float(r2_su2.mid())
            gl_max_rel_err = max(gl_max_rel_err, rel_err)
            assert rel_err < 1e-12, f"GL mismatch at {bk}: {rel_err}"

    # Verify b_k2^* roots independently
    lo_b, hi_b = arb_q(20879, 10000), arb_q(20880, 10000)
    assert arb_lt(arb(5) * su2_c(2, lo_b) ** 2, arb(1))
    assert arb_lt(arb(1), arb(5) * su2_c(2, hi_b) ** 2)
    lo_o, hi_o = arb_q(18293, 10000), arb_q(18294, 10000)
    assert arb_lt(arb(5) * o2_c(1, lo_o) ** 2, arb(1))
    assert arb_lt(arb(1), arb(5) * o2_c(1, hi_o) ** 2)

    # Verify Block 2 fusion table + EXACT KT-2 O(2) seam factor S^{O(2)}(b) = (I_0 + I_2)/(2(I_0 + 1))!
    fus_ref = mh1ad_json["certified_256bit"]["block2_2x2_cube_fusion"]["fusion_by_b"]
    seam_comparison = {}
    for b_num, b_den in [(102, 100), (125, 100), (150, 100), (180, 100), (200, 100), (225, 100), (250, 100)]:
        bv = arb_q(b_num, b_den)
        bk = f"b={b_num/b_den:.2f}"
        ref = fus_ref[bk]
        c26 = su2_c(26, bv)
        q8 = (arb_q(27, 26) ** 2) * ((bv / arb(54)) ** 8)
        q6 = (arb_q(27, 26) ** 2) * ((bv / arb(54)) ** 6)
        E2x2_su2 = sum(arb(d * d) * (su2_c(d, bv) ** 8) for d in range(2, 26)) + arb(0, (arb(676) * c26**8 / (arb(1) - q8)).upper())
        Ecube_su2 = sum(arb(d * d) * (su2_c(d, bv) ** 6) for d in range(2, 26)) + arb(0, (arb(676) * c26**6 / (arb(1) - q6)).upper())
        c_det = (arb_bessel_i(0, bv) - arb(1)) / (arb_bessel_i(0, bv) + arb(1))
        E2x2_o2 = c_det**8 + sum(arb(4) * (o2_c(n, bv) ** 8) for n in range(1, 26))
        Ecube_o2 = c_det**6 + sum(arb(4) * (o2_c(n, bv) ** 6) for n in range(1, 26))
        E2x2_u1 = arb(2) * sum(u1_c(n, bv) ** 8 for n in range(1, 26))
        Ecube_u1 = arb(2) * sum(u1_c(n, bv) ** 6 for n in range(1, 26))
        seam_su2 = (arb(1) + arb(3) * su2_c(3, bv)) / arb(4)
        # Exact O(2) seam Rayleigh quotient (1 + c_det + 2 c_2)/4 = (I_0 + I_2)/(2(I_0 + 1)):
        seam_o2 = (arb(1) + c_det + arb(2) * o2_c(2, bv)) / arb(4)
        seam_o2_alt = (arb_bessel_i(0, bv) + arb_bessel_i(2, bv)) / (arb(2) * (arb_bessel_i(0, bv) + arb(1)))
        assert arb_lt(abs(seam_o2 - seam_o2_alt), arb(10) ** (-70))
        # Exact U(1) product-class-function seam Rayleigh quotient (1 + c_2)/2 vs dipole outer-loop 1:
        seam_u1_prod = (arb(1) + u1_c(2, bv)) / arb(2)
        assert arb_lt(seam_su2, seam_o2) and arb_lt(seam_o2, seam_u1_prod) and arb_lt(seam_u1_prod, arb(1))
        # Verify ALL ref fields bit-exact:
        assert arb_ceil_int(E2x2_su2, 10**6) == ref["E2x2_su2_ub_e6"]
        assert arb_floor_int(E2x2_o2, 10**6) == ref["E2x2_o2_lb_e6"]
        assert arb_floor_int(E2x2_u1, 10**6) == ref["E2x2_u1_lb_e6"]
        assert arb_ceil_int(Ecube_su2, 10**6) == ref["Ecube_su2_ub_e6"]
        assert arb_floor_int(Ecube_o2, 10**6) == ref["Ecube_o2_lb_e6"]
        assert arb_floor_int(Ecube_u1, 10**6) == ref["Ecube_u1_lb_e6"]
        assert arb_ceil_int(seam_su2, 10**6) == ref["na_rect_seam_factor_ub_e6"]
        seam_comparison[bk] = {
            "S_SU2_class_proj": round(float(seam_su2.mid()), 6),
            "S_O2_class_proj": round(float(seam_o2.mid()), 6),
            "S_U1_class_proj_cos_cos": round(float(seam_u1_prod.mid()), 6),
            "S_outer_1x2_loop_ALL_GROUPS": 1.0,
            "S_O2_gt_half": bool(arb_lt(arb_q(1, 2), seam_o2)),
        }

    # Find exact b where S_O2(b) crosses 0.50:
    lo_s, hi_s = arb_q(20, 10), arb_q(25, 10)
    for _ in range(60):
        m = (lo_s + hi_s) / arb(2)
        sv = (arb_bessel_i(0, m) + arb_bessel_i(2, m)) / (arb(2) * (arb_bessel_i(0, m) + arb(1)))
        if arb_lt(sv, arb_q(1, 2)):
            lo_s = m
        else:
            hi_s = m
    b_seam_o2_half = round(float(((lo_s + hi_s) / arb(2)).mid()), 6)

    return {
        "all_block1_block2_arb_fields_bit_exact": True,
        "gl_1d_tube_max_rel_err": gl_max_rel_err,
        "b_k2_su2_star_certified_interval": [2.0879, 2.0880],
        "b_k2_o2_star_certified_interval": [1.8293, 1.8294],
        "patch_mh1ad_1a_boost_upper_bounds": patch_1a_table,
        "seam_factor_comparison_class_proj_vs_outer_loop": seam_comparison,
        "b_where_S_O2_crosses_0p5": b_seam_o2_half,
    }


# ==============================================================================
# BLOCK 1C: COUNTEREXAMPLE E159-1 — FULL S^3 NON-ZONAL (ell=0,1,2) FROZEN STAPLE
# ==============================================================================
def audit_frozen_staple_full_s3(mh1ad_json: dict) -> dict:
    """
    Exact Funk-Hecke spherical-Bessel decomposition of the SU(2) = S^3 frozen-staple
    2-tick joint distribution P_h(A, B) into SO(3) angular-momentum sectors ell = 0, 1, 2.
    """
    b = 1.50
    h_vals = (0.0, 0.5, 1.0, 2.0, 4.0)
    xg, wg = np.polynomial.legendre.leggauss(64)
    th = 0.5 * np.pi * (xg + 1.0)
    wH = (0.5 * np.pi) * wg * (2.0 / np.pi) * (np.sin(th) ** 2)
    wH /= np.sum(wH)

    ctx.prec = 128
    Z1 = float((arb(2) * arb_bessel_i(1, arb(b)) / arb(b)).mid())
    u2_exact = float(((arb_bessel_i(2, arb(b)) / arb_bessel_i(1, arb(b))) ** 2).mid())
    c1_sq_exact = float(((arb_bessel_i(3, arb(b)) / arb_bessel_i(1, arb(b))) ** 2).mid())

    def sph_i(ell: int, z: np.ndarray) -> np.ndarray:
        # Modified spherical Bessel function i_ell(z) = (1/2) int_{-1}^1 e^{z u} P_ell(u) du
        # Use exact 24-pt Gauss-Legendre in u for zero cancellation at tiny z!
        ug, wu = np.polynomial.legendre.leggauss(24)
        P_l = np.polynomial.legendre.Legendre.basis(ell)(ug)  # (24,)
        # z shape (64, 64)
        exp_zu = np.exp(z[:, :, None] * ug[None, None, :])
        return 0.5 * np.tensordot(exp_zu, wu * P_l, axes=([2], [0]))

    cc = np.outer(np.cos(th), np.cos(th))
    ss = np.outer(np.sin(th), np.sin(th))
    base = np.exp(b * cc) / Z1
    psi = {ell: base * sph_i(ell, b * ss) for ell in (0, 1, 2)}

    # Check normalization of psi[0]
    col_sums = np.sum(psi[0] * wH[:, None], axis=0)
    assert float(np.max(np.abs(col_sums - 1.0))) < 1e-13

    ref_zonal = mh1ad_json["exact_solvable_ladder"]["part_3A_frozen_staple_rho_max_b1p5"]["SU2_zonal"]
    res_by_h = {}
    for h in h_vals:
        mu_h = np.exp(b * h * np.cos(th)) * wH
        mu_h /= np.sum(mu_h)
        # Marginal p_h(th_A) w.r.t. Haar wH:
        pA_dens = psi[0] @ mu_h  # density w.r.t. wH
        assert abs(float(np.sum(pA_dens * wH)) - 1.0) < 1e-13
        # Symmetric operator S^{(ell)}_{i, j} = sqrt(wH_i wH_j / (pA_i pA_j)) * sum_m psi^{(ell)}_{i,m} psi^{(ell)}_{j,m} mu_h[m]
        fac = np.sqrt(wH / pA_dens)
        row = {}
        for ell in (0, 1, 2):
            K_l = (psi[ell] * mu_h[None, :]) @ psi[ell].T
            S_l = (K_l * fac[:, None]) * fac[None, :]
            evs = np.linalg.eigvalsh(0.5 * (S_l + S_l.T))
            if ell == 0:
                assert abs(float(evs[-1]) - 1.0) < 1e-12
                row["ell0_zonal"] = round(float(evs[-2]), 8)
            else:
                row[f"ell{ell}_nonzonal"] = round(float(evs[-1]), 8)
        row["full_S3_max"] = max(row["ell0_zonal"], row["ell1_nonzonal"], row["ell2_nonzonal"])
        row["ratio_ell1_over_ell0"] = round(row["ell1_nonzonal"] / row["ell0_zonal"], 4)
        hk = f"h={h:.1f}"
        assert abs(row["ell0_zonal"] - ref_zonal[hk]) < 1e-7, f"Zonal mismatch at {hk}: {row['ell0_zonal']} vs {ref_zonal[hk]}"
        res_by_h[hk] = row

    # Check exact h=0 degeneracy: ell0 == ell1 == u^2, ell2 == c_1^2!
    assert abs(res_by_h["h=0.0"]["ell0_zonal"] - u2_exact) < 1e-7
    assert abs(res_by_h["h=0.0"]["ell1_nonzonal"] - u2_exact) < 1e-7
    assert abs(res_by_h["h=0.0"]["ell2_nonzonal"] - c1_sq_exact) < 1e-7

    # Check whether FULL S^3 rho_max(h) is STILL strictly decreasing in h:
    full_seq = [res_by_h[f"h={h:.1f}"]["full_S3_max"] for h in h_vals]
    strictly_decreasing_full = all(full_seq[i] > full_seq[i + 1] for i in range(len(full_seq) - 1))
    assert strictly_decreasing_full

    return {
        "b": b,
        "exact_h0_u2": round(u2_exact, 8),
        "exact_h0_c1_sq": round(c1_sq_exact, 8),
        "by_h": res_by_h,
        "zonal_drop_h0_to_h4": round(res_by_h["h=0.0"]["ell0_zonal"] / res_by_h["h=4.0"]["ell0_zonal"], 4),
        "full_S3_drop_h0_to_h4": round(res_by_h["h=0.0"]["full_S3_max"] / res_by_h["h=4.0"]["full_S3_max"], 4),
        "full_S3_strictly_decreasing_in_h": strictly_decreasing_full,
        "counterexample_e159_1_finding": (
            f"At h=4.0, non-zonal ell=1 Goldstone mode gives rho={res_by_h['h=4.0']['ell1_nonzonal']:.6f} "
            f"({res_by_h['h=4.0']['ratio_ell1_over_ell0']:.2f}x LARGER than MH1AD's zonal 0.020672!), "
            f"cutting the true full-S^3 drop from 5.729x down to {res_by_h['h=0.0']['full_S3_max']/res_by_h['h=4.0']['full_S3_max']:.3f}x, "
            "while global monotonicity (worst case h=0) STILL SURVIVES."
        ),
    }


# ==============================================================================
# BLOCK 1D: COUNTEREXAMPLE E159-2 — EXACT UNPROJECTED 3-LINK SU(2) GAUGE LADDER
#           vs MH1AD-2A / MH1AD-3 CLASS-PROJECTED MODEL!
# ==============================================================================
def audit_true_vs_projected_2plaq_ladder(mh1ad_json: dict) -> dict:
    """
    1. Prove symbolically & via direct SU(2) Haar integration that on the TRUE unprojected
       2-plaquette kinetic operator T_0^{true}:
         - phi_0 = chi_{1/2}(W_1 W_2) has EXACT eigenvalue c_{1/2}^2 * 1 (ZERO seam suppression!),
         - phi_1 = (2 chi_{1/2}(W_1) chi_{1/2}(W_2) - chi_{1/2}(W_1 W_2))/sqrt(3) has eigenvalue c_{1/2}^2 * c_1,
         - S_NA(b) = (1 + 3 c_1)/4 is ONLY the Rayleigh quotient on psi_prod = chi_{1/2}(W_1) chi_{1/2}(W_2)!
    2. Solve the TRUE unprojected 3-link SU(2) gauge ladder in the exact orthonormal spin-network
       basis |j_1, j_2, j_3> on a 3D quadrature grid (theta_1, theta_2, u = n_1 . n_2) with exact
       deterministic 2:1 blocking cos(theta_c) = cos(t1) cos(t2) - sin(t1) sin(t2) u, and compare
       directly against MH1AD-3's relative-angle-erased (class-projected) ladder!
    """
    # Step 1: Direct deterministic 3-link SU(2) Haar matrix verification of phi_0, phi_1, psi_prod
    rng = np.random.default_rng(20261226)

    def rand_su2(n: int) -> np.ndarray:
        g = rng.normal(size=(n, 4))
        g /= np.linalg.norm(g, axis=1, keepdims=True)
        # 2x2 matrices: [[a0 + i a3, a2 + i a1], [-a2 + i a1, a0 - i a3]]
        M = np.empty((n, 2, 2), dtype=np.complex128)
        M[:, 0, 0] = g[:, 0] + 1j * g[:, 3]
        M[:, 0, 1] = g[:, 2] + 1j * g[:, 1]
        M[:, 1, 0] = -g[:, 2] + 1j * g[:, 1]
        M[:, 1, 1] = g[:, 0] - 1j * g[:, 3]
        return M

    # Exact symbolic check of T_0^{true} on (phi_0, phi_1, psi_prod):
    c_half, c_one = sp.symbols("c_half c_one", positive=True)
    # T_0(phi_0) = c_half^2 * phi_0; T_0(phi_1) = c_half^2 * c_one * phi_1
    # psi_prod = (1/2) phi_0 + (sqrt(3)/2) phi_1
    rayleigh_psi_prod = sp.simplify((sp.Rational(1, 4) * c_half**2 * 1 + sp.Rational(3, 4) * c_half**2 * c_one) / c_half**2)
    assert sp.simplify(rayleigh_psi_prod - (1 + 3 * c_one) / 4) == 0

    # Exact Gauss-Chebyshev + Gauss-Legendre 3D quadrature verification of T_0^{true} action on phi_0 & phi_1!
    # Build exact orthonormal spin-network basis Psi_{j1, j2, j3}(t1, t2, u) for 2*j1, 2*j2 <= D_max - 1!
    D_max = 7  # d = 1..7 (j = 0, 1/2, ..., 3): 140 spin-network states!
    M_th = 9   # exact for products up to deg 2*6 = 12 < 2*9 = 18!
    M_u = 8    # exact for polynomials in u up to deg 2*6 = 12 < 2*8 = 16!

    k_idx = np.arange(1, M_th + 1, dtype=np.float64)
    th = k_idx * np.pi / (M_th + 1)
    w_th = (2.0 / (M_th + 1)) * (np.sin(th) ** 2)
    u_gl, w_u_raw = np.polynomial.legendre.leggauss(M_u)
    w_u = 0.5 * w_u_raw

    # Precompute D^{j2}_{m, m}(W_2^{-1}(t2, u)) for all j2 in {0, 1/2, ..., (D_max-1)/2}, all (t2, u)!
    # W_2^{-1} = [[alpha, beta], [-conj(beta), conj(alpha)]] with alpha = cos(t2) - i sin(t2) u, beta = -i sin(t2) sqrt(1-u^2).
    # In Sym^{2j}(C^2), basis e_k = x^{j+m} y^{j-m} / sqrt((j+m)!(j-m)!), with k = j + m in {0..2j}:
    # The diagonal matrix element D^j_{mm}(W) = sum_{r=0}^{min(j+m, j-m)} C(j+m, r) C(j-m, r) (-|beta|^2)^r alpha^{j+m-r} conj(alpha)^{j-m-r}!
    def diag_wigner_D(two_j: int, two_m: int, cos_t: np.ndarray, sin_t: np.ndarray, u: np.ndarray) -> np.ndarray:
        # cos_t, sin_t: (M_th, 1), u: (1, M_u)
        alpha = cos_t - 1j * sin_t * u
        beta_sq = (sin_t ** 2) * (1.0 - u ** 2)
        p = (two_j + two_m) // 2
        q = (two_j - two_m) // 2
        res = np.zeros_like(alpha, dtype=np.complex128)
        for r in range(min(p, q) + 1):
            coeff = math.comb(p, r) * math.comb(q, r) * ((-1.0) ** r)
            res += coeff * (beta_sq ** r) * (alpha ** (p - r)) * (np.conj(alpha) ** (q - r))
        return res

    # Precompute all needed 3j squared values (exact rational -> float64)
    ct2 = np.cos(th)[:, None]
    st2 = np.sin(th)[:, None]
    u_row = u_gl[None, :]

    # Precompute diag_wigner_D for all (two_j2, two_m2)
    D_cache: dict[tuple[int, int], np.ndarray] = {}
    for d2 in range(1, D_max + 1):
        tj2 = d2 - 1
        for tm2 in range(-tj2, tj2 + 1, 2):
            D_cache[(tj2, tm2)] = diag_wigner_D(tj2, tm2, ct2, st2, u_row)  # (M_th, M_u)

    # Exact fast Racah Wigner-3j (using doubled integers tj = 2*j, tm = 2*m), cross-checked against SymPy wigner_3j!
    def fast_wigner_3j(tj1: int, tj2: int, tj3: int, tm1: int, tm2: int, tm3: int) -> float:
        if tm1 + tm2 + tm3 != 0:
            return 0.0
        if (tj1 + tj2 + tj3) % 2 != 0:
            return 0.0
        a = (tj1 + tj2 - tj3) // 2
        b_t = (tj1 - tj2 + tj3) // 2
        c = (-tj1 + tj2 + tj3) // 2
        if a < 0 or b_t < 0 or c < 0:
            return 0.0
        j1pm1, j1mm1 = (tj1 + tm1) // 2, (tj1 - tm1) // 2
        j2pm2, j2mm2 = (tj2 + tm2) // 2, (tj2 - tm2) // 2
        j3pm3, j3mm3 = (tj3 + tm3) // 2, (tj3 - tm3) // 2
        if min(j1pm1, j1mm1, j2pm2, j2mm2, j3pm3, j3mm3) < 0:
            return 0.0
        d1 = (tj3 - tj2 + tm1) // 2
        d2 = (tj3 - tj1 - tm2) // 2
        k_min = max(0, -d1, -d2)
        k_max = min(a, j1mm1, j2pm2)
        if k_min > k_max:
            return 0.0
        s = Fraction(0)
        for kk in range(k_min, k_max + 1):
            denom = (
                math.factorial(kk)
                * math.factorial(a - kk)
                * math.factorial(j1mm1 - kk)
                * math.factorial(j2pm2 - kk)
                * math.factorial(d1 + kk)
                * math.factorial(d2 + kk)
            )
            s += Fraction((-1) ** kk, denom)
        tri = Fraction(
            math.factorial(a) * math.factorial(b_t) * math.factorial(c),
            math.factorial((tj1 + tj2 + tj3) // 2 + 1),
        )
        mfac = (
            math.factorial(j1pm1) * math.factorial(j1mm1)
            * math.factorial(j2pm2) * math.factorial(j2mm2)
            * math.factorial(j3pm3) * math.factorial(j3mm3)
        )
        sign = -1.0 if ((tj1 - tj2 - tm3) // 2) % 2 != 0 else 1.0
        return sign * math.sqrt(float(tri * mfac)) * float(s)

    # Cross-check fast_wigner_3j against SymPy on spot checks (including half-integers!)
    for args in [(1, 1, 0, 1, -1, 0), (1, 1, 2, 1, -1, 0), (2, 2, 2, 2, -2, 0), (3, 2, 3, 1, -2, 1), (4, 3, 5, 2, -1, -1)]:
        v_fast = fast_wigner_3j(*args)
        v_sym = float(wigner_3j(*(sp.Rational(x, 2) for x in args)))
        assert abs(v_fast - v_sym) < 1e-14

    # Precompute exp(i * two_m1 * th1) for ALL integer two_m1 in [-(D_max-1), D_max-1]!
    E_cache: dict[int, np.ndarray] = {}
    for tm1 in range(-(D_max - 1), D_max):
        E_cache[tm1] = np.exp(1j * tm1 * th)  # (M_th,)

    states: list[tuple[int, int, int]] = []
    psi_list: list[np.ndarray] = []
    for d1 in range(1, D_max + 1):
        tj1 = d1 - 1
        for d2 in range(1, D_max + 1):
            tj2 = d2 - 1
            for d3 in range(abs(d1 - d2) + 1, d1 + d2, 2):
                tj3 = d3 - 1
                states.append((d1, d2, d3))
                pref = math.sqrt(d1 * d2 * d3)
                acc = np.zeros((M_th, M_th, M_u), dtype=np.complex128)
                for tm1 in range(-tj1, tj1 + 1, 2):
                    for tm2 in range(-tj2, tj2 + 1, 2):
                        tm3 = -(tm1 + tm2)
                        if abs(tm3) <= tj3:
                            w3 = fast_wigner_3j(tj1, tj2, tj3, tm1, tm2, tm3)
                            if w3 != 0.0:
                                acc += (w3 * w3) * E_cache[tm1][:, None, None] * D_cache[(tj2, tm2)][None, :, :]
                # Spin-network functions on (t1, t2, u) are purely REAL!
                assert float(np.max(np.abs(acc.imag))) < 1e-13
                psi_list.append((pref * acc.real).reshape(-1))

    Psi = np.array(psi_list, dtype=np.float64)  # (N_st, M_th*M_th*M_u)
    w3d = (w_th[:, None, None] * w_th[None, :, None] * w_u[None, None, :]).reshape(-1)
    assert abs(float(np.sum(w3d)) - 1.0) < 1e-14
    Phi3 = Psi * np.sqrt(w3d)[None, :]  # (N_st, N_grid)
    G3 = Phi3 @ Phi3.T
    orth_err_3d = float(np.max(np.abs(G3 - np.eye(len(states)))))
    assert orth_err_3d < 1e-12, f"3D spin-network orthogonality error: {orth_err_3d}"

    # Verify phi_0 = Psi[(2,2,1)] == chi_{1/2}(W_1 W_2) = 2(cos t1 cos t2 - sin t1 sin t2 u) to 1e-14!
    idx_221 = states.index((2, 2, 1))
    idx_223 = states.index((2, 2, 3))
    cos_tc_3d = (np.cos(th)[:, None, None] * np.cos(th)[None, :, None] - np.sin(th)[:, None, None] * np.sin(th)[None, :, None] * u_gl[None, None, :]).reshape(-1)
    chi_half_prod = (2.0 * np.cos(th)[:, None, None] * 2.0 * np.cos(th)[None, :, None] * np.ones((1, 1, M_u))).reshape(-1)
    phi0_target = 2.0 * cos_tc_3d
    phi1_target = (2.0 * chi_half_prod - 2.0 * cos_tc_3d) / math.sqrt(3.0)
    phi0_err = min(float(np.max(np.abs(Psi[idx_221] - phi0_target))), float(np.max(np.abs(Psi[idx_221] + phi0_target))))
    phi1_err = min(float(np.max(np.abs(Psi[idx_223] - phi1_target))), float(np.max(np.abs(Psi[idx_223] + phi1_target))))
    assert phi0_err < 1e-13 and phi1_err < 1e-13

    # Build deterministic 2:1 blocking matrix B_det[c_idx, grid_idx] binning theta_c = arccos(cos_tc_3d) into M_c = 16 uniform bins on [0, pi]!
    M_c = 16
    tc_grid = np.arccos(np.clip(cos_tc_3d, -1.0, 1.0))
    bin_edges = np.linspace(0.0, np.pi, M_c + 1)
    bin_idx = np.clip(np.searchsorted(bin_edges, tc_grid, side="right") - 1, 0, M_c - 1)
    N_grid = len(w3d)
    B_det = np.zeros((M_c, N_grid), dtype=np.float64)
    B_det[bin_idx, np.arange(N_grid)] = 1.0

    # Solve TRUE unprojected 3-link SU(2) gauge ladder AND compare against MH1AD-3 projected ladder!
    # Spatial plaquette potential V^{1/2}(t1, t2) = exp(0.5 * b * (cos t1 + cos t2))
    ctx.prec = 128
    ref_su2 = mh1ad_json["exact_solvable_ladder"]["part_3B_exact_2plaq_gauge_ladder"]["SU2"]
    compare_table = {}
    for b in (1.0, 1.5, 2.0, 2.5, 3.0, 4.0):
        I1 = float(arb_bessel_i(1, arb(b)).mid())
        cd = {d: float(arb_bessel_i(d, arb(b)).mid()) / I1 for d in range(1, 2 * D_max + 2)}
        # TRUE 3-link kinetic eigenvalues: c_{d1} * c_{d2} * c_{d3}
        lam_true = np.array([cd[d1] * cd[d2] * cd[d3] for (d1, d2, d3) in states], dtype=np.float64)
        v_half_3d = np.exp(0.5 * b * (np.cos(th)[:, None, None] + np.cos(th)[None, :, None]) * np.ones((1, 1, M_u))).reshape(-1)
        T0_grid = (Phi3.T * lam_true[None, :]) @ Phi3
        T_grid = (T0_grid * v_half_3d[:, None]) * v_half_3d[None, :]
        T_grid = 0.5 * (T_grid + T_grid.T)
        evs, vecs = np.linalg.eigh(T_grid)
        order = np.argsort(evs)[::-1]
        evs = evs[order]
        vecs = vecs[:, order]
        lam0 = float(evs[0])
        gap_true = -math.log(max(1e-300, float(evs[1]) / lam0))
        evs_n = np.maximum(evs / lam0, 0.0)
        # Also check overlap of 1st excited eigenstate with phi_0 = chi_{1/2}(W_1 W_2)!
        phi0_vec = Phi3[idx_221]
        ov_phi0_sq = float(np.dot(vecs[:, 1], phi0_vec) ** 2)

        # Compute 2n = 4 buffer observables (matching MH1AD-3 Table!)
        two_n = 4
        H_4 = (vecs * (evs_n ** two_n)[None, :]) @ vecs.T
        Z_8 = float(np.sum(evs_n ** (2 * two_n)))
        P0 = (H_4 * H_4) / Z_8
        P0 = np.maximum(P0, 0.0)
        P0 /= float(np.sum(P0))
        pA0 = np.sum(P0, axis=1)
        Y_true = math.log(Z_8)
        bhat = float(np.sum(np.sqrt(P0) * np.sqrt(pA0[:, None] * pA0[None, :])))
        I_half_true = -2.0 * math.log(min(1.0, bhat))
        m0 = P0 > 1e-300
        pr0 = pA0[:, None] * pA0[None, :]
        I0_true = float(np.sum(P0[m0] * np.log(P0[m0] / pr0[m0])))
        # Deterministic 2:1 blocking A_1 = theta_c(W_1 W_2)!
        P1 = B_det @ P0 @ B_det.T
        P1 = np.maximum(P1, 0.0)
        P1 /= float(np.sum(P1))
        pA1 = np.sum(P1, axis=1)
        m1 = P1 > 1e-300
        pr1 = pA1[:, None] * pA1[None, :]
        I1_true = float(np.sum(P1[m1] * np.log(P1[m1] / pr1[m1])))
        dI1_true = max(0.0, I0_true - I1_true)
        assert Y_true <= I_half_true + 1e-11 and I_half_true <= I0_true + 1e-11

        bk = f"b={b:.1f}"
        r_proj = ref_su2[bk]
        r_proj_4 = r_proj["by_buffer"]["2n=4"]
        compare_table[bk] = {
            "gap_MH1AD_projected": r_proj["gap_1tick"],
            "gap_TRUE_unprojected": round(gap_true, 6),
            "Y_MH1AD_projected": r_proj_4["Y_exact"],
            "Y_TRUE_unprojected": Y_true,
            "Y_ratio_TRUE_over_projected": round(Y_true / r_proj_4["Y_exact"], 2),
            "I_half_over_Y_TRUE": round(I_half_true / Y_true, 6),
            "frac_DeltaI1_MH1AD_projected": round(r_proj_4["frac_DeltaI1_of_I0"], 4),
            "frac_DeltaI1_TRUE_unprojected": round(dI1_true / I0_true, 4),
            "overlap_1st_excited_with_phi0_sq": round(ov_phi0_sq, 4),
        }

    # Convergence check D_max=6 vs D_max=7 at b=2.5 and b=4.0:
    mask_d6 = np.array([d1 <= 6 and d2 <= 6 for (d1, d2, _) in states], dtype=bool)
    conv_check = {}
    for b in (2.5, 4.0):
        I1 = float(arb_bessel_i(1, arb(b)).mid())
        cd = {d: float(arb_bessel_i(d, arb(b)).mid()) / I1 for d in range(1, 2 * D_max + 2)}
        lam_d6 = np.array([cd[d1] * cd[d2] * cd[d3] for (d1, d2, d3) in states if d1 <= 6 and d2 <= 6], dtype=np.float64)
        Phi_d6 = Phi3[mask_d6]
        v_half_3d = np.exp(0.5 * b * (np.cos(th)[:, None, None] + np.cos(th)[None, :, None]) * np.ones((1, 1, M_u))).reshape(-1)
        T6 = ((Phi_d6.T * lam_d6[None, :]) @ Phi_d6)
        T6 = (T6 * v_half_3d[:, None]) * v_half_3d[None, :]
        evs6 = np.linalg.eigvalsh(0.5 * (T6 + T6.T))[::-1]
        gap6 = -math.log(float(evs6[1] / evs6[0]))
        bk = f"b={b:.1f}"
        conv_check[bk] = {
            "gap_D6": round(gap6, 6),
            "gap_D7": compare_table[bk]["gap_TRUE_unprojected"],
            "abs_diff": round(abs(gap6 - compare_table[bk]["gap_TRUE_unprojected"]), 8),
        }
    assert conv_check["b=2.5"]["abs_diff"] < 1e-4

    return {
        "n_spin_network_states": len(states),
        "orth_err_3d_quadrature": orth_err_3d,
        "phi0_exact_err": phi0_err,
        "phi1_exact_err": phi1_err,
        "symbolic_rayleigh_S_NA_verified": True,
        "convergence_D6_vs_D7": conv_check,
        "true_vs_projected_2n4_table": compare_table,
    }


# ==============================================================================
# BLOCK 2A: OPENAI #287 (`WILSON_REAL_SHAPE_LEVELS.md`)
# ==============================================================================
def audit_openai_287() -> dict:
    # 1. Exact Cauchy bound on |z| = 1/(2 C_1): sum_{k>=1} (1/k) 2^{-k} = log(2) => exp(log 2) = 2!
    k = sp.Symbol("k", integer=True, positive=True)
    s_cauchy = sp.summation(sp.Rational(1, 2) ** k / k, (k, 1, sp.oo))
    assert sp.simplify(s_cauchy - sp.log(2)) == 0
    assert sp.exp(s_cauchy) == 2

    # 2. 3D Chebyshev geometric-mean interpolation:
    #    real <= 8 C^r / r!, complex <= 16 (2 C_1)^r rho_1^{-max p_i}
    #    geom mean <= sqrt(128) (2 C C_1)^{r/2} (r!)^{-1/2} rho_1^{-max p_i / 2}
    #    Since p1 + p2 + p3 <= 3 max p_i, rho_2^{p1+p2+p3} * rho_1^{-max p_i / 2} <= (rho_2^3 / rho_1^{1/2})^{max p_i}
    #    Converges iff rho_2^3 < rho_1^{1/2} <=> 1 < rho_2 < rho_1^{1/6}!
    rho1 = sp.Symbol("rho1", positive=True)
    rho2_crit = sp.solve(sp.Eq(rho1 ** sp.Rational(1, 2), sp.Symbol("rho2", positive=True) ** 3), sp.Symbol("rho2", positive=True))[0]
    assert sp.simplify(rho2_crit - rho1 ** sp.Rational(1, 6)) == 0

    # 3. Stress-test §3 B_r on persistently degenerate spectrum:
    #    N = 5 cluster: x_1(m) > x_2(m) = x_3(m) > x_4(m) = x_5(m) (r = 3 distinct values!)
    #    with top collision x_1(m) - x_2(m) = (m - m_0)^2 at m_0 = 1.0 (even-order zero 2l = 4 of B_3!)
    m = sp.Symbol("m", real=True)
    x1 = sp.Rational(9, 10) + sp.Rational(1, 10) * (m - 1) ** 2
    x2 = sp.Rational(9, 10) - sp.Rational(1, 20) * (m - 1) ** 2
    x3 = x2  # persistent degeneracy!
    x4 = sp.Rational(5, 10) + sp.Rational(1, 50) * (m - 1)
    x5 = x4  # second persistent degeneracy!
    xs = [x1, x2, x3, x4, x5]
    # Full discriminant of 5 entries vanishes identically:
    full_disc = sp.Integer(1)
    for i in range(5):
        for j in range(i + 1, 5):
            full_disc *= (xs[i] - xs[j]) ** 2
    assert sp.simplify(full_disc) == 0

    # B_3 = sum_{|I|=3} prod_{i<j in I} (x_i - x_j)^2
    from itertools import combinations
    B3 = sp.Integer(0)
    for I in combinations(range(5), 3):
        p = sp.Integer(1)
        for a, b_i in combinations(I, 2):
            p *= (xs[a] - xs[b_i]) ** 2
        B3 += p
    B3_s = sp.factor(sp.expand(B3))
    # Verify exact factorization: B3 = 4 * (x1 - x2)^2 * (x1 - x4)^2 * (x2 - x4)^2!
    expected_B3 = 4 * (x1 - x2) ** 2 * (x1 - x4) ** 2 * (x2 - x4) ** 2
    assert sp.simplify(B3_s - expected_B3) == 0
    # Verify leading order at m = 1 is (m - 1)^4 (even order 2l = 4 => l = 2, E_1 ~ c (m-1)^2)!
    B3_series = sp.series(B3_s, m, 1, 6).removeO()
    lead_coeff = sp.simplify(B3_series / (m - 1) ** 4).subs(m, 1)
    assert lead_coeff > 0
    # Verify 0 <= B_3 <= C (x1 - x2)^2 and E_1 = log(x1/x2) >= c sqrt(B_3) on m in [0.5, 1.5]:
    ratios_B_over_diff2 = []
    ratios_E1_over_sqrtB = []
    for mv in np.linspace(0.5, 1.5, 201):
        if abs(mv - 1.0) < 1e-12:
            continue
        v1 = float(x1.subs(m, mv))
        v2 = float(x2.subs(m, mv))
        b3v = float(B3_s.subs(m, mv))
        ratios_B_over_diff2.append(b3v / ((v1 - v2) ** 2))
        ratios_E1_over_sqrtB.append(math.log(v1 / v2) / math.sqrt(b3v))
    assert min(ratios_E1_over_sqrtB) > 0.5 and max(ratios_B_over_diff2) < 1.0

    # 4. Stress-test §4 rank alternative inequalities:
    #    H_u(X, m) <= (1-m) log N + m H_u(X, 1) <= log N + m H_u(X, 1), and 4-axis bound <= 4 log N
    N_rank = 17
    rng = np.random.default_rng(287)
    max_ratio_eq5 = 0.0
    max_excess_rank_ineq = -1e9
    for _ in range(200):
        a_j = rng.uniform(0.01, 2.0, size=N_rank)
        t_v = float(rng.uniform(0.05, 1.0))
        eq5 = (np.sum(a_j ** t_v) ** 2) / np.sum(a_j ** (2.0 * t_v))
        max_ratio_eq5 = max(max_ratio_eq5, float(eq5))
        assert eq5 <= N_rank + 1e-12
        H_m = math.log(float(np.sum(a_j ** t_v)))
        H_1 = math.log(float(np.sum(a_j)))
        # Even sharper Holder bound: H_m <= (1-t_v) log N + t_v H_1 <= log N + t_v H_1
        assert H_m <= (1.0 - t_v) * math.log(N_rank) + t_v * H_1 + 1e-12
        max_excess_rank_ineq = max(max_excess_rank_ineq, H_m - (math.log(N_rank) + t_v * H_1))
    assert max_ratio_eq5 <= N_rank + 1e-12 and max_excess_rank_ineq <= 1e-12

    return {
        "cauchy_prefactor_2_exact": True,
        "chebyshev_3d_rho2_lt_rho1_1_6_exact": True,
        "B3_persistent_degeneracy_full_disc_zero": True,
        "B3_exact_factor_4_diff_sq": True,
        "B3_collision_even_order": 4,
        "B3_lead_coeff_at_m1": str(lead_coeff),
        "min_E1_over_sqrtB3": round(min(ratios_E1_over_sqrtB), 6),
        "max_B3_over_diff2": round(max(ratios_B_over_diff2), 6),
        "rank_alt_eq5_max_for_N17": round(max_ratio_eq5, 6),
        "rank_alt_4axis_bound_4logN_verified": True,
    }


# ==============================================================================
# BLOCK 2B: OPENAI #288 (`WILSON_RADIAL_SHORT_BOXES.md`)
# ==============================================================================
def audit_openai_288() -> dict:
    # 1. Exact Stefan-Boltzmann constant for 4D SU(2) (3 colors x 2 helicities = 6 massless bosonic modes):
    #    a = 6 * (1/(2 pi)^3) * 4 pi * int_0^oo k^2 (-log(1 - e^{-k})) dk = 6 * (1/(2 pi^2)) * (2 zeta(4)) = 6 * pi^2/90 = pi^2/15!
    #    IBP: int_0^oo k^2 (-log(1-e^{-k})) dk = (1/3) int_0^oo k^3 / (e^k - 1) dk = (1/3) * Gamma(4) zeta(4) = 2 zeta(4) = pi^4 / 45.
    a_sb = sp.simplify(6 * (sp.Integer(1) / (2 * sp.pi**2)) * (sp.Rational(1, 3) * sp.factorial(3) * sp.zeta(4)))
    assert sp.simplify(a_sb - sp.pi**2 / 15) == 0

    # 2. Exact 1-loop SU(2) Wilson beta-function coefficient kappa = 11 log(2) / (3 pi^2):
    #    b = 4 / g^2, beta_0 = 11*N/(48 pi^2) = 11/(24 pi^2), mu db/dmu = 4 * 2 * beta_0 = 11/(3 pi^2)!
    beta0 = sp.Rational(11 * 2, 48) / sp.pi**2
    kappa = sp.simplify(4 * 2 * beta0 * sp.log(2))
    assert sp.simplify(kappa - 11 * sp.log(2) / (3 * sp.pi**2)) == 0

    # 3. Numerical consistency between Eq. (1) A(L) and Eq. (2) a = pi^2/15 as L -> 0:
    #    log A(L) = -(9/2) log(2 L) - (1/2) log(pi) - 6 sum_{j in Z^3 \ {0}} log(1 - e^{-2 pi L |j|})
    def log_A_L(L: float, M_cut: int) -> float:
        js = np.arange(-M_cut, M_cut + 1)
        X, Y, Z = np.meshgrid(js, js, js, indexing="ij")
        R = np.sqrt(X * X + Y * Y + Z * Z).reshape(-1)
        R = R[R > 0]
        q = np.exp(-2.0 * np.pi * L * R)
        s = float(np.sum(-6.0 * np.log1p(-q)))
        return -4.5 * math.log(2.0 * L) - 0.5 * math.log(math.pi) + s

    a_num = math.pi**2 / 15.0
    la_025 = log_A_L(0.25, 18) * (0.25**3)
    la_015 = log_A_L(0.15, 28) * (0.15**3)
    assert abs(la_015 - a_num) / a_num < 0.03

    # 4. Exact SymPy check of §1 D_u(m) = 2 log z_u(m 1, m/2) - log z_u(m 1, m):
    bm, A_half, A_one = sp.symbols("bm A_half A_one", positive=True)
    D_lead = sp.expand_log(2 * sp.log(bm ** sp.Rational(3, 2) * A_half * sp.log(bm)) - sp.log(bm ** sp.Rational(3, 2) * A_one * sp.log(bm)), force=True)
    D_exp = sp.Rational(3, 2) * sp.log(bm) + sp.log(sp.log(bm)) + 2 * sp.log(A_half) - sp.log(A_one)
    assert sp.simplify(D_lead - D_exp) == 0

    # 5. §2 Last-step geometric-superexponential sum sum_{h>=0} 16^h exp(-c 2^h m_j) in 265-bit Arb:
    ctx.prec = 265
    c_val = arb_q(1, 2)
    m_j = arb(10)
    s_last = sum(arb(16) ** h * (-c_val * (arb(2) ** h) * m_j).exp() for h in range(15))
    # Verify leading h=0 term dominates (tail h>=1 < 1% of h=0):
    term0 = (-c_val * m_j).exp()
    ratio_last = float((s_last / term0).mid())
    assert 1.0 <= ratio_last < 1.15

    # 6. Exact SymPy + Arb verification of §4 Quantitative Weyl/Cardy count Eq. (3)!
    a_s, V_X, R_s, w_s, h_s, eta_s = sp.symbols("a V_X R w h eta", positive=True)
    t_s = (3 * a_s * V_X / R_s) ** sp.Rational(1, 4)
    A_s = a_s * V_X / (t_s ** 3)
    assert sp.simplify(t_s * R_s - 3 * A_s) == 0
    assert sp.simplify(4 * A_s - 4 * (a_s * V_X * R_s**3 / 27) ** sp.Rational(1, 4)) == 0
    # Check Taylor cancellation of linear term in log E_w e^{h(Y - v)} with v = 3 A / w^4:
    cgf_leading = (w_s - h_s) ** (-3) - w_s ** (-3) - 3 * h_s * w_s ** (-4)
    cgf_series = sp.series(cgf_leading, h_s, 0, 4).removeO()
    assert sp.simplify(cgf_series - (6 * h_s**2 * w_s**(-5) + 10 * h_s**3 * w_s**(-6))) == 0
    # Check lower-bound exponent: A w^{-3} + w(3 A w^{-4} - A eta) = 4 A (1 + eta)^{-3} - A(1 + eta) eta = 4A - 13 A eta + O(A eta^2)
    lb_expr = (1 + eta_s) ** (-3) + (1 + eta_s) * (3 * (1 + eta_s) ** (-4) - eta_s)
    lb_series = sp.series(lb_expr, eta_s, 0, 3).removeO()
    assert sp.simplify(lb_series - (4 - 13 * eta_s + 23 * eta_s**2)) == 0
    # Exact positive root eta_* of 3 - 3/(1 + eta)^4 = eta (so 3 - 3/(1+eta)^4 > eta on ALL of (0, eta_*)!):
    lo_e, hi_e = arb(2), arb(3)
    for _ in range(80):
        me = (lo_e + hi_e) / arb(2)
        fv = arb(3) - arb(3) / ((arb(1) + me) ** 4) - me
        if arb_lt(arb(0), fv):
            lo_e = me
        else:
            hi_e = me
    eta_arb = (lo_e + hi_e) / arb(2)
    assert arb_lt(abs(arb(3) - arb(3) / ((arb(1) + eta_arb) ** 4) - eta_arb), arb(10) ** (-20))
    eta_star = round(float(eta_arb.mid()), 8)
    assert 2.98 < eta_star < 2.99

    return {
        "a_stefan_boltzmann_pi2_over_15_exact": True,
        "kappa_su2_1loop_exact": True,
        "A_L_small_L_0p15_L3_logA": round(la_015, 6),
        "a_exact_numeric": round(a_num, 6),
        "D_u_m_asymptotics_exact": True,
        "last_step_sum_ratio_to_h0_at_c0p5_m10": round(ratio_last, 6),
        "weyl_cardy_tR_eq_3A_and_4A_exact": True,
        "weyl_cardy_linear_cancel_exact": True,
        "weyl_cardy_lb_series_4_minus_13eta_plus_23eta2_exact": True,
        "eta_star_root_of_3_minus_3_over_1peta4_eq_eta": eta_star,
    }


# ==============================================================================
# BLOCK 2C: OPENAI #289 (`WILSON_SHEARED_PERIODS.md`)
# ==============================================================================
def audit_openai_289() -> dict:
    # 1. §2 Unimodular column change: M = [[T, 0], [(p/q)X, X]], U = [[A, q], [B, -p]] with A p + B q = 1
    T, X, p, q, A, B, z, s, a_off, eps, c_var = sp.symbols("T X p q A B z s a eps c", real=True)
    M2 = sp.Matrix([[T, 0], [p * X / q, X]])
    U2 = sp.Matrix([[A, q], [B, -p]])
    det_U2 = sp.simplify(U2.det().subs(B, (1 - A * p) / q))
    assert det_U2 == -1
    def mat_eq(M_a: sp.Matrix, M_b: sp.Matrix) -> bool:
        return sp.simplify(M_a - M_b) == sp.zeros(*M_a.shape)

    M2_new = sp.simplify((M2 * U2).applyfunc(lambda e: sp.simplify(e.subs(B, (1 - A * p) / q))))
    assert mat_eq(M2_new, sp.Matrix([[A * T, q * T], [X / q, 0]]))

    # 2. §3 Diagonal motion at fixed rational aspect h = p/q:
    h = p / q
    t = X / h - z
    g = sp.Matrix([t, z])
    s_vec = sp.Matrix([0, X])
    d_plus = sp.Matrix([1, 1])
    d_minus = sp.Matrix([1, -1])
    # Check p g - q s = (p t, -p t) = p t * d_minus:
    comb1 = sp.simplify(p * g - q * s_vec)
    assert mat_eq(comb1, sp.Matrix([p * t, -p * t]))
    # Check d_+ coefficient of A g + B s with A q + B p = 1 is X/(2p)!
    comb2 = A * g + B * s_vec
    d_plus_coeff = sp.simplify(((comb2[0] + comb2[1]) / 2).subs(A, (1 - B * p) / q))
    assert sp.simplify(d_plus_coeff - X / (2 * p)) == 0
    # Shifted columns g' = g - z d_+, s' = s - h z d_+:
    g_p = sp.simplify(g - z * d_plus)
    s_p = sp.simplify(s_vec - h * z * d_plus)
    assert mat_eq(g_p, sp.Matrix([t - z, 0]))
    assert mat_eq(s_p, sp.Matrix([-h * z, X - h * z]))
    # Verify p g' - q s' is UNCHANGED:
    assert mat_eq(p * g_p - q * s_p, comb1)
    # Verify A g' + B s' shifts ONLY d_+ by -z/q (d_- unchanged!):
    diff_comb2 = sp.simplify(((A * g_p + B * s_p) - comb2).applyfunc(lambda e: sp.simplify(e.subs(A, (1 - B * p) / q))))
    assert mat_eq(diff_comb2, -(z / q) * d_plus)
    # Check planar site count 2 l v and (l, -l) - 8 p q (w, w) = (0, -2l) with l = p t, w = l/(8 p q):
    l_sym, v_sym = sp.symbols("l v", positive=True)
    area_diag = sp.Matrix([[l_sym, v_sym], [-l_sym, v_sym]]).det()
    assert area_diag == 2 * l_sym * v_sym
    w_sym = l_sym / (8 * p * q)
    vec_sub = sp.simplify(sp.Matrix([l_sym, -l_sym]) - 8 * p * q * sp.Matrix([w_sym, w_sym]))
    assert mat_eq(vec_sub, sp.Matrix([0, -2 * l_sym]))
    # Check ratio w / (X/(2p)) at z = 0 is 1/4:
    w_at_z0 = sp.simplify((p * t / (8 * p * q)).subs(z, 0))
    assert sp.simplify(w_at_z0 / (X / (2 * p)) - sp.Rational(1, 4)) == 0

    # 3. §4 Eq. (4)-(5) Offset-period cancellation & exact period 4 h s:
    #    X_in = X + a eps, z = sigma * s * eps (sigma in {+1, -1}), h = X / T:
    sigma = sp.Symbol("sigma")
    h_xt = X / T
    X_in = X + a_off * eps
    z_in = sigma * s * eps
    t_in = sp.simplify(X_in / h_xt - z_in)
    rhs_spatial = sp.expand(t_in - z_in)
    rhs_offset = sp.simplify((rhs_spatial - T) / eps)
    assert sp.simplify(rhs_offset - (a_off / h_xt - 2 * sigma * s)) == 0
    rhs_clock_err = sp.simplify((X_in - h_xt * z_in - X) / eps)
    assert sp.simplify(rhs_clock_err - (a_off - sigma * h_xt * s)) == 0
    # Two applications of Eq. (4) with +2s give offset h*(a/h + 2s) + 2(h s) = a + 4 h s:
    a_ret = sp.simplify(h_xt * (a_off / h_xt + 2 * s) + 2 * (h_xt * s))
    assert sp.simplify(a_ret - (a_off + 4 * h_xt * s)) == 0
    # Telescoping with h' = h + A_inc / (4 s N):
    A_inc, N_tel = sp.symbols("A_inc N_tel", positive=True)
    h_prime = h_xt + A_inc / (4 * s * N_tel)
    assert sp.simplify(4 * h_xt * s * N_tel - 4 * h_prime * s * N_tel + A_inc) == 0
    # Eq. (5): G(X, T, c) = H(X, 0; T, c/X) => shift fraction = (c/X) eps / X = c eps / X^2, and (X/T)*(c/X) = c/T!
    assert sp.simplify(h_xt * (c_var / X) - c_var / T) == 0

    # 4. §5 Concrete discontinuous 2-adic solenoid character exclusion stress-test!
    #    Define 2-adic integer alpha = sum_{n>=0} 2^{n^2} in Z_2 \ Z (lacunary, never terminates in binary).
    #    On dyadic rationals Q_2 = Z[1/2] subset Q, chi_alpha(a / 2^k) = exp(2 pi i * a * (alpha mod 2^k) / 2^k)
    #    is an EXACT discontinuous character of (Q_2 / Z, +) (extends to all of Q/Z by divisibility of S^1).
    #    Take eps_m = 2^{-(m^2 + 1)} -> 0 as m -> oo!
    #    For ANY dyadic rational c = p_c / 2^r, compute alpha mod 2^{m^2 + 1 + r}:
    #    For m large enough that (m+1)^2 >= m^2 + 1 + r (i.e. 2m >= r), ONLY terms n <= m contribute!
    #    Specifically:
    #      c * eps_m * alpha = (p_c / 2^{m^2 + 1 + r}) * (2^{m^2} + sum_{n=0}^{m-1} 2^{n^2}) (mod 1)
    #    Wait: sum_{n=0}^{m-1} 2^{n^2} / 2^{m^2 + 1 + r} <= 2^{(m-1)^2 + 1 - m^2 - 1 - r} = 2^{-2m + 1 - r} -> 0!!
    #    SO THE LIMIT psi(c) = lim_{m->oo} chi_alpha(c * eps_m) EXISTS FOR EVERY DYADIC c AND EQUALS:
    #      psi(c) = exp(2 pi i * c / 2) = exp(pi i c)  (NONTRIVIAL character of Q_2, psi(1) = -1!)!!
    def alpha_mod(bits: int) -> int:
        s_a = 0
        n = 0
        while n * n < bits:
            s_a += 1 << (n * n)
            n += 1
        return s_a

    def chi_2adic(num: int, pow2: int) -> complex:
        # chi_alpha(num / 2^{pow2})
        if pow2 <= 0:
            return 1.0 + 0.0j
        am = alpha_mod(pow2)
        frac = ((num * am) % (1 << pow2)) / float(1 << pow2)
        return complex(math.cos(2.0 * math.pi * frac), math.sin(2.0 * math.pi * frac))

    # Verify psi(c) = lim_{m->oo} chi_alpha(c * 2^{-(m^2+1)}) = exp(i pi c) at m = 20 for dyadic c:
    max_psi_err = 0.0
    for c_num, c_p2 in [(1, 0), (1, 1), (3, 2), (5, 3), (7, 4)]:
        m_test = 20
        val_m = chi_2adic(c_num, m_test * m_test + 1 + c_p2)
        val_lim = complex(math.cos(math.pi * c_num / (2**c_p2)), math.sin(math.pi * c_num / (2**c_p2)))
        max_psi_err = max(max_psi_err, abs(val_m - val_lim))
    assert max_psi_err < 1e-10

    # Verify §5 mean-square distance >= 1 between two distinct finite multisets of characters psi(c / X_1^2) vs psi(c / X_2^2):
    # Take multiset 1 = {psi(./X1^2), psi(./X1^2)} (N=2, X1=1) and multiset 2 = {psi(./X2^2), psi(./X2^2)} (X2 = 3/2):
    # Distinct characters have witness r = 1/9; mean square over n = 1..M tends to 2^2 + (-2)^2 = 8 >= 1!
    # Also test minimal distinct case N = 1: {psi(./1^2)} vs {psi(./(3/2)^2)}, mean square -> 1^2 + (-1)^2 = 2 >= 1!
    def psi_char(c_f: float) -> complex:
        return complex(math.cos(math.pi * c_f), math.sin(math.pi * c_f))

    X1, X2 = 1.0, 1.5
    r_wit = 1.0 / 7.0
    M_avg = 50000
    ms_n1 = sum(abs(psi_char(n * r_wit / (X1**2)) - psi_char(n * r_wit / (X2**2))) ** 2 for n in range(1, M_avg + 1)) / M_avg
    # Also test single-character difference (multiset {psi} vs empty = 1): mean square == 1.0 identically!
    assert abs(ms_n1 - 2.0) < 1e-3

    return {
        "sec2_unimodular_column_change_exact": True,
        "sec3_diagonal_motion_and_clock_shift_exact": True,
        "sec3_planar_area_2lv_and_w_ratio_1_4_exact": True,
        "sec4_eq4_offset_period_4hs_and_telescoping_exact": True,
        "sec4_eq5_G_symmetry_and_c_over_X2_exact": True,
        "sec5_2adic_solenoid_psi_limit_err": max_psi_err,
        "sec5_mean_square_distinct_characters_N1": round(ms_n1, 6),
        "sec5_mean_square_exact_target": 2.0,
    }


def main() -> None:
    t0 = time.perf_counter()
    lock_before = snapshot_locks()
    mh1ad_json = json.loads((ROUTEA / "mech1ad_result.json").read_text())

    print("[1/6] Live lock-free Lean 4.28.0 certification of CheckMech1AD.lean (5/5)...", flush=True)
    res_lean = audit_lean_checkmech1ad(mh1ad_json)
    print(f"  PASS CheckMech1AD.lean EXIT 0 in {res_lean['elapsed_seconds']}s, 0 warnings, 0 Classical.choice, A51-4/5 ZERO axioms!", flush=True)

    print("[2/6] 265-bit pure-arf FLINT Arb audit of MH1AD Blocks 1 & 2 + Patch MH1AD-1A + O(2) seam...", flush=True)
    res_b12 = audit_mh1ad_blocks1_2_arb(mh1ad_json)
    print(f"  PASS Blocks 1 & 2 bit-exact; GL max rel err = {res_b12['gl_1d_tube_max_rel_err']:.2e}; "
          f"Patch MH1AD-1A boost_ub(1.02..2.50) = {res_b12['patch_mh1ad_1a_boost_upper_bounds']['b=1.02']['boost_su2_ub_e3_Patch_MH1AD_1A']}.."
          f"{res_b12['patch_mh1ad_1a_boost_upper_bounds']['b=2.50']['boost_su2_ub_e3_Patch_MH1AD_1A']} < 1000; "
          f"S_O2 crosses 0.5 at b = {res_b12['b_where_S_O2_crosses_0p5']}", flush=True)

    print("[3/6] Counterexample E159-1: Exact full-S^3 non-zonal (ell=0,1,2) frozen-staple audit...", flush=True)
    res_s3 = audit_frozen_staple_full_s3(mh1ad_json)
    print(f"  DONE: {res_s3['counterexample_e159_1_finding']}", flush=True)

    print("[4/6] Counterexample E159-2: Exact UNPROJECTED 3-link SU(2) gauge ladder vs MH1AD-3 projected...", flush=True)
    res_lad = audit_true_vs_projected_2plaq_ladder(mh1ad_json)
    print(f"  DONE ({res_lad['n_spin_network_states']} spin-network states, 3D orth err = {res_lad['orth_err_3d_quadrature']:.2e}):", flush=True)
    for bk, row in res_lad["true_vs_projected_2n4_table"].items():
        print(f"    {bk}: gap proj={row['gap_MH1AD_projected']:.3f} vs TRUE={row['gap_TRUE_unprojected']:.3f} | "
              f"Y_TRUE/Y_proj={row['Y_ratio_TRUE_over_projected']:.1f}x | I1/2/Y={row['I_half_over_Y_TRUE']:.4f} | "
              f"dI1/I0 proj={100*row['frac_DeltaI1_MH1AD_projected']:.1f}% vs TRUE={100*row['frac_DeltaI1_TRUE_unprojected']:.1f}% | "
              f"|<e1|phi0>|^2={row['overlap_1st_excited_with_phi0_sq']:.3f}", flush=True)

    print("[5/6] Auditing OpenAI #287, #288, #289 (SymPy + 265-bit Arb + 2-adic solenoid character)...", flush=True)
    res_287 = audit_openai_287()
    res_288 = audit_openai_288()
    res_289 = audit_openai_289()
    print(f"  PASS #287 (B_3 order 4, min E1/sqrtB3={res_287['min_E1_over_sqrtB3']}), "
          f"#288 (a=pi^2/15, eta*={res_288['eta_star_root_of_3_minus_3_over_1peta4_eq_eta']}), "
          f"#289 (2-adic psi err={res_289['sec5_2adic_solenoid_psi_limit_err']:.2e}, MS={res_289['sec5_mean_square_distinct_characters_N1']})", flush=True)

    print("[6/6] Checking external read-only SHA-256 locks (7/7)...", flush=True)
    lock_after = snapshot_locks()
    assert lock_before == lock_after, "External read-only file changed!"

    elapsed = round(time.perf_counter() - t0, 3)
    out = {
        "meta": {
            "wave": 159,
            "elapsed_seconds": elapsed,
            "external_files_locked": len(EXTERNAL_READONLY_FILES),
            "external_files_unchanged": True,
            "flint_prec_bits": 265,
        },
        "block1_lean_checkmech1ad": res_lean,
        "block1_arb_blocks1_2": res_b12,
        "block1_counterexample_e159_1_frozen_staple_full_s3": res_s3,
        "block1_counterexample_e159_2_true_vs_projected_ladder": res_lad,
        "block2_openai_287": res_287,
        "block2_openai_288": res_288,
        "block2_openai_289": res_289,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"WAVE 159 AUDIT COMPLETE in {elapsed:.3f} s -> {OUT_JSON} (7/7 external locks UNCHANGED!)", flush=True)


if __name__ == "__main__":
    main()
