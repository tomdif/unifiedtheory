#!/usr/bin/env python3
"""
WAVE 172 NUCLEAR ADVERSARIAL RED-TEAM AUDIT (Route E — Agent 5)
Targets:
  - Target A: Route C MECHANISM_HUNT3X (CheckMech3X.lean 5/5 + verify_mech3x.py + mech3x_result.json)
  - Target B: OpenAI #329-#332 (WILSON_SELECTED_HOLE, WILSON_LOCAL_TO_SELECTED,
              WILSON_THERMAL_HOLE, WILSON_PROJECTION_AREA)
              + UnifiedTheory/Audit/WilsonHoleChecks.lean (14/14)
              + scripts/wilson_hole_checks.py (read-only replay)

Strict workspace isolation:
  - Writes ONLY inside mass_gap_swarm_20261221/route_e_redteam/
  - Pre- and post-run (mtime_ns, size, sha256) locks on ALL 12 external read-only targets
  - Fresh-source lock-free Lean 4.28.0 compile excluding ROOT/.lake/build/lib/lean
  - 265-bit pure-arf FLINT Arb (flint.ctx.dps = 80) + SymPy + random SU(2)/PSD stress-tests
"""

import hashlib
import json
import math
import multiprocessing as mp
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor

import flint
import numpy as np
import sympy as sp
from flint import acb, arb

flint.ctx.dps = 80  # 265-bit pure-arf Arb!

ROOT = "/Users/thomasdifiore/unifiedtheory"
SWARM = os.path.join(ROOT, "mass_gap_swarm_20261221")
ROUTE_C = os.path.join(SWARM, "route_c_crossover")
ROUTE_E = os.path.join(SWARM, "route_e_redteam")
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXTERNAL_TARGETS = [
    os.path.join(ROUTE_C, "MECHANISM_HUNT3X_THERMAL_SLOPES_HK_RECORD_AND_ZERO_KL_DECIMATION.md"),
    os.path.join(ROUTE_C, "CheckMech3X.lean"),
    os.path.join(ROUTE_C, "verify_mech3x.py"),
    os.path.join(ROUTE_C, "mech3x_result.json"),
    os.path.join(ROOT, "WILSON_SELECTED_HOLE.md"),
    os.path.join(ROOT, "WILSON_LOCAL_TO_SELECTED.md"),
    os.path.join(ROOT, "WILSON_THERMAL_HOLE.md"),
    os.path.join(ROOT, "WILSON_PROJECTION_AREA.md"),
    os.path.join(ROOT, "UnifiedTheory/Audit/WilsonHoleChecks.lean"),
    os.path.join(ROOT, "scripts/CheckWilsonHoleChecks.lean"),
    os.path.join(ROOT, "scripts/wilson_hole_checks.py"),
    os.path.join(ROOT, "data/wilson_hole_checks.json"),
]

FORBIDDEN_LEAN = (
    "sorry",
    "admit",
    "axiom ",
    "unsafe ",
    "implemented_by",
    "native_decide",
    "Lean.ofReduceBool",
)

FACT = [math.factorial(i) for i in range(90)]


def snapshot_locks(paths):
    out = {}
    for p in paths:
        st = os.stat(p)
        h = hashlib.sha256(open(p, "rb").read()).hexdigest()
        out[p] = {"mtime_ns": st.st_mtime_ns, "size": st.st_size, "sha256": h}
    return out


def strip_lean_comments(src: str) -> str:
    s = re.sub(r"/-.*?-/", "", src, flags=re.S)
    s = re.sub(r"--.*", "", s)
    return s


def arb_q(p: int, q: int) -> arb:
    return arb(p) / arb(q)


def arb_ub(x: arb) -> float:
    return float(arb(x.upper()))


def arb_lb(x: arb) -> float:
    return float(arb(x.lower()))


def assert_lt(a: arb, b: arb, msg: str = ""):
    if not (a.upper() < b.lower()):
        raise AssertionError(f"STRICT UB<LB FAILED [{msg}]: a={a} vs b={b}")


def assert_le(a: arb, b: arb, msg: str = ""):
    if not (a.upper() <= b.lower()):
        raise AssertionError(f"STRICT UB<=LB FAILED [{msg}]: a={a} vs b={b}")


def max_arb(a: arb, b: arb) -> arb:
    return arb(a.upper()) if a.upper() >= b.upper() else arb(b.upper())


def min_arb(a: arb, b: arb) -> arb:
    return a if a.upper() <= b.upper() else b


def Z_W(t: arb) -> arb:
    return arb(1) if t == 0 else 2 * t.bessel_i(arb(1)) / t


def c_W(j: int, t: arb) -> arb:
    return arb(0) if t == 0 else t.bessel_i(arb(j + 1)) / t.bessel_i(arb(1))


def r_W(j: int, t: arb) -> arb:
    return arb(0) if t == 0 else t.bessel_i(arb(j + 1)) / t.bessel_i(arb(j))


def c1p_W(x: arb) -> arb:
    if x == 0:
        return arb_q(1, 4)
    c = c_W(1, x)
    return 1 - 3 * c / x - c * c


def K_hk_and_d_265(b_a: arb, x: arb, J_max: int = 48):
    u0, u1 = arb(1), 2 * x
    e1 = (-arb(3) / (2 * b_a)).exp()
    s = arb(1) + 2 * e1 * u1
    ds = 2 * (arb(3) / (2 * b_a * b_a)) * e1 * u1
    for j in range(2, J_max):
        uj = 2 * x * u1 - u0
        ej = (-arb(j * (j + 2)) / (2 * b_a)).exp()
        s += arb(j + 1) * ej * uj
        ds += arb(j + 1) * (arb(j * (j + 2)) / (2 * b_a * b_a)) * ej * uj
        u0, u1 = u1, uj
    t_rat = (arb(J_max + 2) ** 2 / arb(J_max + 1) ** 2) * (-arb(2 * J_max + 3) / (2 * b_a)).exp()
    assert_lt(t_rat, arb_q(1, 4), "K_hk_tail_rat")
    eJ = (-arb(J_max * (J_max + 2)) / (2 * b_a)).exp()
    s_tail = 2 * (arb(J_max + 1) ** 2) * eJ
    ds_tail = 2 * (arb(J_max + 1) ** 2) * (arb(J_max * (J_max + 2)) / (2 * b_a * b_a)) * eJ
    s_iv = s + arb(0, s_tail.upper())
    ds_iv = ds + arb(0, ds_tail.upper())
    assert_lt(arb(0), s_iv, "K_hk_pos")
    return s_iv, ds_iv / s_iv


# =============================================================================
# TOP-LEVEL WORKER FOR PATCH M3X-1C-A (LIVE theta=1 ENDPOINT RE-CERTIFICATION)
# =============================================================================
def _worker_patch_m3x_1ca(args):
    bn, c2, c4, d1, nm, bins, pairs_rows_data, hist_low, fw_raw_ser, tail_max_ser, c2_raw_list, tgts, use_sharp_d1 = args
    import flint as fl_l
    from flint import arb as arb_l
    fl_l.ctx.dps = 70
    if ROUTE_C not in sys.path:
        sys.path.insert(0, ROUTE_C)
    import verify_mech3u as v3u_l
    import verify_mech3x as v3x_l

    pm_grid = v3u_l.build_certified_pm_grid_232()
    src = open(os.path.join(ROUTE_C, "verify_mech3v.py")).read()
    old_el2 = "e_l2 = 3 * v_a * (2 * r_hi + 2 * sqrt8 * (mx + my) * m3_K[3] + 4 * m3_K[3] * m3_K[3])"
    new_el2 = "e_l2 = 3 * v_a * ((2 * mx * mx + 4 * m3_K[3] * m3_K[3]) * (2 * my * my + 4 * m3_K[3] * m3_K[3])).sqrt()"
    old_th = """    d_t = (4 * w_a + a_a * a_a * w_a) / c_sq
    l_t0 = w_a * (2 * a_a * C_4.sqrt() + a_a * a_a * w_a * C_4) / c_sq
    l_t1 = w_a * C_4
    l_t = l_t0 if l_t0.upper() > l_t1.upper() else l_t1
    eps_t = 3 * ((1 + d_t) ** 2) * l_t / ((1 - d_t) ** 3)
    sum_ar2 = (
        sum(
            alphas[j] * ((sum((arb(2 * i + 1) * (m4_K[2 * i] if 2 * i < len(m4_K) else arb(1)) for i in range(j + 1)), arb(0)) / arb(j + 1)) ** 2)
            for j in range(1, 16)
        )
        + (2 + a_a) * sum((arb(j + 1) ** 3) * cs[j] for j in range(15, N_CHAR))
        + (2 + a_a) * (arb(N_CHAR + 1) ** 3) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2
    )
    Wrt_t0 = (EW_tier0 ** arb_q(1, 4)) + sum_ar2.sqrt() * eps_t
    Wrt_t1 = (EW_tier1 ** arb_q(1, 4)) + sum_ar2.sqrt() * eps_t
    Wrt_t2 = (EW_tier2 ** arb_q(1, 4)) + sum_ar2.sqrt() * eps_t
    W_tilde_t0 = Wrt_t0 ** 4
    W_tilde_t1 = Wrt_t1 ** 4
    W_tilde_t2 = Wrt_t2 ** 4

    K_int = 648 * w_a / (c_sq * c_sq) * W_tilde_t2
    one_plus_delta = K_int.exp()
    delta_sq = one_plus_delta - 1
    rho_sq = w_a * a_a * a_a / c_sq
    p_star = 6 * 648 * (rho_sq**2) + 625 * 648 * (rho_sq**5)
    assert_lt(p_star, arb(1), "p_star_lt_1")
    sq_diff = (1 - p_star).sqrt() - (delta_sq * p_star).sqrt()
    assert_lt(arb(0), sq_diff, "g_sq_pos")
    g_sq = sq_diff * sq_diff
    d_lam = one_plus_delta * K_int / g_sq"""

    d1_expr = "D0_1" if use_sharp_d1 else "D0_1 / (1 - D0_1 * D0_1).sqrt()"
    new_th = f"""    D0_0 = max_arb(abs(((1 + 2 * aw_a) ** 2) / c_sq - 1), abs(((1 - 2 * aw_a) ** 2) / c_sq - 1))
    D0_1 = 4 * w_a
    l_t0 = w_a * (2 * a_a * C_4.sqrt() + a_a * a_a * w_a * C_4) / c_sq
    l_t1 = w_a * C_4
    sum_ar2 = (
        sum(
            alphas[j] * ((sum((arb(2 * i + 1) * (m4_K[2 * i] if 2 * i < len(m4_K) else arb(1)) for i in range(j + 1)), arb(0)) / arb(j + 1)) ** 2)
            for j in range(1, 16)
        )
        + (2 + a_a) * sum((arb(j + 1) ** 3) * cs[j] for j in range(15, N_CHAR))
        + (2 + a_a) * (arb(N_CHAR + 1) ** 3) * (-arb(N_CHAR * (N_CHAR + 2)) / (2 * b_a)).exp() * 2
    )
    s_ar2 = sum_ar2.sqrt()
    W_tilde_t2_avg = arb(0)
    for k_th in range(32):
        th = arb_q(k_th + 1, 32)
        D0_th = (1 - th) * D0_0 + th * D0_1
        d_th = D0_th if {use_sharp_d1} else (D0_th / (1 - D0_th * D0_th).sqrt())
        l_th = (1 - th) * l_t0 + th * l_t1
        eps_th = 3 * ((1 + d_th) ** 2) * l_th / ((1 - d_th) ** 3)
        W_tilde_t2_avg += (((EW_tier2 ** arb_q(1, 4)) + s_ar2 * eps_th) ** 4) / 32
    d_1 = {d1_expr}
    eps_1 = 3 * ((1 + d_1) ** 2) * l_t1 / ((1 - d_1) ** 3)
    Wrt_t0 = (EW_tier0 ** arb_q(1, 4)) + s_ar2 * eps_1
    Wrt_t1 = (EW_tier1 ** arb_q(1, 4)) + s_ar2 * eps_1
    Wrt_t2 = (EW_tier2 ** arb_q(1, 4)) + s_ar2 * eps_1
    W_tilde_t0 = Wrt_t0 ** 4
    W_tilde_t1 = Wrt_t1 ** 4
    W_tilde_t2 = Wrt_t2 ** 4
    K_int = 648 * w_a / (c_sq * c_sq) * W_tilde_t2_avg
    K_end = 648 * w_a / (c_sq * c_sq) * W_tilde_t2
    one_plus_delta = K_int.exp()
    delta_sq = one_plus_delta - 1
    rho_sq = w_a * a_a * a_a / c_sq
    p_star = 6 * 648 * (rho_sq**2) + 625 * 648 * (rho_sq**5)
    assert_lt(p_star, arb(1), "p_star_lt_1")
    sq_diff = (1 - p_star).sqrt() - (delta_sq * p_star).sqrt()
    assert_lt(arb(0), sq_diff, "g_sq_pos")
    g_sq = sq_diff * sq_diff
    d_lam = one_plus_delta * K_end / g_sq"""

    assert old_el2 in src and old_th in src
    ns_orig = v3x_l.build_upgraded_v3v_namespace()
    src2 = src.replace(old_el2, new_el2).replace(old_th, new_th)
    ns_fix = {"__file__": os.path.join(ROUTE_C, "verify_mech3v.py")}
    exec(compile(src2, "<mem_patch_1ca>", "exec"), ns_fix)
    ns_fix["flint"].ctx.dps = 70

    st1 = ns_fix["prepare_coupling_stage1"](bn, c2, c4, d1, pm_grid, bins, pairs_rows_data)
    SC12 = arb_l(10**12)
    cl_sc = ns_orig["cl_sc"]
    k0_in = ["1", str(bn)]
    k0_in.append(f"{cl_sc(2*st1['aw_a'])} {cl_sc(st1['u_a'])} {cl_sc(st1['ch41'])} {cl_sc(st1['wc2'])}")
    k0_in.append(" ".join(str(cl_sc(st1["M_f"] ** (arb_l(4 - sz) / 2))) for sz in range(5)))
    k0_in.append(f"{cl_sc(st1['Wrt_t0'])} {cl_sc(st1['Wrt_t1'])} {cl_sc(st1['Wrt_t2'])}")
    for mt in (st1["m1_vec_12"], st1["m1_vec_16"], st1["m1_vec_20"]):
        k0_in.append(str(len(mt)))
        for c, mv in sorted(mt.items()):
            k0_in.append(f"{c} {cl_sc(mv)}")
    k0_in.append(str(len(st1["w35"])))
    for c, wv in sorted(st1["w35"].items()):
        k0_in.append(f"{c} {cl_sc(wv)}")
    for flen, ft, sm in [
        (6, st1["w35_v6"], st1["w35_sub_11113"]),
        (8, st1["w35_v_K8"], st1["w35_sub_11113"]),
        (8, st1["w35_v_KFIG8"], st1["w35_sub_11111"]),
        (10, st1["w35_v_K10"], st1["w35_sub_11333"]),
    ]:
        k0_in.append(str(len(ft)))
        for c, wv in sorted(ft.items()):
            k0_in.append(f"{c} {cl_sc(wv)}")
        for h in range(1, flen):
            k0_in.append(str(len(sm[h])))
            for c, wv in sorted(sm[h].items()):
                k0_in.append(f"{c} {cl_sc(wv)}")
    res = subprocess.run([bins["bk0v4"]], input="\n".join(k0_in) + "\n", text=True, capture_output=True, check=True)
    k0 = {"orbs": {"K6": {}, "K8": {}, "KFIG8": {}, "K10": {}}, "rows": {"K6": {}, "K8": {}, "KFIG8": {}, "K10": {}}}
    for line in res.stdout.splitlines():
        ps = line.split()
        if not ps:
            continue
        if ps[0].endswith("_ORB"):
            k0["orbs"][ps[0][:-4]][int(ps[1])] = {
                "cnt": int(ps[2]),
                "Ic": int(ps[3]),
                "sum_plus_orb": arb_l(int(ps[5])) / SC12,
            }
        elif ps[0].endswith("_ROW"):
            k0["rows"][ps[0][:-4]][int(ps[1])] = [arb_l(int(x)) / SC12 for x in ps[2:]]
    fw_raw = {n: [arb_l(s) for s in lst] for n, lst in fw_raw_ser.items()}
    tail_max = arb_l(tail_max_ser)
    c2_ov = {"Nmin": nm, "raw_by_hw": [arb_l(str(x)) + arb_l(1) / 10**12 for x in c2_raw_list]}
    r2 = ns_orig["finish_coupling_stage2"](st1, k0, tgts, hist_low, bins, fw_raw, tail_max, 100, 10550, c2_ov)
    return bn, {
        "EW_tier2_ub": float(arb_l(st1["EW_tier2"].upper())),
        "W_tilde_t2_end_ub": float(arb_l(st1["W_tilde_t2"].upper())),
        "d_lam_fix_ub": float(arb_l(st1["d_lam"].upper())),
        "lam_fac_fix_ub": float(arb_l(st1["lam_fac"].upper())),
        "closures": r2["closures"],
    }


# =============================================================================
# BLOCK 1 — FRESH-SOURCE LOCK-FREE LEAN 4.28.0 (CheckMech3X 5/5 + WilsonHoleChecks 14/14)
# =============================================================================
def audit_lean_block() -> dict:
    t0 = time.time()
    # 1A: CheckMech3X.lean (5/5 standalone zero-Mathlib)
    f_c3x = os.path.join(ROUTE_C, "CheckMech3X.lean")
    code_c3x = strip_lean_comments(open(f_c3x).read())
    for tok in FORBIDDEN_LEAN:
        assert tok not in code_c3x, f"Forbidden token {tok} in CheckMech3X.lean"
    t1 = time.time()
    r1 = subprocess.run([LEAN_BIN, "-j", "1", f_c3x], text=True, capture_output=True, timeout=300)
    assert r1.returncode == 0 and r1.stderr.strip() == "", f"CheckMech3X failed: {r1.stdout}\n{r1.stderr}"
    ax_c3x = {}
    for line in r1.stdout.splitlines():
        if "Mech3X." in line:
            nm = line.split("'")[1]
            ax_c3x[nm] = line.strip()
    assert len(ax_c3x) == 5, f"Expected 5 axioms in CheckMech3X, got {len(ax_c3x)}"
    c3x_time = round(time.time() - t1, 3)

    # 1B: WilsonHoleChecks.lean (14/14 fresh-source inside mktemp -d, excluding ROOT/.lake/build/lib/lean!)
    f_whc = os.path.join(ROOT, "UnifiedTheory/Audit/WilsonHoleChecks.lean")
    f_chk = os.path.join(ROOT, "scripts/CheckWilsonHoleChecks.lean")
    code_whc = strip_lean_comments(open(f_whc).read())
    for tok in FORBIDDEN_LEAN:
        assert tok not in code_whc, f"Forbidden token {tok} in WilsonHoleChecks.lean"
    pkgs_root = os.path.join(ROOT, ".lake/packages")
    pkg_dirs = [
        os.path.join(pkgs_root, nm, ".lake/build/lib/lean")
        for nm in sorted(os.listdir(pkgs_root))
        if os.path.isdir(os.path.join(pkgs_root, nm, ".lake/build/lib/lean"))
    ]
    assert all(os.path.join(ROOT, ".lake/build") not in d for d in pkg_dirs)
    with tempfile.TemporaryDirectory() as td:
        dst_dir = os.path.join(td, "UnifiedTheory", "Audit")
        os.makedirs(dst_dir, exist_ok=True)
        shutil.copy2(f_whc, os.path.join(dst_dir, "WilsonHoleChecks.lean"))
        env = os.environ.copy()
        env["LEAN_PATH"] = ":".join([td] + pkg_dirs)
        t2 = time.time()
        r2 = subprocess.run(
            [LEAN_BIN, "-j", "1", "-R", td, "-o", os.path.join(dst_dir, "WilsonHoleChecks.olean"),
             os.path.join(dst_dir, "WilsonHoleChecks.lean")],
            text=True, capture_output=True, env=env, timeout=600,
        )
        assert r2.returncode == 0 and r2.stderr.strip() == "", f"WilsonHoleChecks failed: {r2.stdout}\n{r2.stderr}"
        whc_time = round(time.time() - t2, 3)
        r3 = subprocess.run([LEAN_BIN, "-j", "1", "-R", td, f_chk], text=True, capture_output=True, env=env, timeout=300)
        assert r3.returncode == 0 and r3.stderr.strip() == "", f"CheckWilsonHoleChecks failed: {r3.stdout}\n{r3.stderr}"
        ax_whc = {}
        for line in r3.stdout.splitlines():
            if "WilsonHoleChecks." in line:
                nm = line.split("'")[1]
                ax_whc[nm] = line.strip()
        assert len(ax_whc) == 14, f"Expected 14 axioms in WilsonHoleChecks, got {len(ax_whc)}"

    # Check minor docstring/constant details in CheckMech3X.lean:
    # 1) c3x_1 log inequalities:
    log_mh1k = (arb_q(1030000, 923402)).log()
    log_236 = (arb_q(1030, 1020)).log()
    assert_lt(arb_q(10924, 100000), log_mh1k, "c3x_1_log_mh1k")
    assert_lt(arb_q(9756, 1000000), log_236, "c3x_1_log_236")
    # 2) c3x_4 docstring vs actual axioms:
    c3x4_doc_mismatch = ("ZERO-AXIOM" in open(f_c3x).read()) and ("propext" in ax_c3x["Mech3X.c3x_4_perfect_4d_plaquette_cover"])
    # 3) c3x_5 b=1/5 exact domain x <= 6b = 1.2 vs global 0.095:
    b5 = arb_q(1, 5)
    max_rg_b5 = arb(0)
    for i in range(2000):
        r1 = arb(5) * i / 2000
        r2 = arb(5) * (i + 1) / 2000
        rmin = arb(0) if (r1.upper() <= 1 and r2.lower() >= 1) else min_arb(abs(r1 - 1), abs(r2 - 1))
        g_hi = (b5 * b5 / 4) if rmin == 0 else (b5 * c_W(1, b5 * rmin) / rmin)
        cand = r2 * g_hi
        if cand.upper() > max_rg_b5.upper():
            max_rg_b5 = arb(cand.upper())
    sup_gf_dom12 = c_W(1, arb_q(1, 10)) ** 2  # on [0, 0.1]: 4 c1/x <= 1 => <= c1(0.1)^2
    for i in range(500):
        x_lo = arb_q(1, 10) + arb_q(11, 10) * i / 500
        x_hi = arb_q(1, 10) + arb_q(11, 10) * (i + 1) / 500
        x_iv = arb((x_lo + x_hi) / 2, (x_hi - x_lo) / 2)
        c_iv = c_W(1, x_iv)
        v = 4 * c_iv / x_iv + c_iv * c_iv - 1
        if v.upper() > sup_gf_dom12.upper():
            sup_gf_dom12 = arb(v.upper())
    same_c_b5_dom = max_rg_b5 + sup_gf_dom12 * b5 * b5
    same_c_b5_glob = max_rg_b5 + arb_q(95, 1000) * b5 * b5
    assert_lt(same_c_b5_dom, arb_q(52, 1000), "c3x5_b5_dom_lt_52")
    assert_lt(arb_q(52, 1000), same_c_b5_glob, "c3x5_b5_glob_gt_52")

    print(
        f"[Block 1 LEAN] CheckMech3X 5/5 ({c3x_time}s) + WilsonHoleChecks 14/14 ({whc_time}s) = 19/19 PASS!",
        flush=True,
    )
    return {
        "CheckMech3X": {
            "count": 5,
            "time_s": c3x_time,
            "axioms": ax_c3x,
            "zero_axiom_count": sum(1 for v in ax_c3x.values() if "does not depend on any axioms" in v),
            "c3x4_docstring_note": c3x4_doc_mismatch,
            "c3x5_b5_max_rg_ub": arb_ub(max_rg_b5),
            "c3x5_b5_same_c_domain_ub": arb_ub(same_c_b5_dom),
            "c3x5_b5_same_c_global095_lb": arb_lb(same_c_b5_glob),
        },
        "WilsonHoleChecks": {
            "count": 14,
            "time_s": whc_time,
            "axioms": ax_whc,
            "zero_axiom_count": sum(1 for v in ax_whc.values() if "does not depend on any axioms" in v),
        },
        "total_new_lean": 19,
        "elapsed_s": round(time.time() - t0, 3),
    }


# =============================================================================
# BLOCK 2 — STRICTLY READ-ONLY REPLAY OF scripts/wilson_hole_checks.py
# =============================================================================
def audit_hole_checks_replay() -> dict:
    t0 = time.time()
    script = os.path.join(ROOT, "scripts/wilson_hole_checks.py")
    data_f = os.path.join(ROOT, "data/wilson_hole_checks.json")
    r = subprocess.run([sys.executable, "-B", script], text=True, capture_output=True, timeout=60)
    assert r.returncode == 0 and r.stderr.strip() == "", f"wilson_hole_checks replay failed: {r.stderr}"
    got = json.loads(r.stdout)
    exp = json.load(open(data_f))
    assert got == exp, f"Mismatch: {got} vs {exp}"
    print(f"[Block 2 REPLAY] wilson_hole_checks.py byte-exact PASS ({len(got)} keys, {time.time()-t0:.3f}s)", flush=True)
    return {"byte_exact": True, "counts": got, "elapsed_s": round(time.time() - t0, 3)}


# =============================================================================
# BLOCK 3 — NUCLEAR AUDIT OF ROUTE C MECHANISM_HUNT3X
# =============================================================================
def audit_mh3x_block1a_and_2() -> dict:
    t0 = time.time()
    res3x = json.load(open(os.path.join(ROUTE_C, "mech3x_result.json")))

    # --- 3A: Direct 6^3 adjacency spectrum & T x 6^3 staple middle-link geometry ---
    A = np.zeros((216, 216), dtype=np.int64)
    even_idx = []
    for x in range(6):
        for y in range(6):
            for z in range(6):
                u = (x * 6 + y) * 6 + z
                if (x + y + z) % 2 == 0:
                    even_idx.append(u)
                for dx, dy, dz in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]:
                    v = (((x + dx) % 6) * 6 + ((y + dy) % 6)) * 6 + ((z + dz) % 6)
                    A[u, v] = 1
    A2_even = (A @ A)[np.ix_(even_idx, even_idx)] - 6 * np.eye(108, dtype=np.int64)
    eigs_num = np.sort(np.round(np.linalg.eigvalsh(A2_even.astype(float))).astype(int))
    c6 = [2, 1, -1, -2, -1, 1]
    eigs_216 = sorted((a + b + c) ** 2 - 6 for a in c6 for b in c6 for c in c6)
    eigs_half = np.array(eigs_216[::2], dtype=int)
    assert np.array_equal(eigs_num, eigs_half), "6^3 even sublattice spectrum mismatch!"

    # Explicit T x 6^3 (T=4, 6) staple middle-link independence & deleted-plaquette 4-edge independence:
    for T in (4, 6):
        def plaqs_of_link(t, x, y, z, d):
            out = set()
            coords = [t, x, y, z]
            dims = [T, 6, 6, 6]
            for mu in range(4):
                if mu == d:
                    continue
                # positive plaquette (coords, min(d,mu), max(d,mu))
                out.add((tuple(coords), min(d, mu), max(d, mu)))
                c2 = list(coords)
                c2[mu] = (c2[mu] - 1) % dims[mu]
                out.add((tuple(c2), min(d, mu), max(d, mu)))
            return out

        # Test spatial link (0,0,0,0, d=1): 6 staples have middle links at +-e_mu (mu != 1), all in dir d=1!
        mids = []
        dims = [T, 6, 6, 6]
        for mu in (0, 2, 3):
            for sgn in (1, -1):
                c = [0, 0, 0, 0]
                c[mu] = (c[mu] + sgn) % dims[mu]
                mids.append((tuple(c), 1))
        assert len(mids) == 6 and all(m[1] in (1, 2, 3) for m in mids)
        for i in range(6):
            pi = plaqs_of_link(*mids[i][0], mids[i][1])
            for j in range(i + 1, 6):
                pj = plaqs_of_link(*mids[j][0], mids[j][1])
                assert len(pi & pj) == 0, f"Middle links share plaquette on T={T}!"
        # Deleted spatial plaquette ((0,0,0,0), 1, 2): 4 edges share ONLY this plaquette!
        p0 = ((0, 0, 0, 0), 1, 2)
        b_edges = [((0,0,0,0), 1), ((0,0,1,0), 1), ((0,0,0,0), 2), ((0,1,0,0), 2)]
        for i in range(4):
            pi = plaqs_of_link(*b_edges[i][0], b_edges[i][1]) - {p0}
            for j in range(i + 1, 4):
                pj = plaqs_of_link(*b_edges[j][0], b_edges[j][1]) - {p0}
                assert len(pi & pj) == 0, f"Deleted plaq boundary edges share another plaq on T={T}!"

    # --- Independent 265-bit Arb verification of Thm M3X-1A(i) & (ii) & Obs M3X-1B ---
    def bip_trace_265(b_hi: arb, b_lo: arb, al: arb, w: arb):
        rmax = 6 * b_hi
        N_p = 1500
        C_al = arb(1)
        for i in range(N_p):
            r_lo = rmax * i / N_p
            r_hi = rmax * (i + 1) / N_p
            v = Z_W(r_hi) / (al * r_lo * r_lo).exp()
            if v.upper() > C_al.upper():
                C_al = arb(v.upper())
        C_cert = arb_q(int(math.ceil(arb_ub(C_al) * 10**9)) + 2, 10**9)
        for i in range(N_p):
            assert_lt(Z_W(rmax * (i + 1) / N_p), C_cert * (al * (rmax * i / N_p) ** 2).exp(), f"bip_{i}")
        P_w = arb(0)
        for k in range(25):
            term = (w ** k) / ((arb(2) ** k) * arb(FACT[k + 1]))
            if term.upper() > P_w.upper():
                P_w = arb(term.upper())
        assert_lt(w / (2 * 26), arb(1), "Pw_tail")
        rho = 2 * al * b_hi * b_hi / w
        assert_lt(30 * rho, arb(1), "rho_30")
        log_det = sum((1 - rho * arb(e)).log() for e in eigs_216) / 2
        num_log = 108 * C_cert.log() + 648 * al * b_hi * b_hi + 108 * P_w.log() - 2 * log_det
        return (num_log - 648 * Z_W(b_lo).log()) / 648, num_log / 648

    tr_tight, _ = bip_trace_265(arb_q(10202, 10000), arb_q(10198, 10000), arb_q(78, 1000), arb_q(502, 100))
    assert abs(arb_ub(tr_tight) - res3x["block1a_thermal_slopes_and_kl_obstruction"]["wilson_slopes_tight_10198_10202"]["bipartite_log_TrH_per_L_ub"]) < 1e-8

    # Verify c_j(x)/c_1(x) monotonicity (log-deriv > 0) and j >= 48 tail bound:
    a_test = arb_q(20404, 10000)
    H_test = 5 * a_test
    for j in (2, 3, 5, 10, 20, 47):
        # I_{j+1}'/I_{j+1} - I_2'/I_2 = (I_{j+2}/I_{j+1} + (j+1)/x) - (I_3/I_2 + 2/x) > 0
        for xq in (arb_q(1, 2), arb(2), arb(6), H_test):
            dl = (r_W(j + 1, xq) + arb(j + 1) / xq) - (r_W(2, xq) + arb(2) / xq)
            assert_lt(arb(0), dl, f"cj_c1_mono_{j}")
    # Verify j >= 48 tail bound <= 3 * 49^3 * (a/4)^48 for a <= 2.1:
    # For j >= 48: c_j(a) <= (a/2)^j / (j+1)! <= (a/4)^j, s_j <= (j+1)/a, (j+1)^2 * (j+1)/a * (a/4)^j
    # Geometric ratio <= (50/49)^3 * (a/4) < 0.6 => sum <= (1/(1-0.6)) * (49^3 / a) * (a/4)^48 <= 3 * 49^3 * (a/4)^48 (for a >= 1)!
    assert_lt((arb_q(50, 49) ** 3) * (a_test / 4), arb_q(6, 10), "tail48_rat")
    assert_lt(arb(1) / (arb_q(4, 10) * arb_q(10198, 10000)), arb(3), "tail48_pref")

    # Independent check of Thm M3X-1A(ii) HK slopes AND Patch M3X-1A-1 (b_HK = 0.960 U = 0.007 < 0.009!):
    hk_lo, hk_hi = arb_q(959, 1000), arb_q(969, 1000)
    b_eff = arb_q(85, 100)
    mx_diff = arb(-100)
    for i in range(400):
        x_iv = arb(arb(-1) + arb(2 * i + 1) / 400, arb(1) / 400)
        kx, _ = K_hk_and_d_265(hk_hi, x_iv)
        v = kx.log() - b_eff * x_iv
        if v.upper() > mx_diff.upper():
            mx_diff = arb(v.upper())
    _, raw_eff = bip_trace_265(b_eff, b_eff, arb_q(78, 1000), arb_q(560, 100))
    hk_tr_L = mx_diff + raw_eff
    phi_max_ub, phi_min_lb = arb(-100), arb(100)
    for ib in range(5):
        ba_lo = hk_lo + (hk_hi - hk_lo) * ib / 5
        ba_hi = hk_lo + (hk_hi - hk_lo) * (ib + 1) / 5
        b_iv = arb((ba_lo + ba_hi) / 2, (ba_hi - ba_lo) / 2)
        for i in range(400):
            x_iv = arb(arb(-1) + arb(2 * i + 1) / 400, arb(1) / 400)
            _, ph = K_hk_and_d_265(b_iv, x_iv)
            if ph.upper() > phi_max_ub.upper():
                phi_max_ub = arb(ph.upper())
            if ph.lower() < phi_min_lb.lower():
                phi_min_lb = arb(ph.lower())
    al_sg = arb_q(22, 100)
    seg_len = hk_hi * al_sg / (1 - al_sg)
    int_phi_sg = arb(0)
    for m in range(12):
        s_a = hk_lo + seg_len * m / 12
        s_b = hk_hi + seg_len * (m + 1) / 12
        s_iv = arb((s_a + s_b) / 2, (s_b - s_a) / 2)
        mx_m = arb(-100)
        for ix in range(100):
            x_iv = arb(arb(-1) + arb(2 * ix + 1) / 100, arb(1) / 100)
            _, ph = K_hk_and_d_265(s_iv, x_iv)
            if ph.upper() > mx_m.upper():
                mx_m = arb(ph.upper())
        assert_lt(arb(0), mx_m, f"phi_panel_pos_{m}")
        int_phi_sg += mx_m * (seg_len / 12)
    S_L_hk = 2 * phi_max_ub - phi_min_lb
    Eb_009 = (hk_tr_L + (arb(1000) / 9).log() / 648) / 3
    Eb_007 = (hk_tr_L + (arb(1000) / 7).log() / 648) / 3
    S_R_hk_009 = phi_max_ub + (int_phi_sg + Eb_009) / (hk_lo * al_sg)
    S_R_hk_007 = phi_max_ub + (int_phi_sg + Eb_007) / (hk_lo * al_sg)
    dlog_007 = (arb_q(1030, 700)).log()
    dR_960_patch = dlog_007 / (4 * 648 * S_R_hk_007)
    dR_960_orig = arb_q(5711, 10**8)
    # Check whether orig 0.00005711 fails the U=0.007 excursion bound!
    orig_960_fails_007 = bool((4 * 648 * S_R_hk_007 * dR_960_orig).lower() > dlog_007.upper())
    dR_960_cert = arb_q(int(math.floor(arb_lb(dR_960_patch) * 10**8)), 10**8)
    assert_lt(4 * 648 * S_R_hk_007 * dR_960_cert, dlog_007, "patch_1a1_960")

    # Independent 265-bit acb.integral check of Obs M3X-1B at b_HK = 0.950 and 0.968:
    def K_hk_acb(b_c: acb, x: acb, J_max: int = 48) -> acb:
        u0, u1 = acb(1), 2 * x
        s = acb(1) + 2 * (-acb(3) / (2 * b_c)).exp() * u1
        for j in range(2, J_max):
            uj = 2 * x * u1 - u0
            s += (j + 1) * (-acb(j * (j + 2)) / (2 * b_c)).exp() * uj
            u0, u1 = u1, uj
        return s

    kl_check = {}
    for bn in (950, 968):
        b_a = arb_q(bn, 1000)
        c1_hk = (-arb(3) / (2 * b_a)).exp()
        c2_hk = (-arb(4) / b_a).exp()
        lo, hi = arb_q(5, 10), arb_q(15, 10)
        for _ in range(80):
            mid = (lo + hi) / 2
            if c_W(1, mid).upper() < c1_hk.lower():
                lo = mid
            else:
                hi = mid
        bw_mle = arb((lo + hi) / 2, (hi - lo) / 2)
        val = acb.integral(
            lambda t, _: (t.sin() ** 2) * K_hk_acb(acb(b_a), t.cos()) * K_hk_acb(acb(b_a), t.cos()).log(),
            acb(0), acb.pi(), rel_tol=2 ** -160,
        )
        t_j48 = 2 * (arb(49) ** 2) * (-arb(48 * 50) / (2 * b_a)).exp()
        H_neg = (2 / arb.pi()) * val.real + arb(0, (100 * t_j48).upper())
        kl_mle = H_neg - bw_mle * c1_hk + Z_W(bw_mle).log()
        kl_check[f"b_{bn}"] = {
            "KL_5184_mle_lb": arb_lb(5184 * kl_mle),
            "dc2_lb": arb_lb(c_W(2, bw_mle) - c2_hk),
        }
        assert_lt(arb(5), 5184 * kl_mle, f"kl_5184_{bn}")
        assert_lt(arb(0), c_W(2, bw_mle) - c2_hk, f"dc2_{bn}")

    # --- 3B: Direct random SU(2) verification of orthogonal e_l2 bound (pi_1 x pi_2 = pi_1 + pi_3) ---
    rng = np.random.default_rng(17201)
    def su2_from_q(q):
        w, x, y, z = q
        return np.array([[w + 1j * z, y + 1j * x], [-y + 1j * x, w - 1j * z]], dtype=complex)
    def D2_from_q(q):
        # Spin-1 (dim 3) orthogonal adjoint rep of SU(2) on Im(H) (exact SO(3) rotation!)
        w, x, y, z = q
        return np.array([
            [1 - 2*(y*y + z*z), 2*(x*y - w*z), 2*(x*z + w*y)],
            [2*(x*y + w*z), 1 - 2*(x*x + z*z), 2*(y*z - w*x)],
            [2*(x*z - w*y), 2*(y*z + w*x), 1 - 2*(x*x + y*y)],
        ], dtype=float)
    def D3_from_U(U):
        # Spin-3/2 (dim 4) symmetric cube of fundamental U on monomials a^3, sqrt(3)a^2b, sqrt(3)ab^2, b^3
        a, b = U[0, 0], U[0, 1]
        c, d = U[1, 0], U[1, 1]
        s3 = math.sqrt(3.0)
        return np.array([
            [a**3, s3 * a**2 * b, s3 * a * b**2, b**3],
            [s3 * a**2 * c, a**2 * d + 2 * a * b * c, b**2 * c + 2 * a * b * d, s3 * b**2 * d],
            [s3 * a * c**2, c**2 * b + 2 * a * c * d, d**2 * a + 2 * b * c * d, s3 * b * d**2],
            [c**3, s3 * c**2 * d, s3 * c * d**2, d**3],
        ], dtype=complex)

    max_cg_err = 0.0
    max_el2_ratio = 0.0
    for _ in range(120):
        # Random non-zonal discrete measures mu_X, mu_Y on SU(2) (16 weighted points each!)
        qx = rng.normal(size=(16, 4)); qx /= np.linalg.norm(qx, axis=1, keepdims=True)
        qy = rng.normal(size=(16, 4)); qy /= np.linalg.norm(qy, axis=1, keepdims=True)
        wx = rng.dirichlet(np.ones(16)); wy = rng.dirichlet(np.ones(16))
        ED1_x = sum(wx[i] * su2_from_q(qx[i]) for i in range(16))
        ED3_x = sum(wx[i] * D3_from_U(su2_from_q(qx[i])) for i in range(16))
        ET_x = sum(wx[i] * np.kron(su2_from_q(qx[i]), D2_from_q(qx[i])) for i in range(16))
        cg_err = abs(np.sum(np.abs(ET_x) ** 2) - (np.sum(np.abs(ED1_x) ** 2) + np.sum(np.abs(ED3_x) ** 2)))
        max_cg_err = max(max_cg_err, float(cg_err))
        ED1_y = sum(wy[i] * su2_from_q(qy[i]) for i in range(16))
        ED3_y = sum(wy[i] * D3_from_U(su2_from_q(qy[i])) for i in range(16))
        # Build exact 4x4 kernel M^{(l=2)}_{11} = sum_{a,b} E_X[D1 * D2_{ab}] \otimes E_Y[D1 * D2_{ab}]
        M11 = np.zeros((4, 4), dtype=complex)
        for a in range(3):
            for b in range(3):
                Ax = sum(wx[i] * su2_from_q(qx[i]) * D2_from_q(qx[i])[a, b] for i in range(16))
                By = sum(wy[i] * su2_from_q(qy[i]) * D2_from_q(qy[i])[a, b] for i in range(16))
                M11 += np.kron(Ax, By)
        svals = np.linalg.svd(M11, compute_uv=False)
        s4 = float(np.sum(svals ** 4) ** 0.25)
        mx = float(np.linalg.svd(ED1_x, compute_uv=False)[0])
        my = float(np.linalg.svd(ED1_y, compute_uv=False)[0])
        m3 = max(float(np.linalg.svd(ED3_x, compute_uv=False)[0]), float(np.linalg.svd(ED3_y, compute_uv=False)[0]))
        rhs = math.sqrt((2 * mx * mx + 4 * m3 * m3) * (2 * my * my + 4 * m3 * m3))
        assert s4 <= rhs + 1e-12, f"e_l2 violated: {s4} > {rhs}"
        max_el2_ratio = max(max_el2_ratio, s4 / rhs)
    assert max_cg_err < 1e-13

    # --- 3C: Independent 265-bit KT-1 U(1) & KT-2 TRUE O(2) Villain rejection ---
    kt_chk = {}
    for bn in (960, 965, 967, 968):
        ba = arb_q(bn, 1000)
        u_vil = (-arb(1) / (2 * ba)).exp()
        assert_lt(arb(1), 5 * u_vil, f"kt_5u_{bn}")
        assert_lt(arb_q(1030, 100000), 648 * (u_vil ** 8), f"kt_sq_{bn}")
        kt_chk[f"b_{bn}"] = {"5u_lb": arb_lb(5 * u_vil), "648u8_lb": arb_lb(648 * (u_vil ** 8))}

    # --- 3D: Block 2 Zero-KL 6-Link Decimation (Independent Backtracking + S^3 Hessian FD + 265-bit Bisection) ---
    plaqs = []
    l2p = {i: [] for i in range(64)}
    def lid(x0, x1, x2, x3, d):
        return (((x0 * 2 + x1) * 2 + x2) * 2 + x3) * 4 + d
    for x0 in range(2):
        for x1 in range(2):
            for x2 in range(2):
                for x3 in range(2):
                    xs = [x0, x1, x2, x3]
                    for mu in range(4):
                        for nu in range(mu + 1, 4):
                            xa = list(xs); xa[nu] ^= 1
                            xb = list(xs); xb[mu] ^= 1
                            es = (lid(*xs, mu), lid(*xa, mu), lid(*xs, nu), lid(*xb, nu))
                            pid = len(plaqs); plaqs.append(es)
                            for e in es:
                                l2p[e].append(pid)
    sols = []
    cov = [0] * 96
    ch = []
    def bt():
        bp, bc = -1, None
        for p in range(96):
            if cov[p] == 0:
                cs = [e for e in plaqs[p] if all(cov[q] == 0 for q in l2p[e])]
                if not cs:
                    return
                if bp == -1 or len(cs) < len(bc):
                    bp, bc = p, cs
                    if len(cs) == 1:
                        break
        if bp == -1:
            sols.append(frozenset(ch))
            return
        for e in bc:
            ch.append(e)
            for q in l2p[e]: cov[q] += 1
            bt()
            for q in l2p[e]: cov[q] -= 1
            ch.pop()
    bt()
    assert len(sols) == 8
    for s in sols:
        assert [sum(1 for e in s if (e % 4) == d) for d in range(4)] == [4, 4, 4, 4]
        for e in s:
            d = e % 4; v = e // 4
            x = [(v >> 3) & 1, (v >> 2) & 1, (v >> 1) & 1, v & 1]
            x[d] ^= 1
            assert lid(*x, d) in s  # site-RP straight line!
        bond_ok = all(
            lid(*[((v >> 3) & 1) ^ (ax == 0), ((v >> 2) & 1) ^ (ax == 1),
                  ((v >> 1) & 1) ^ (ax == 2), (v & 1) ^ (ax == 3)], e % 4) in s
            for ax in range(4) for e in s for v in [e // 4]
        )
        assert not bond_ok

    # Direct S^3 geodesic FD verification of Thm M3X-2B Hessian formulas (300 random SU(2) configs!)
    def qmul(a, b):
        w1, x1, y1, z1 = a; w2, x2, y2, z2 = b
        return np.array([
            w1*w2 - x1*x2 - y1*y2 - z1*z2,
            w1*x2 + x1*w2 + y1*z2 - z1*y2,
            w1*y2 - x1*z2 + y1*w2 + z1*x2,
            w1*z2 + x1*y2 - y1*x2 + z1*w2,
        ])
    def logZ_float(x):
        if x < 1e-8:
            return x * x / 8.0 - (x ** 4) / 192.0
        return float(Z_W(arb(x)).log())
    def g_float(b, r):
        if r < 1e-7:
            return b * b / 4.0
        return b * float(c_W(1, arb(b * r))) / r

    eps_fd = 1e-4
    max_diag_err = 0.0
    max_same_err = 0.0
    max_diff_err = 0.0
    max_same_viol = 0.0
    max_diff_viol = 0.0
    for _ in range(300):
        b_f = float(rng.uniform(0.15, 1.8))
        # 6 random staples S_1..S_6
        U1 = rng.normal(size=4); U1 /= np.linalg.norm(U1)
        U2 = rng.normal(size=4); U2 /= np.linalg.norm(U2)
        U3 = rng.normal(size=4); U3 /= np.linalg.norm(U3)
        S1 = qmul(qmul(U1, U2), U3)
        others = rng.normal(size=(5, 4)); others /= np.linalg.norm(others, axis=1, keepdims=True)
        B = np.sum(others, axis=0)
        h = S1 + B
        r = float(np.linalg.norm(h))
        if r < 0.05:
            continue
        # Unit tangent vectors X, Y in Im(H):
        X = np.zeros(4); X[1:] = rng.normal(size=3); X[1:] /= np.linalg.norm(X[1:])
        Y = np.zeros(4); Y[1:] = rng.normal(size=3); Y[1:] /= np.linalg.norm(Y[1:])
        def expq(t, V):
            return np.array([math.cos(t), math.sin(t)*V[1], math.sin(t)*V[2], math.sin(t)*V[3]])
        # 1) Diagonal S^3 Hessian of -F(U1 e^{t X} U2 U3):
        f0 = -logZ_float(b_f * r)
        fp = -logZ_float(b_f * float(np.linalg.norm(qmul(qmul(qmul(U1, expq(eps_fd, X)), U2), U3) + B)))
        fm = -logZ_float(b_f * float(np.linalg.norm(qmul(qmul(qmul(U1, expq(-eps_fd, X)), U2), U3) + B)))
        d2_fd = (fp - 2 * f0 + fm) / (eps_fd ** 2)
        v1 = qmul(qmul(qmul(U1, X), U2), U3)
        gr = g_float(b_f, r)
        f2r = b_f * b_f * float(c1p_W(arb(b_f * r)))
        d2_exact = gr * float(np.dot(B, S1)) + (gr - f2r) * (float(np.dot(h / r, v1)) ** 2)
        max_diag_err = max(max_diag_err, abs(d2_fd - d2_exact))
        # 2) Same-staple cross-Hessian d_t d_s (-F(U1 e^{t X} U2 e^{s Y} U3)):
        def eval_same(t, s):
            S = qmul(qmul(qmul(U1, expq(t, X)), qmul(U2, expq(s, Y))), U3)
            return -logZ_float(b_f * float(np.linalg.norm(S + B)))
        ds_fd = (eval_same(eps_fd, eps_fd) - eval_same(eps_fd, -eps_fd)
                 - eval_same(-eps_fd, eps_fd) + eval_same(-eps_fd, -eps_fd)) / (4 * eps_fd ** 2)
        v2 = qmul(qmul(U1, qmul(U2, Y)), U3)
        w12 = qmul(qmul(qmul(U1, X), qmul(U2, Y)), U3)
        ds_exact = -gr * float(np.dot(B, w12)) + (gr - f2r) * float(np.dot(h / r, v1)) * float(np.dot(h / r, v2))
        max_same_err = max(max_same_err, abs(ds_fd - ds_exact))
        rho_B = float(np.linalg.norm(B))
        same_ub = rho_B * g_float(b_f, abs(rho_B - 1.0)) + 0.095 * b_f * b_f
        max_same_viol = max(max_same_viol, abs(ds_exact) - same_ub)
        # 3) Diff-staple cross-Hessian (S1 with X, S2 = others[0] with Y):
        S2 = others[0]; B2 = np.sum(others[1:], axis=0)
        def eval_diff(t, s):
            s1_v = qmul(qmul(qmul(U1, expq(t, X)), U2), U3)
            s2_v = qmul(S2, expq(s, Y))
            return -logZ_float(b_f * float(np.linalg.norm(s1_v + s2_v + B2)))
        dd_fd = (eval_diff(eps_fd, eps_fd) - eval_diff(eps_fd, -eps_fd)
                 - eval_diff(-eps_fd, eps_fd) + eval_diff(-eps_fd, -eps_fd)) / (4 * eps_fd ** 2)
        u2_v = qmul(S2, Y)
        dd_exact = -gr * float(np.dot(v1, u2_v)) + (gr - f2r) * float(np.dot(h / r, v1)) * float(np.dot(h / r, u2_v))
        max_diff_err = max(max_diff_err, abs(dd_fd - dd_exact))
        max_diff_viol = max(max_diff_viol, abs(dd_exact) - b_f * b_f / 4.0)
    assert max_diag_err < 1e-5 and max_same_err < 1e-5 and max_diff_err < 1e-5
    assert max_same_viol <= 1e-12 and max_diff_viol <= 1e-12

    # Independent 265-bit sound bisection of b_BE^{6link}:
    sup_gf = arb_q(95, 1000)
    def be6_margin_265(ba: arb) -> arb:
        max_rg = arb(0)
        for i in range(500):
            r1 = arb(5) * i / 500
            r2 = arb(5) * (i + 1) / 500
            rmin = arb(0) if (r1.upper() <= 1 and r2.lower() >= 1) else min_arb(abs(r1 - 1), abs(r2 - 1))
            g_hi = (ba * ba / 4) if rmin == 0 else (ba * c_W(1, ba * rmin) / rmin)
            cand = r2 * g_hi
            if cand.upper() > max_rg.upper():
                max_rg = arb(cand.upper())
        same_c = max_rg + sup_gf * ba * ba
        diff_c = ba * ba / 4
        return 2 - 6 * max_rg - 12 * same_c - 90 * diff_c

    blo, bhi = arb_q(2096304, 10**7), arb_q(2096305, 10**7)
    assert_lt(arb(0), be6_margin_265(blo), "be6_265_lo")
    assert_lt(be6_margin_265(bhi), arb(0), "be6_265_hi")

    print(
        f"[Block 3A/3D MH3X] 6^3 spectrum EXACT, T=4,6 middle-link indep EXACT, "
        f"Patch M3X-1A-1 0.960 dR={arb_lb(dR_960_cert):.8f} (orig_fails_007={orig_960_fails_007}), "
        f"CG err={max_cg_err:.2e}, S^3 Hess FD err={max(max_diag_err,max_same_err,max_diff_err):.2e}, "
        f"8 covers & b_BE in [0.2096304, 0.2096305] PASS [{time.time()-t0:.2f}s]",
        flush=True,
    )
    return {
        "bipartite_trace_tight_ub": arb_ub(tr_tight),
        "hk_slopes_S_L_ub": arb_ub(S_L_hk),
        "hk_slopes_S_R_U009_ub": arb_ub(S_R_hk_009),
        "hk_slopes_S_R_U007_ub": arb_ub(S_R_hk_007),
        "patch_m3x_1a1_960_orig_fails_U007": orig_960_fails_007,
        "patch_m3x_1a1_960_b_right_cert": round(0.960 + arb_lb(dR_960_cert), 8),
        "obs_m3x_1b_kl_check": kl_check,
        "el2_cg_max_err": max_cg_err,
        "el2_max_s4_over_rhs": max_el2_ratio,
        "kt1_kt2_villain_controls": kt_chk,
        "perfect_covers_count": len(sols),
        "s3_hessian_fd_max_errs": {"diag": max_diag_err, "same": max_same_err, "diff": max_diff_err},
        "b_BE_6link_certified_bracket": [0.2096304, 0.2096305],
        "elapsed_s": round(time.time() - t0, 3),
    }


def audit_mh3x_patch_1ca() -> dict:
    """LIVE 4-process parallel 232-bit Arb re-certification of Bug/Patch M3X-1C-A (theta=1 d_lam & Wrt)."""
    t0 = time.time()
    if ROUTE_C not in sys.path:
        sys.path.insert(0, ROUTE_C)
    import verify_mech3o as v3o
    import verify_mech3x as v3x

    res3x = json.load(open(os.path.join(ROUTE_C, "mech3x_result.json")))
    ns_orig = v3x.build_upgraded_v3v_namespace()
    with tempfile.TemporaryDirectory() as td:
        jobs = [
            ("b3", v3o.CPP_3ST_INT128, os.path.join(td, "b3")),
            ("bhl", ns_orig["build_cpp_hist_low_v"](), os.path.join(td, "bhl")),
            ("bex14", ns_orig["build_cpp_exact_12_14_v"](), os.path.join(td, "bex14")),
            ("bfw", v3o.CPP_FLUX_WALK_INT, os.path.join(td, "bfw")),
            ("bpairs", ns_orig["CPP_PAIRS_ALL_INT"], os.path.join(td, "bpairs")),
            ("bk0v4", ns_orig["CPP_K0_V4_FAST"], os.path.join(td, "bk0v4")),
        ]
        with ThreadPoolExecutor(max_workers=6) as ex:
            bins = {nm: fut.result() for nm, fut in {nm: ex.submit(v3o.compile_cpp_ubsan, s, p) for nm, s, p in jobs}.items()}
        res_pr = subprocess.run([bins["bpairs"]], text=True, capture_output=True, check=True)
        pairs_rows_data = []
        for line in res_pr.stdout.splitlines():
            ps = line.split()
            if ps and ps[0] == "ROW":
                f2, rc, cc, nkv = int(ps[1]), int(ps[2]), int(ps[3]), int(ps[4])
                pairs_rows_data.append((f2, rc, cc, [(int(ps[5 + 2 * i]), int(ps[6 + 2 * i])) for i in range(nkv)]))
        res_hl = subprocess.run([bins["bhl"]], text=True, capture_output=True, check=True)
        hist_low = {"S6": [], "S8": [], "FIG8": [], "S10": [], "K10NS": [], "K10NS_SOLO0": [], "K10NS_SOLOK2": []}
        for line in res_hl.stdout.splitlines():
            ps = line.split()
            if not ps:
                continue
            tag = ps[0]
            if tag in ("S6", "S8", "FIG8", "S10"):
                hist_low[tag].append((int(ps[1]), int(ps[2]), tuple(int(x) for x in ps[3:])))
            elif tag == "K10NS":
                hist_low[tag].append((int(ps[1]), int(ps[2]), int(ps[3]), int(ps[4]), tuple(int(x) for x in ps[6:])))
            elif tag == "K10NS_SOLO0":
                hist_low[tag].append((int(ps[1]), int(ps[2]), int(ps[3]), tuple(int(x) for x in ps[5:])))
            elif tag == "K10NS_SOLOK2":
                n1, n2 = int(ps[3]), int(ps[4])
                hist_low[tag].append((int(ps[1]), int(ps[2]), tuple(int(x) for x in ps[5:5 + n1]), tuple(int(x) for x in ps[5 + n1:5 + n1 + n2])))
        SC12 = arb(10**12)
        res_fw = subprocess.run([bins["bfw"], "100", "10550"], text=True, capture_output=True, check=True)
        fw_raw_ser, tail_max_ser = {}, "1"
        for line in res_fw.stdout.splitlines():
            ps = line.split()
            if ps and ps[0] == "FW":
                n = int(ps[1])
                fw_raw_ser[n] = [(arb(int(x)) * arb(2592) / arb(n) / SC12).str(40, radius=False) for x in ps[2:10]]
            elif ps and ps[0] == "TAILMAX":
                tail_max_ser = (arb(int(ps[2])) / SC12).str(40, radius=False)
        c2_json = res3x["block1b_hk_world_records"]["class2_raw_total_by_Nmin"]
        specs = [
            (960, (375, 10000), (790, 100000), (133, 10000), 16, [
                ("U_lt_001030", 1030, 100000), ("U_lt_000800", 800, 100000),
                ("U_lt_000750", 750, 100000), ("U_lt_000700", 700, 100000),
            ]),
            (965, (382, 10000), (830, 100000), (136, 10000), 16, [
                ("U_lt_001030", 1030, 100000), ("U_lt_000950", 950, 100000),
                ("U_lt_000900", 900, 100000), ("U_lt_000850", 850, 100000),
            ]),
            (967, (385, 10000), (848, 100000), (138, 10000), 14, [
                ("U_lt_001030", 1030, 100000), ("U_lt_001020", 1020, 100000),
                ("U_lt_000990", 990, 100000), ("U_lt_000950", 950, 100000),
            ]),
            (968, (387, 10000), (857, 100000), (139, 10000), 14, [
                ("U_lt_001030", 1030, 100000), ("U_lt_001028", 1028, 100000),
                ("U_lt_001025", 1025, 100000), ("U_lt_001020", 1020, 100000),
            ]),
        ]
        # Run BOTH strict d_1 = D0_1/sqrt(1-D0_1^2) across all 4 couplings!
        tasks = [
            (bn, c2, c4, d1, nm, bins, pairs_rows_data, hist_low, fw_raw_ser, tail_max_ser, c2_json[str(nm)], tgts, False)
            for bn, c2, c4, d1, nm, tgts in specs
        ]
        ctx = mp.get_context("fork")
        with ProcessPoolExecutor(max_workers=4, mp_context=ctx) as pex:
            fixed_res = dict(pex.map(_worker_patch_m3x_1ca, tasks))

        summary = {}
        for bn, _, _, _, nm, tgts in specs:
            orig = res3x["block1b_hk_world_records"]["couplings"][f"b_HK_{bn}"]
            fix = fixed_res[bn]
            best_u = None
            for tk, un, ud in tgts:
                if fix["closures"][tk]["status"] == "PROVED_UNCONDITIONAL":
                    if best_u is None or un < best_u:
                        best_u = un
            summary[f"b_HK_{bn}"] = {
                "W_tilde_t2_avg_orig": orig["stage1"]["W_tilde_t2_ub"],
                "W_tilde_t2_end1_fixed": fix["W_tilde_t2_end_ub"],
                "d_lam_orig": orig["stage1"]["d_lam_ub"],
                "d_lam_fixed": fix["d_lam_fix_ub"],
                "lam_fac_orig": orig["stage1"]["lam_fac_ub"],
                "lam_fac_fixed": fix["lam_fac_fix_ub"],
                "best_U_orig": orig["best_certified_U_target"],
                "best_U_fixed": (best_u / 100000.0) if best_u is not None else None,
                "U1030_status_fixed": fix["closures"]["U_lt_001030"]["status"],
                "U1030_ratio_fixed": fix["closures"]["U_lt_001030"].get("raw_safety_ratio", 0.0),
                "U1030_rhs_fixed": fix["closures"]["U_lt_001030"].get("rhs_ub", None),
                "closures_fixed": fix["closures"],
            }
            print(
                f"[Block 3C Patch M3X-1C-A] b_HK={bn/1000:.3f}: d_lam {orig['stage1']['d_lam_ub']:.5f} -> {fix['d_lam_fix_ub']:.5f} | "
                f"U1030={fix['closures']['U_lt_001030']['status']} (rat={fix['closures']['U_lt_001030'].get('raw_safety_ratio',0):.4f}) | "
                f"best_U: {orig['best_certified_U_target']} -> {summary[f'b_HK_{bn}']['best_U_fixed']}",
                flush=True,
            )
    return {"couplings": summary, "elapsed_s": round(time.time() - t0, 3)}


# =============================================================================
# BLOCK 4 — ADVERSARIAL STRESS-TESTS OF OPENAI #329, #330, #331, #332
# =============================================================================
def audit_openai_329_332() -> dict:
    t0 = time.time()
    rng = np.random.default_rng(17202)

    # --- #329: Eq. (3) => Eq. (1) with huge zero-mode atom + Lorentz boost orbit reach ---
    # 1) Test Lorentz boost reach for 200 pairs (a, b) with 0 <= a < b and 200 masses mu in [0, b) (incl. mu = 0!)
    boost_ok = 0
    for _ in range(200):
        a = float(rng.uniform(0.0, 2.0))
        b = a + float(rng.uniform(0.05, 3.0))
        for mu in (0.0, float(rng.uniform(0.0, b * 0.99))):
            E_tgt = 0.5 * (max(a, mu) + b)
            if mu == 0.0:
                # Null vector (E0, 0, 0; E0) boosted along x1 by r = log(E_tgt / E0)
                E0 = float(rng.uniform(0.01, 5.0))
                r = math.log(E_tgt / E0)
                E_b = E0 * math.cosh(r) + E0 * math.sinh(r)
                p_b = E0 * math.sinh(r) + E0 * math.cosh(r)
            else:
                r = math.acosh(E_tgt / mu)
                E_b = mu * math.cosh(r)
                p_b = mu * math.sinh(r)
            assert a < E_b < b and abs(E_b * E_b - p_b * p_b - mu * mu) < 1e-11
            boost_ok += 1

    # 2) #329 Eq. (3) + #330 Eq. (2): x^n(1-x) <= e^{-mn} on [0, e^{-m}] u {1} with huge E=0 atom (weight 1000!)
    m_gap = 0.75
    em = math.exp(-m_gap)
    xs = np.concatenate(([1.0], np.linspace(0.0, em, 2000)))
    ws = np.concatenate(([1000.0], rng.uniform(0.0, 1.0, 2000)))
    C0 = float(np.sum(ws))
    for n in (1, 2, 5, 10, 20):
        diff = float(np.sum(ws * (xs ** n) * (1.0 - xs)))
        assert 0.0 <= diff <= (em ** n) * C0 + 1e-12
    # Also verify positive 2x2 matrix measure off-diagonal Cauchy-Schwarz transfer:
    for _ in range(50):
        # Build PSD 2x2 weights at each point of [0, em] u {1}
        npts = 30
        x_pts = np.concatenate(([1.0], rng.uniform(0.0, em, npts - 1)))
        a_w = rng.uniform(0.1, 2.0, npts)
        b_w = rng.uniform(0.1, 2.0, npts)
        rho_w = rng.uniform(-0.99, 0.99, npts)
        c_w = rho_w * np.sqrt(a_w * b_w)
        Cff0, Cgg0 = float(np.sum(a_w)), float(np.sum(b_w))
        for n in (1, 3, 7):
            diff_fg = abs(float(np.sum(c_w * (x_pts ** n) * (1.0 - x_pts))))
            assert diff_fg <= (em ** n) * math.sqrt(Cff0 * Cgg0) + 1e-12

    # --- #331: 200 random non-commuting PSD (Q, A_D) tests of Eq. (3), Eq. (4), Eq. (6), Poisson, Eq. (2) ---
    max_eq3_viol = 0.0
    max_eq6_err = 0.0
    for trial in range(200):
        dim = 8
        # Include degenerate eigenvalues on first 40 trials!
        if trial < 40:
            lams = np.array([1.0, 1.0, 0.7, 0.7, 0.4, 0.4, 0.1, 0.05])
        else:
            lams = np.sort(rng.uniform(0.05, 1.0, dim))[::-1]
            lams[0] = 1.0
        Q = np.diag(lams)
        A_D = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
        B = A_D.conj().T @ A_D
        w_t, D_t, l_pow = 1, 2, 3
        R_t = 0 if (trial % 5 == 0) else 4  # Test R = 0 explicitly!
        S_t = R_t + l_pow * (2 * w_t + D_t)
        z = float(np.sum(lams ** S_t))
        p_j = (lams ** S_t) / z
        L_j = (lams ** (-2 * w_t)) * np.real(np.diag(B))
        lhs = float(np.sum(p_j * (L_j ** l_pow)))
        M = np.diag(lams ** (D_t / 2.0)) @ B @ np.diag(lams ** (D_t / 2.0))
        M_l = np.linalg.matrix_power(M, l_pow)
        rhs = float(np.real(np.trace(np.diag(lams ** R_t) @ M_l))) / z
        max_eq3_viol = max(max_eq3_viol, lhs - rhs)
        assert lhs <= rhs + 1e-10
        # Check Eq. (6) joint energy-momentum trace identity on a 1D spatial ring of size 4:
        ks = rng.integers(-2, 2, size=dim) * (math.pi / 2.0)
        x_shift = 1.0
        n_del = 1
        S6 = 2 * w_t + n_del * D_t + 4
        z6 = float(np.sum(lams ** S6))
        p6 = (lams ** S6) / z6
        U_x = np.diag(np.exp(1j * ks * x_shift))
        tr_val = np.trace(np.diag(lams ** (S6 - 2 * w_t - n_del * D_t)) @ A_D.conj().T @ np.diag(lams ** (n_del * D_t)) @ U_x @ A_D @ U_x.conj().T) / z6
        sum_val = 0.0j
        for i in range(dim):
            for j in range(dim):
                dE = -D_t * math.log(lams[i] / lams[j])
                dk = ks[i] - ks[j]
                sum_val += p6[j] * (lams[j] ** (-2 * w_t)) * (abs(A_D[i, j]) ** 2) * np.exp(-n_del * dE + 1j * dk * x_shift)
        max_eq6_err = max(max_eq6_err, abs(tr_val - sum_val))
    assert max_eq3_viol <= 1e-10 and max_eq6_err < 1e-11

    # #331 Eq. (2) directed open set hit for all mu in [0, b):
    for a, b, eps in [(0.0, 1.0, 0.05), (0.3, 1.5, 0.01), (1.2, 2.0, 1e-4)]:
        for mu in np.linspace(0.0, b * 0.99, 25):
            E = 0.5 * (max(a, mu) + b)
            k1 = math.sqrt(E * E - mu * mu)
            assert a < E < b and 0.0 < k1 < b

    # --- #332: Exact SymPy reciprocal crossing + Eq. (4) + unit-circle |1 - z1 z2 z3|^2 <= 3 sum |1 - z_j|^2 + Eq. (3) ---
    t_s, h_s, m_s = sp.symbols("t h m", positive=True)
    P_s = m_s * t_s
    g1_in, g2_in = sp.Matrix([t_s - h_s, h_s]), sp.Matrix([0, P_s])
    g1_out, g2_out = sp.Matrix([t_s - 2 * h_s, 0]), sp.Matrix([-m_s * h_s, P_s - m_s * h_s])
    # Same diagonal spatial cycle m(t-h)(1, -1):
    assert sp.simplify(m_s * g1_in - g2_in - m_s * (t_s - h_s) * sp.Matrix([1, -1])) == sp.Matrix([0, 0])
    assert sp.simplify(m_s * g1_out - g2_out - m_s * (t_s - h_s) * sp.Matrix([1, -1])) == sp.Matrix([0, 0])
    # Same closing shift along (1,-1) & diagonal clocks t/2 and t/2 - h:
    e_plus, e_minus = sp.Matrix([1, 1]), sp.Matrix([1, -1])
    assert sp.simplify(g1_in - ((t_s / 2) * e_plus + (t_s / 2 - h_s) * e_minus)) == sp.Matrix([0, 0])
    assert sp.simplify(g1_out - ((t_s / 2 - h_s) * e_plus + (t_s / 2 - h_s) * e_minus)) == sp.Matrix([0, 0])
    # Exact volume ratio = 1 - 2h/t:
    vol_in = abs(sp.Matrix.hstack(g1_in, g2_in).det())
    vol_out = abs(sp.Matrix.hstack(g1_out, g2_out).det())
    vol_ratio = sp.simplify(((t_s - 2 * h_s) * (P_s - m_s * h_s)) / ((t_s - h_s) * P_s))
    assert sp.simplify(vol_ratio - (1 - 2 * h_s / t_s)) == 0
    # Epsilon bound <= 4h/t for h <= t/8:
    r_s = (t_s - h_s) / 8
    eps_s = sp.simplify(h_s / (t_s / 2 - h_s - r_s))
    # At h = t/8, eps = (t/8) / (t/2 - t/8 - 7t/64) = 8 / 17 < 4/8 = 1/2!
    assert sp.simplify(eps_s.subs(h_s, t_s / 8) - sp.Rational(8, 17)) == 0
    assert sp.Rational(8, 17) < sp.Rational(1, 2)

    # Unit-circle inequality |1 - z1 z2 z3|^2 <= 3 sum |1 - z_j|^2 across 10,000 random unit triples + saturation:
    th3 = rng.uniform(-math.pi, math.pi, size=(10000, 3))
    zs = np.exp(1j * th3)
    lhs_uc = np.abs(1.0 - zs[:, 0] * zs[:, 1] * zs[:, 2]) ** 2
    rhs_uc = 3.0 * np.sum(np.abs(1.0 - zs) ** 2, axis=1)
    assert float(np.max(lhs_uc - rhs_uc)) <= 1e-13
    # Saturation at z1 = z2 = z3 = exp(i*theta) as theta -> 0: ratio -> 1.000000!
    th_tiny = 1e-4
    sat_ratio = (abs(1.0 - np.exp(3j * th_tiny)) ** 2) / (3.0 * 3.0 * abs(1.0 - np.exp(1j * th_tiny)) ** 2)
    assert abs(sat_ratio - 1.0) < 1e-7

    # #332 Eq. (4) trace ratio z(y,y) z(v-y,y) / z(v,y) <= z(y,y)^2 on 100 random spectra (v >= 2y):
    for _ in range(100):
        E_spec = np.concatenate(([0.0], rng.uniform(0.01, 5.0, 20)))
        y_v = float(rng.uniform(0.5, 3.0))
        v_v = float(rng.uniform(2.0 * y_v, 5.0 * y_v))
        zy = float(np.sum(np.exp(-y_v * E_spec)))
        zvy = float(np.sum(np.exp(-(v_v - y_v) * E_spec)))
        zv = float(np.sum(np.exp(-v_v * E_spec)))
        assert zy * zvy / zv <= zy * zy + 1e-12

    print(
        f"[Block 4 OPENAI #329-#332] boost={boost_ok}/400, #331 eq3_viol={max_eq3_viol:.2e}, "
        f"eq6_err={max_eq6_err:.2e}, #332 SymPy exact & sat_ratio={sat_ratio:.8f} PASS [{time.time()-t0:.2f}s]",
        flush=True,
    )
    return {
        "329_boost_pairs_passed": boost_ok,
        "330_matrix_measure_cs_passed": True,
        "331_eq3_max_viol": max_eq3_viol,
        "331_eq6_max_err": max_eq6_err,
        "332_sympy_reciprocal_crossing_exact": True,
        "332_vol_ratio_exact": str(vol_ratio),
        "332_eps_at_h_t8": "8/17 < 1/2",
        "332_unit_circle_sat_ratio": sat_ratio,
        "elapsed_s": round(time.time() - t0, 3),
    }


def main():
    t_all = time.time()
    print("=== WAVE 172 NUCLEAR RED-TEAM AUDIT (Route E — Agent 5) ===", flush=True)
    locks_before = snapshot_locks(EXTERNAL_TARGETS)

    blk2 = audit_hole_checks_replay()
    blk3ad = audit_mh3x_block1a_and_2()
    blk3c = audit_mh3x_patch_1ca()
    blk4 = audit_openai_329_332()
    blk1 = audit_lean_block()

    locks_after = snapshot_locks(EXTERNAL_TARGETS)
    assert locks_before == locks_after, "EXTERNAL FILE INTEGRITY VIOLATED!"
    print(f"[LOCKS] All {len(EXTERNAL_TARGETS)}/{len(EXTERNAL_TARGETS)} external (mtime_ns, size, sha256) UNCHANGED!", flush=True)

    out = {
        "wave": 172,
        "status": "AUDIT_COMPLETE_EXIT_0",
        "arb_precision_bits": 265,
        "external_locks_verified": len(EXTERNAL_TARGETS),
        "block1_lean": blk1,
        "block2_hole_checks_replay": blk2,
        "block3_mh3x_block1a_and_2": blk3ad,
        "block3c_mh3x_patch_1ca": blk3c,
        "block4_openai_329_332": blk4,
        "total_elapsed_s": round(time.time() - t_all, 3),
    }
    out_path = os.path.join(ROUTE_E, "audit_wave172.json")
    with open(out_path, "w") as fp:
        json.dump(out, fp, indent=2)
    print(f"=== WAVE 172 AUDIT COMPLETE IN {out['total_elapsed_s']}s -> {out_path} ===", flush=True)


if __name__ == "__main__":
    main()
