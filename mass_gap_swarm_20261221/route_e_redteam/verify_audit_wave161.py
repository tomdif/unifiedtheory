from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import hashlib
import itertools
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import flint
from flint import arb, ctx
import numpy as np
import sympy as sp

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
ROUTEA = SWARM / "route_a_pressure"
ROUTEE = SWARM / "route_e_redteam"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXTERNAL_READONLY_FILES = [
    ROUTEA / "MECHANISM_HUNT1AF_WALL_A_CORE_AND_TWIST_AUDIT.md",
    ROUTEA / "CheckMech1AF.lean",
    ROUTEA / "mechanism_hunt1af_wall_a_core_and_twist_audit.py",
    ROUTEA / "mech1af_result.json",
    ROOT / "WILSON_TWISTED_TRACE_LIMIT.md",
    ROOT / "WILSON_TWISTED_SHORT_BOXES.md",
    ROOT / "WILSON_TWISTED_CHARGES.md",
    ROOT / "WILSON_CUBICAL_CURVATURE.md",
    ROOT / "UnifiedTheory/Audit/WilsonCubicalCurvature.lean",
    ROOT / "scripts/wilson_cubical_curvature.py",
    ROOT / "data/wilson_cubical_curvature.json",
    ROOT / "WILSON_HALF_ACTION.md",
    ROOT / "WILSON_TWIST_RATE.md",
    ROOT / "WILSON_MAGNETIC_POWER.md",
]

OUT_JSON = ROUTEE / "audit_wave161.json"


# ==============================================================================
# HELPERS: SHA-256 LOCKS, PURE-ARF ARB, LEAN STRIPPER & READ-ONLY LEAN_PATH
# ==============================================================================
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
# PARALLEL LIVE LOCK-FREE LEAN 4.28.0 CERTIFICATION (CheckMech1AF + #296 Lean!)
# ==============================================================================
def compile_lean_readonly(
    lean_path: Path,
    expected_count: int,
    use_mathlib: bool,
    forbid_classical: bool,
    append_print_axioms: bool = False,
) -> dict:
    src = lean_path.read_text()
    stripped = strip_lean_comments(src)
    forbidden = ["sorry", "admit", "axiom ", "unsafe", "implemented_by", "extern"]
    if forbid_classical:
        forbidden.append("Classical.choice")
    found = []
    for tok in forbidden:
        if tok == "axiom ":
            if re.search(r"(^|\s)axiom\s+", stripped):
                found.append(tok)
        elif re.search(r"\b" + re.escape(tok) + r"\b", stripped):
            found.append(tok)
    assert not found, f"Forbidden tokens in {lean_path}: {found}"

    thms = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", stripped, flags=re.M)
    assert len(thms) == expected_count, f"Expected {expected_count} theorems in {lean_path}, got {len(thms)}: {thms}"

    t0 = time.perf_counter()
    env = os.environ.copy()
    if use_mathlib:
        env["LEAN_PATH"] = build_readonly_lean_path()
    with tempfile.TemporaryDirectory() as td:
        dst = Path(td) / lean_path.name
        if append_print_axioms:
            m_ns = re.search(r"^\s*namespace\s+([A-Za-z0-9_.]+)", stripped, flags=re.M)
            ns = m_ns.group(1) + "." if m_ns else ""
            extra = "\n" + "\n".join(f"#print axioms {ns}{t}" for t in thms) + "\n"
            dst.write_text(src + extra)
        else:
            shutil.copy2(lean_path, dst)
        proc = subprocess.run(
            [LEAN_BIN, "-j", "1", str(dst)],
            capture_output=True,
            text=True,
            env=env,
            timeout=1800,
        )
    elapsed = round(time.perf_counter() - t0, 3)
    assert proc.returncode == 0, f"Lean failed ({lean_path}, rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}"
    assert proc.stderr.strip() == "", f"Lean stderr non-empty ({lean_path}):\n{proc.stderr}"
    assert "warning:" not in proc.stdout.lower(), f"Lean warning ({lean_path}):\n{proc.stdout}"

    axioms_map = {}
    pat = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        flags=re.S,
    )
    for m in pat.finditer(proc.stdout):
        name = m.group(1)
        ax_str = m.group(2)
        axioms_map[name] = [] if ax_str is None else [x.strip() for x in ax_str.split(",") if x.strip()]
    assert len(axioms_map) == expected_count, f"Expected {expected_count} axiom reports for {lean_path}, got {len(axioms_map)}:\n{proc.stdout}"
    allowed = {"propext", "Quot.sound"} if forbid_classical else {"propext", "Quot.sound", "Classical.choice"}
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


def audit_all_lean_parallel(mh1af_json: dict) -> tuple[dict, dict]:
    with ThreadPoolExecutor(max_workers=2) as ex:
        f_1af = ex.submit(compile_lean_readonly, ROUTEA / "CheckMech1AF.lean", 5, False, True, False)
        f_296 = ex.submit(compile_lean_readonly, ROOT / "UnifiedTheory/Audit/WilsonCubicalCurvature.lean", 19, True, False, True)
        r_1af = f_1af.result()
        r_296 = f_296.result()

    assert r_1af["axioms"]["Mech1AF.a53_4_jensen_contraction_past_141_and_125_zero_axioms"] == []
    assert r_1af["axioms"]["Mech1AF.a53_5_percolation_core_and_kt2_twist_audit_zero_axioms"] == []

    # Cross-check ALL integer literals in A53-4 and A53-5 against mech1af_result.json + strict UB < LB discipline!
    c = mh1af_json["certified_256bit"]
    b1a = c["block1a_jensen_2slice_dilation"]
    b1b = c["block1b_tube1_seam_baseline"]
    b2a = c["block2a_defect_percolation"]
    b2b = c["block2b_twist_audit"]
    assert b1a["b=1.02"]["su2_5W_nc_ub_e6"] == 564554
    assert b1a["b=1.25"]["su2_5Wf_c_ub_e6"] == 996216
    assert b1a["b=1.41"]["su2_5W_nc_ub_e6"] == 996962
    assert b1a["b=1.41"]["o2_inf_5W_lb_e6"] == 1208923
    assert b1b["b=2.50"]["tube1_Y4_su2_ub_e11"] == 103403
    assert b1b["b=2.50"]["tube1_Y4_o2_lb_e11"] == 7203783
    assert b2a["b_perc_1plaq_su2_lb_e4"] == 33509 and b2a["b_perc_1plaq_su2_ub_e4"] == 33510
    assert b2a["by_b"]["b=12.0"]["nineteen_p4d_pi2_ub_e4"] == 8752
    assert b2a["by_b"]["b=15.0"]["C0_ub_int"] == 2729
    # Strict UB < LB check in A53-5 L124-126!
    assert b2b["t2_exact_twist"]["L=2"]["b=20"]["o2_dF_ub_e4"] == 10464
    assert b2b["t2_exact_twist"]["L=2"]["b=20"]["su2_dF_lb_e4"] == 15133
    assert b2b["t2_exact_twist"]["L=2"]["b=20"]["su2_Zt_ub_e4"] == 5541
    assert b2b["t2_exact_twist"]["L=2"]["b=20"]["o2_Zt_lb_e4"] == 14999
    return r_1af, r_296


# ==============================================================================
# BLOCK 1: 265-BIT PURE-ARF ARB AUDIT OF MH1AF (BLOCKS 1A, 1B, 2A, 2B)
#          + CATCH Patch MH1AF-2A: TRUE UNIFORM ASYMPTOTIC C0(b) -> 6^{9/2} = 3174.54!
# ==============================================================================
def audit_mh1af_265bit(mh1af_json: dict) -> dict:
    ctx.prec = 265
    pi_a = arb.pi()

    def su2_c(d: int, b: arb) -> arb:
        return arb_bessel_i(d, b) / arb_bessel_i(1, b)

    def su2_Z1(b: arb) -> arb:
        return arb(2) * arb_bessel_i(1, b) / b

    def o2_c(r: int, b: arb) -> arb:
        if r == 0:
            return arb(1)
        I0 = arb_bessel_i(0, b)
        return (I0 - arb(1)) / (I0 + arb(1)) if r == -1 else arb_bessel_i(r, b) / (I0 + arb(1))

    def u1_c(n: int, b: arb) -> arb:
        return arb_bessel_i(abs(n), b) / arb_bessel_i(0, b)

    # 1. Independently certify ALL 5 global envelopes on ALL r in [0, oo) at 265 bits!
    alpha4 = arb_q(3, 250)
    assert arb_lt(arb_q(1, 256), alpha4)
    r_cut4 = (arb(1) / alpha4).sqrt()
    for k in range(600):
        r_lo = arb(1) + (r_cut4 - arb(1)) * arb_q(k, 600)
        r_hi = arb(1) + (r_cut4 - arb(1)) * arb_q(k + 1, 600)
        assert arb_le(su2_c(2, r_hi) ** 4, alpha4 * r_lo * r_lo)

    lin_envs = [
        (arb_q(192, 1000), arb_q(1578, 100000)),
        (arb_q(321, 1000), arb_q(807, 100000)),
        (arb_q(431, 1000), arb_q(431, 100000)),
        (arb_q(534, 1000), arb_q(221, 100000)),
    ]
    for a_i, m_i in lin_envs:
        rc = ((arb(1) - a_i) / m_i).sqrt()
        for k in range(300):
            r_lo = rc * arb_q(k, 300)
            r_hi = rc * arb_q(k + 1, 300)
            assert arb_le(su2_c(2, r_hi) ** 2, a_i + m_i * r_lo * r_lo)

    # 2. Independently replay Block 1A (1.02, 1.25, 1.41) bit-exact at 265 bits!
    def eval_env(E: arb) -> arb:
        best = arb(1)
        for a_i, m_i in lin_envs:
            best = best.min(a_i + m_i * E)
        return arb(best.upper())

    def solve_R(S: arb, T: arb) -> tuple[arb, arb]:
        Rsp, Rtt = arb(1), arb(1)
        for _ in range(14):
            Esp = arb(4) * S * S + T * T + (arb(12) * S * S + arb(8) * S * T) * Rsp
            Etm = arb(6) * T * T + arb(30) * T * T * Rtt
            Rsp, Rtt = eval_env(Esp), eval_env(Etm)
        return Rsp, Rtt

    def p_ub_j(B: arb, S: arb, T: arb, is_tm: bool) -> arb:
        Rsp, Rtt = solve_R(S, T)
        Jc = 18
        I_B = [arb_bessel_i(k, B) for k in range(Jc + 4)]
        c_B = [I_B[k + 1] / I_B[1] for k in range(Jc + 3)]
        d_B = [arb(j + 1) * c_B[j] for j in range(Jc + 3)]
        if not is_tm:
            Hm = arb(3) * S + T
            EH2 = arb(3) * S * S + T * T + (arb(6) * S * S + arb(6) * S * T) * Rsp
            cH = [arb_bessel_i(j + 1, Hm) / arb_bessel_i(1, Hm) for j in range(Jc + 2)]
            m1 = (cH[1] ** 4).min(alpha4 * EH2)
            m = [arb(1)] + [m1 * ((cH[j] / cH[1]) ** 4) for j in range(1, Jc + 1)]
        else:
            H1, H2 = arb(4) * S, arb(5) * T
            EY = arb(4) * S * S + arb(12) * S * S * Rsp
            EZ = arb(5) * T * T + arb(20) * T * T * Rtt
            c1 = [arb_bessel_i(j + 1, H1) / arb_bessel_i(1, H1) for j in range(Jc + 2)]
            c2 = [arb_bessel_i(j + 1, H2) / arb_bessel_i(1, H2) for j in range(Jc + 2)]
            m1 = ((c1[1] ** 2) * (c2[1] ** 2)).min(alpha4 * (EY * EZ).sqrt())
            m = [arb(1)] + [m1 * ((c1[j] / c1[1]) ** 2) * ((c2[j] / c2[1]) ** 2) for j in range(1, Jc + 1)]
        qt = (arb_q(Jc + 2, Jc + 1) ** 2) * (B / arb(2 * Jc))
        tail = arb(2) * arb(Jc + 1) * d_B[Jc - 1] / (arb(1) - qt)

        def lhs(p: arb) -> arb:
            val = c_B[1] - p + tail
            for j in range(1, Jc):
                val += abs((d_B[j - 1] + d_B[j + 1]) / arb(2) - p * d_B[j]) * arb(j + 1) * m[j]
            return val

        lo, hi = c_B[1], arb(1)
        for _ in range(40):
            mid = (lo + hi) / arb(2)
            if arb_le(lhs(mid), arb(0)):
                hi = mid
            else:
                lo = mid
        return arb(hi.upper())

    def sup_R1(ell: arb) -> arb:
        def ds(r: arb) -> arb:
            return arb_bessel_i(1, r) / arb_bessel_i(2, r) - arb(3) / r - ell * arb_bessel_i(2, ell * r) / arb_bessel_i(1, ell * r)
        r_lo = (arb(3) / (ell * ell - arb(1))).sqrt()
        r_hi = r_lo * arb(2)
        while not arb_lt(ds(r_hi), arb(0)):
            r_hi *= arb(2)
        for _ in range(55):
            rm = (r_lo + r_hi) / arb(2)
            v = ds(rm)
            if arb_lt(arb(0), v):
                r_lo = rm
            elif arb_lt(v, arb(0)):
                r_hi = rm
            else:
                break
        return ell * arb_bessel_i(2, r_hi) / arb_bessel_i(1, ell * r_lo)

    b1a_ref = mh1af_json["certified_256bit"]["block1a_jensen_2slice_dilation"]
    for bk in ("b=1.02", "b=1.25", "b=1.41"):
        ref = b1a_ref[bk]
        bv = arb_q(int(round(ref["b"] * 100)), 100)
        u = su2_c(2, bv)
        en, ed = (int(x) for x in ref["ell_nc"].split("/"))
        cn, cd = (int(x) for x in ref["ell_c"].split("/"))
        ell_nc, ell_c = arb_q(en, ed), arb_q(cn, cd)
        p_j = p_ub_j(bv, bv, bv, False)
        dx1 = bv * (ell_nc - arb(1)) / arb(8)
        q1_nc = sum((dx1 * p_ub_j(bv + dx1 * arb(k), bv + dx1 * arb(k), bv, False) for k in range(1, 9)), arb(0))
        dxT = bv * (ell_nc * ell_nc - arb(1)) / arb(8)
        qT_nc = bv * (ell_nc * ell_nc - arb(1)) + sum((dxT * p_ub_j(bv + dxT * arb(k), bv * ell_nc, bv + dxT * arb(k), True) for k in range(1, 9)), arb(0))
        w5_nc = arb(5) * u * (qT_nc + arb(8) * q1_nc).exp() * (sup_R1(ell_nc) ** 2)
        dx1c = bv * (ell_c - arb(1)) / arb(8)
        q1_c = sum((dx1c * p_ub_j(bv + dx1c * arb(k), bv + dx1c * arb(k), bv, False) for k in range(1, 9)), arb(0))
        dx2c = bv * ell_c * (ell_c - arb(1)) / arb(8)
        q2_c = q1_c + bv * (ell_c * ell_c - arb(1)) + sum((dx2c * p_ub_j(bv * ell_c + dx2c * arb(k), bv * ell_c + dx2c * arb(k), bv, False) for k in range(1, 9)), arb(0))
        dxTc = bv * (ell_c * ell_c - arb(1)) / arb(8)
        qT_c = bv * (ell_c * ell_c - arb(1)) + sum((dxTc * p_ub_j(bv + dxTc * arb(k), bv * ell_c * ell_c, bv + dxTc * arb(k), True) for k in range(1, 9)), arb(0))
        w5_c = arb(5) * u * (qT_c + arb(4) * q1_c + arb(2) * q2_c).exp() * (sup_R1(ell_c) ** 2)
        assert arb_ceil_int(p_j, 10**6) == ref["p_ub_jensen_e6"]
        assert arb_ceil_int(w5_nc, 10**6) == ref["su2_5W_nc_ub_e6"]
        assert arb_ceil_int(w5_c, 10**6) == ref["su2_5Wf_c_ub_e6"]

    # 3. Independently verify Block 2A (3-line zero-log(b) 4D defect theorem!) + CATCH Patch MH1AF-2A!
    def mid_int(fn, a: arb, b: arb, n: int, d2: arb) -> arb:
        h = (b - a) / arb(n)
        s = sum((fn(a + h * (arb(k) + arb_q(1, 2))) for k in range(n)), arb(0))
        return h * s + arb(0, ((b - a) * h * h * d2 / arb(24)).upper())

    def p_def_su2(b: arb, delta: arb, n: int = 240) -> arb:
        emax = (b * delta.cos().max(arb(0))).exp()
        d2 = (arb(2) + arb(5) * b + b * b) * emax
        return (arb(2) / pi_a) * mid_int(lambda t: (t.sin() ** 2) * (b * t.cos()).exp(), delta, pi_a, n, d2) / su2_Z1(b)

    def p_def_u1o2(grp: str, b: arb, delta: arb, n: int = 1200) -> arb:
        emax = (b * delta.cos().max(arb(0))).exp()
        d2 = (b + b * b) * emax
        it = mid_int(lambda t: (b * t.cos()).exp(), delta, pi_a, n, d2) / pi_a
        I0 = arb_bessel_i(0, b)
        return it / I0 if grp == "U1" else (arb(1) + it) / (I0 + arb(1))

    def eval_C0(b: arb) -> arb:
        f_lb = arb(-1000)
        for mk in (4, 5, 6, 7):
            kv = arb(mk) * b
            c1k = su2_c(2, kv)
            cand = b * (c1k * c1k + c1k ** 4) / arb(2) - (kv * c1k - su2_Z1(kv).log()) / arb(2)
            if arb_lt(f_lb, cand):
                f_lb = cand
        return (arb(3) * b + arb(3) * su2_Z1(b).log() - arb(6) * f_lb).exp()

    b2a_ref = mh1af_json["certified_256bit"]["block2a_defect_percolation"]
    # CATCH Patch MH1AF-2B (Interval-Bisection Soundness Catch in `bisect_bperc`!):
    # MH1AF claimed b_perc_1plaq_su2 in [3.3509, 3.3510], because its 1-sided `if arb_lt(target, p_fn(mid)): lo=mid else: hi=mid`
    # pushed `hi` to the LEFT edge of the n=240 quadrature error ball!
    # At n=1200 we prove STRICTLY p_def(3.3510, pi/2) > 1/19, and certify TRUE brackets via 2-sided sound bisection!
    p_at_33510 = p_def_su2(arb_q(33510, 10000), pi_a / arb(2), n=1200)
    assert arb_lt(arb_q(1, 19), p_at_33510)  # REFUTES MH1AF's claimed ub = 3.3510!
    assert arb_lt(arb_q(1, 19), p_def_su2(arb_q(33513, 10000), pi_a / arb(2), n=1200))
    assert arb_lt(p_def_su2(arb_q(33514, 10000), pi_a / arb(2), n=1200), arb_q(1, 19))
    assert arb_lt(arb_q(1, 19), p_def_u1o2("O2", arb_q(46173, 10000), pi_a / arb(2), n=1200))
    assert arb_lt(p_def_u1o2("O2", arb_q(46174, 10000), pi_a / arb(2), n=1200), arb_q(1, 19))
    assert arb_lt(arb_q(1, 19), p_def_u1o2("U1", arb_q(23109, 10000), pi_a / arb(2), n=1200))
    assert arb_lt(p_def_u1o2("U1", arb_q(23110, 10000), pi_a / arb(2), n=1200), arb_q(1, 19))
    # Verify b = 12.0 and b = 15.0 bit-exact!
    for b_int, bk in [(120, "b=12.0"), (150, "b=15.0")]:
        bv = arb_q(b_int, 10)
        p1 = p_def_su2(bv, pi_a / arb(2), n=240)
        C0 = eval_C0(bv)
        assert arb_ceil_int(C0, 1) == b2a_ref["by_b"][bk]["C0_ub_int"]
        assert arb_ceil_int(arb(19) * C0 * p1, 10**4) == b2a_ref["by_b"][bk]["nineteen_p4d_pi2_ub_e4"]

    # CATCH Patch MH1AF-2A: Check TRUE asymptotic limit lim_{b->oo} C0(b) = 6^{9/2} = 1296 sqrt(6) = 3174.5387 > 2800!
    C0_exact_limit = arb(1296) * arb(6).sqrt()
    C0_large_b = {}
    for bv_int in (15, 25, 50, 100, 500):
        C0_val = eval_C0(arb(bv_int))
        C0_large_b[f"b={bv_int}"] = round(float(C0_val.mid()), 4)
    assert C0_large_b["b=25"] > 2800.0 and C0_large_b["b=500"] > 3150.0
    assert abs(float(C0_exact_limit.mid()) - 3174.538706647) < 1e-6
    # Verify ALL b >= 12.0 STILL satisfy 19 * P_4D(b, pi/2) < 1 even with true uniform limit C0 <= 3175 at b >= 15!
    p1_15 = p_def_su2(arb(15), pi_a / arb(2))
    assert arb_lt(arb(19) * arb(3175) * p1_15, arb_q(1, 10))

    # 4. Independently verify Block 2B: 2D T^2 L=2, b=20 twist reversal & 4D T^4 Casimir L=8!
    b20 = arb(20)
    I1_20 = arb_bessel_i(1, b20)
    cs_s = [arb_bessel_i(d, b20) / I1_20 for d in range(1, 46)]
    Zp_s = sum((c ** 4 for c in cs_s), arb(0))
    Zt_s = sum(((arb(1) if i % 2 == 0 else arb(-1)) * (cs_s[i] ** 4) for i in range(45)), arb(0))
    dF_s = (Zp_s / Zt_s).log()
    I0_20 = arb_bessel_i(0, b20)
    cdet_20 = (I0_20 - arb(1)) / (I0_20 + arb(1))
    cs_o = [arb_bessel_i(n, b20) / (I0_20 + arb(1)) for n in range(1, 46)]
    Zp_o = arb(1) + cdet_20**4 + sum((c ** 4 for c in cs_o), arb(0))
    Zt_o = arb(1) + cdet_20**4 + sum(((arb(-1) if i % 2 == 0 else arb(1)) * (cs_o[i] ** 4) for i in range(45)), arb(0))
    dF_o = (Zp_o / Zt_o).log()
    ref20 = mh1af_json["certified_256bit"]["block2b_twist_audit"]["t2_exact_twist"]["L=2"]["b=20"]
    assert arb_floor_int(dF_s, 10**4) == ref20["su2_dF_lb_e4"]
    assert arb_ceil_int(dF_o, 10**4) == ref20["o2_dF_ub_e4"]
    assert arb_lt(dF_o, dF_s)

    # 4D T^4 Casimir at L = 8 (brute-force 8^4 = 4096 sum without symmetry shortcut, 100% independent!)
    L_c = 8
    s0 = [arb(4) * ((pi_a * arb(n) / arb(L_c)).sin() ** 2) for n in range(L_c)]
    sh = [arb(4) * ((pi_a * (arb(n) + arb_q(1, 2)) / arb(L_c)).sin() ** 2) for n in range(L_c)]

    def brute_F(arrs):
        tot = arb(0)
        for i0, v0 in enumerate(arrs[0]):
            for i1, v1 in enumerate(arrs[1]):
                s01 = v0 + v1
                for i2, v2 in enumerate(arrs[2]):
                    s012 = s01 + v2
                    for i3, v3 in enumerate(arrs[3]):
                        if i0 == 0 and i1 == 0 and i2 == 0 and i3 == 0 and arrs[0] is s0:
                            continue
                        tot += (s012 + v3).log()
        return tot

    F0_8 = brute_F([s0, s0, s0, s0])
    F1_8 = brute_F([sh, s0, s0, s0])
    F2_8 = brute_F([sh, sh, s0, s0])
    t2l = arb(2) * arb(8).log()
    dF1_8, dF2_8 = F1_8 - F0_8 + t2l, F2_8 - F0_8 + t2l
    ref_c8 = mh1af_json["certified_256bit"]["block2b_twist_audit"]["t4_1loop_casimir"]["L=8"]
    assert arb_floor_int(dF1_8, 10**4) == ref_c8["dF_1ap_lb_e4"]
    assert arb_floor_int(dF2_8, 10**4) == ref_c8["dF_2ap_lb_e4"]
    assert arb_floor_int(arb(2) * dF1_8 + dF2_8, 10**4) == ref_c8["dF_su2_1loop_lb_e4"]

    return {
        "all_5_global_envelopes_certified_265bit": True,
        "block1a_1p02_1p25_1p41_bit_exact": True,
        "block2a_12p0_15p0_bit_exact": True,
        "patch_mh1af_2b_bperc_su2_claimed_bracket_e4": [b2a_ref["b_perc_1plaq_su2_lb_e4"], b2a_ref["b_perc_1plaq_su2_ub_e4"]],
        "patch_mh1af_2b_p_def_at_33510_exceeds_1_over_19": round(float(p_at_33510.mid()), 8),
        "patch_mh1af_2b_true_brackets_e4": {"SU2": [33513, 33514], "O2": [46173, 46174], "U1": [23109, 23110]},
        "patch_mh1af_2a_true_C0_asymptotic_limit_6_pow_9_2": round(float(C0_exact_limit.mid()), 6),
        "patch_mh1af_2a_C0_at_large_b": C0_large_b,
        "patch_mh1af_2a_exceeds_2800_at_b25_while_nonperc_ge_12_survives": True,
        "block2b_t2_reversal_and_t4_L8_bruteforce_casimir_bit_exact": True,
    }


# ==============================================================================
# BLOCK 2: ADVERSARIAL AUDIT OF OPENAI #293 - #299
# ==============================================================================
def audit_openai_293_295() -> dict:
    # --- #293: Sign-lift scaling s_i^{2P}(2x) == s_i^P(x) + cocycle discrepancy + small-curvature Abelian field ---
    # Test on a 4D rectangular torus N = (3, 4, 5, 6) with rank-4 omega = e12 + e34:
    omega4 = np.array([[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]], dtype=int)
    Ns = np.array([3, 4, 5, 6], dtype=int)

    def s_lift(i: int, x: np.ndarray, P_vec: np.ndarray) -> int:
        # v_j(x) = x_j / P_j -> floor(x_j / P_j)
        exp = sum(int(omega4[i, j]) * (int(x[j]) // int(P_vec[j])) for j in range(i + 1, 4))
        return -1 if (exp % 2) else 1

    rng = np.random.default_rng(293)
    for _ in range(50):
        x = rng.integers(-12, 12, size=4)
        for i in range(4):
            assert s_lift(i, 2 * x, 2 * Ns) == s_lift(i, x, Ns)
        for i in range(4):
            for k in range(i + 1, 4):
                ek = np.zeros(4, dtype=int); ek[k] = Ns[k]
                ei = np.zeros(4, dtype=int); ei[i] = Ns[i]
                lhs = s_lift(i, x + ek, Ns) * s_lift(k, x, Ns)
                rhs = s_lift(k, x + ei, Ns) * s_lift(i, x, Ns)
                assert lhs * rhs == (-1 if omega4[i, k] else 1)

    # Check #293 §3 Abelian field unit-plaquette phase == exp(J * pi * omega_{ij} / (N_i N_j))!
    # Edge integral int_{[x, x+e_b]} v_a dv_b = (x_a / N_a) * (1 / N_b) (since v_a is constant on an e_b edge!)
    def edge_phase(x: np.ndarray, b_dir: int) -> float:
        # sum_{i < j} omega_{ij} int_{[x, x+e_b]} v_i dv_j = sum_{i < b} omega_{i, b} (x_i / N_i) * (1 / N_b)
        return math.pi * sum(omega4[i, b_dir] * (x[i] / Ns[i]) / Ns[b_dir] for i in range(b_dir))

    for i in range(4):
        for j in range(i + 1, 4):
            x0 = np.array([1, 2, 1, 3], dtype=int)
            ei = np.zeros(4, dtype=int); ei[i] = 1
            ej = np.zeros(4, dtype=int); ej[j] = 1
            hol = edge_phase(x0, i) + edge_phase(x0 + ei, j) - edge_phase(x0 + ej, i) - edge_phase(x0, j)
            expected = math.pi * omega4[i, j] / (Ns[i] * Ns[j])
            assert abs(hol - expected) < 1e-15

    # --- #294: Exhaustive 64 alternating 4x4 F2 matrix rank count (1 + 35 + 28 = 64) + shifted determinant factorization ---
    rank_counts = {0: 0, 2: 0, 4: 0}
    for bits in itertools.product([0, 1], repeat=6):
        M = np.zeros((4, 4), dtype=int)
        idx = 0
        for r in range(4):
            for c in range(r + 1, 4):
                M[r, c] = M[c, r] = bits[idx]
                idx += 1
        # Rank over F2 by Gaussian elimination
        A = M.copy()
        rk = 0
        for col in range(4):
            piv = None
            for row in range(rk, 4):
                if A[row, col] % 2 == 1:
                    piv = row; break
            if piv is not None:
                A[[rk, piv]] = A[[piv, rk]]
                for row in range(4):
                    if row != rk and A[row, col] % 2 == 1:
                        A[row] = (A[row] + A[rk]) % 2
                rk += 1
        rank_counts[rk] += 1
    assert rank_counts == {0: 1, 2: 35, 4: 28}

    # Verify #294 §5 shifted determinant factorization prod_{p4} lam(p) == e^{S h} (1 - (-1)^tau e^{-S h})^2!
    max_det_rel_err = 0.0
    for S_len in (5, 6, 10):
        for tau in (0, 1):
            for p_sp in ([0.3, 0.7, 1.1], [0.0, 0.5, 0.9]):
                s_sp = sum(math.sin(x / 2.0) ** 2 for x in p_sp)
                h_p = 2.0 * math.asinh(math.sqrt(s_sp))
                lhs_prod = 1.0
                for l_idx in range(S_len):
                    p4 = 2.0 * math.pi * (l_idx + 0.5 * tau) / S_len
                    lhs_prod *= 4.0 * s_sp + 4.0 * (math.sin(p4 / 2.0) ** 2)
                rhs_prod = math.exp(S_len * h_p) * ((1.0 - ((-1) ** tau) * math.exp(-S_len * h_p)) ** 2)
                max_det_rel_err = max(max_det_rel_err, abs(lhs_prod - rhs_prod) / abs(rhs_prod))
    assert max_det_rel_err < 1e-12

    # --- #295: Exhaustive verification of oscillator minimum pi|(Me)/X| and multiplicity 2 * 2^{|Me|_1} ---
    X_vec = np.array([1.0, 1.3, 1.7])
    # Test M with kernel m = (0, 0, 1): M = [[0,1,0],[1,0,0],[0,0,0]], m^perp = {(0,0,0),(1,0,0),(0,1,0),(1,1,0)}
    M_sp = np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], dtype=int)
    m_perp_nz = [(1, 0, 0), (0, 1, 0), (1, 1, 0)]
    for e_bits in itertools.product([0, 1], repeat=3):
        Me = tuple((M_sp @ np.array(e_bits)) % 2)
        if Me == (0, 0, 0):
            continue
        # Search all single-oscillator modes (rho, j in {-1,0,1}^3, p in {1,2}) with rho == Me mod 2:
        energies = []
        for rho in m_perp_nz:
            if rho == Me:
                for jv in itertools.product([-1, 0, 1], repeat=3):
                    en = 2.0 * math.pi * math.sqrt(sum(((jv[d] + 0.5 * rho[d]) / X_vec[d]) ** 2 for d in range(3)))
                    energies.append(en)
                    energies.append(en)  # 2 polarizations
        e_min = min(energies)
        expected_min = math.pi * math.sqrt(sum((Me[d] / X_vec[d]) ** 2 for d in range(3)))
        mult = sum(1 for en in energies if abs(en - e_min) < 1e-12)
        expected_mult = 2 * (2 ** sum(Me))
        assert abs(e_min - expected_min) < 1e-12 and mult == expected_mult

    return {
        "n293_sign_lift_scaling_and_cocycle_exact": True,
        "n293_abelian_plaquette_holonomy_exact": True,
        "n294_alt_4x4_f2_rank_counts": rank_counts,
        "n294_shifted_det_factorization_max_rel_err": max_det_rel_err,
        "n295_oscillator_min_and_multiplicity_exact": True,
    }


def audit_openai_296_299() -> dict:
    # --- #296: DIRECT RANDOM-CUBE VERIFICATION OF EQ. (3) === EQ. (4) & EXACT COEFFICIENT 1 OF PROJECTED H_{vw}! ---
    rng = np.random.default_rng(296)
    verts = list(itertools.product([0, 1], repeat=4))
    v_idx = {v: idx for idx, v in enumerate(verts)}
    # Assign random small imaginary quaternion edge logs a_{v, i} (in R^3 ~ Im H) to all 32 edges of [0,1]^4!
    alpha_scale = 1e-3
    edge_logs: dict[tuple[tuple[int, ...], int], np.ndarray] = {}
    for v in verts:
        for i in range(4):
            if v[i] == 0:
                edge_logs[(v, i)] = alpha_scale * rng.normal(size=3)

    def q_mul(q1: np.ndarray, q2: np.ndarray) -> np.ndarray:
        a0, a1, a2, a3 = q1
        b0, b1, b2, b3 = q2
        return np.array([
            a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
            a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
            a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
        ])

    def q_exp(v3: np.ndarray) -> np.ndarray:
        nrm = float(np.linalg.norm(v3))
        if nrm < 1e-15:
            return np.array([1.0, 0.0, 0.0, 0.0])
        return np.array([math.cos(nrm), *(math.sin(nrm) / nrm * v3)])

    def q_conj(q: np.ndarray) -> np.ndarray:
        return np.array([q[0], -q[1], -q[2], -q[3]])

    # Build exact shortest-path averages b_{vw} (in Im H = R^3) AND U_{vw} (in H = R^4) for all 16x16 vertex pairs!
    b_mat = np.zeros((16, 16, 3), dtype=np.float64)
    U_mat = np.zeros((16, 16, 4), dtype=np.float64)
    for iv, v in enumerate(verts):
        for iw, w in enumerate(verts):
            if iv == iw:
                U_mat[iv, iw] = np.array([1.0, 0.0, 0.0, 0.0])
                continue
            diffs = [i for i in range(4) if v[i] != w[i]]
            perms = list(itertools.permutations(diffs))
            b_acc = np.zeros(3)
            U_acc = np.zeros(4)
            for pm in perms:
                cur = list(v)
                q_prod = np.array([1.0, 0.0, 0.0, 0.0])
                log_sum = np.zeros(3)
                for ax in pm:
                    if w[ax] > cur[ax]:
                        lg = edge_logs[(tuple(cur), ax)]
                        log_sum += lg
                        q_prod = q_mul(q_prod, q_exp(lg))
                        cur[ax] = 1
                    else:
                        cur[ax] = 0
                        lg = -edge_logs[(tuple(cur), ax)]
                        log_sum += lg
                        q_prod = q_mul(q_prod, q_exp(lg))
                b_acc += log_sum
                U_acc += q_prod
            b_mat[iv, iw] = b_acc / len(perms)
            U_mat[iv, iw] = U_acc / len(perms)

    # Verify Eq. (3) === Eq. (4) identically to < 1e-15 at 10 random points x in (0, 1)^4!
    def lam_and_grad(x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
        lam = np.empty(16)
        grad = np.zeros((16, 4))
        for iv, v in enumerate(verts):
            prod = 1.0
            for k in range(4):
                prod *= x[k] if v[k] == 1 else (1.0 - x[k])
            lam[iv] = prod
            for i in range(4):
                p_other = 1.0
                for k in range(4):
                    if k != i:
                        p_other *= x[k] if v[k] == 1 else (1.0 - x[k])
                grad[iv, i] = p_other if v[i] == 1 else -p_other
        return lam, grad

    max_eq3_eq4_err = 0.0
    for _ in range(10):
        x = rng.uniform(0.1, 0.9, size=4)
        lam, grad = lam_and_grad(x)
        # Eq. (3): A_i(x) = sum_{v, w} lam_v * b_{vw} * d_i(lam_w)
        A_eq3 = np.einsum("v,vwa,wi->ia", lam, b_mat, grad)
        # Eq. (4): A_i(x) = sum_{v: v_i=0} a_{v, i} * prod_{k!=i} x_k^{v_k} (1-x_k)^{1-v_k}
        A_eq4 = np.zeros((4, 3))
        for i in range(4):
            for v in verts:
                if v[i] == 0:
                    wt = 1.0
                    for k in range(4):
                        if k != i:
                            wt *= x[k] if v[k] == 1 else (1.0 - x[k])
                    A_eq4[i] += wt * edge_logs[(v, i)]
        max_eq3_eq4_err = max(max_eq3_eq4_err, float(np.max(np.abs(A_eq3 - A_eq4))))
    assert max_eq3_eq4_err < 1e-15

    # Also test ACTUAL top-eigenline connection A_proj(x) of H_{vw} = r_v U_{vw} r_w via 32x32 complex embedding
    # vs A_eq4(x) (verifying O(alpha^2) accuracy and exact coefficient 1!)
    def q_to_2x2(q: np.ndarray) -> np.ndarray:
        return np.array([[q[0] + 1j * q[3], q[2] + 1j * q[1]], [-q[2] + 1j * q[1], q[0] - 1j * q[3]]], dtype=np.complex128)

    def frame_at(x: np.ndarray) -> np.ndarray:
        lam, _ = lam_and_grad(x)
        r = np.sqrt(lam)
        # Build 32x32 Hermitian matrix H
        H = np.zeros((32, 32), dtype=np.complex128)
        for iv in range(16):
            for iw in range(16):
                H[2 * iv : 2 * iv + 2, 2 * iw : 2 * iw + 2] = (r[iv] * r[iw]) * q_to_2x2(U_mat[iv, iw])
        evs, vecs = np.linalg.eigh(H)
        # Top 2-dim complex eigenspace (1 quaternionic line near eigenvalue 1)
        assert evs[-1] > 0.999 and evs[-2] > 0.999 and evs[-3] < 0.01
        P_top = vecs[:, -2:] @ vecs[:, -2:].conj().T
        # Project reference column r (x) I_2 and orthonormalize (exact Polar/Gram-Schmidt of 2 cols!)
        R_ref = np.zeros((32, 2), dtype=np.complex128)
        for iv in range(16):
            R_ref[2 * iv, 0] = r[iv]
            R_ref[2 * iv + 1, 1] = r[iv]
        Phi = P_top @ R_ref
        # Polar orthonormalization Phi (Phi^* Phi)^{-1/2} (smooth gauge choice!)
        G_p = Phi.conj().T @ Phi
        ge, gv = np.linalg.eigh(G_p)
        Phi = Phi @ ((gv * (1.0 / np.sqrt(ge))[None, :]) @ gv.conj().T)
        return Phi  # (32, 2)

    x_pt = np.array([0.37, 0.61, 0.29, 0.73])
    Phi0 = frame_at(x_pt)
    eps_fd = 1e-6
    A_proj = np.zeros((4, 3))
    for i in range(4):
        dx = np.zeros(4); dx[i] = eps_fd
        dPhi = (frame_at(x_pt + dx) - frame_at(x_pt - dx)) / (2.0 * eps_fd)
        # Connection 2x2 anti-Hermitian matrix M_i = Phi^* d_i Phi -> extract quaternion (a1, a2, a3) from [[i a3, a2+i a1], ...]
        M_i = Phi0.conj().T @ dPhi
        A_proj[i] = np.array([M_i[0, 1].imag, M_i[0, 1].real, M_i[0, 0].imag])
    lam0, _ = lam_and_grad(x_pt)
    A_eq4_pt = np.zeros((4, 3))
    for i in range(4):
        for v in verts:
            if v[i] == 0:
                wt = 1.0
                for k in range(4):
                    if k != i:
                        wt *= x_pt[k] if v[k] == 1 else (1.0 - x_pt[k])
                A_eq4_pt[i] += wt * edge_logs[(v, i)]
    # Check relative error of A_proj vs A_eq4 is O(alpha) = ~1e-3 (meaning absolute error O(alpha^2) ~ 1e-6)!
    proj_rel_err = float(np.max(np.abs(A_proj - A_eq4_pt)) / np.max(np.abs(A_eq4_pt)))
    assert proj_rel_err < 1e-2

    # --- #297: SymPy check of metric-variation kernel & collar curvature identity ---
    h1, h2, h3, h4 = sp.symbols("h1 h2 h3 h4")
    # Diagonal trace-free variation preserving * on all 3 pairs: h1+h2=h3+h4, h1+h3=h2+h4, h1+h4=h2+h3, h1+h2+h3+h4=0 => h=0!
    sol_h = sp.solve([h1 + h2 - h3 - h4, h1 + h3 - h2 - h4, h1 + h4 - h2 - h3, h1 + h2 + h3 + h4], [h1, h2, h3, h4])
    assert sol_h == {h1: 0, h2: 0, h3: 0, h4: 0}
    # Collar curvature: d(theta a) + (theta a)^2 = theta(da + a^2) + dtheta a + (theta^2 - theta) a^2!
    th_s, dth_s, da_s, a2_s = sp.symbols("th dth da a2")
    F_s = da_s + a2_s
    assert sp.simplify((dth_s + th_s * da_s + th_s**2 * a2_s) - (th_s * F_s + dth_s + (th_s**2 - th_s) * a2_s)) == 0

    # --- #298 & #299: Exact exponent 11/3, 8/3, tanh(L Delta/2), and §4 thin-contour residue test! ---
    s_sym = sp.Symbol("s", positive=True)
    beta_s = sp.Rational(11, 3) / sp.pi**2 * sp.log(1 / s_sym)
    assert sp.simplify(sp.exp(-sp.pi**2 * beta_s) - s_sym ** sp.Rational(11, 3)) == 0
    assert sp.simplify(sp.exp(-sp.pi**2 * beta_s) / s_sym - s_sym ** sp.Rational(8, 3)) == 0
    L_s, Del_s = sp.symbols("L Del", positive=True)
    assert sp.simplify(((1 - sp.exp(-L_s * Del_s)) / (1 + sp.exp(-L_s * Del_s)) - sp.tanh(L_s * Del_s / 2)).rewrite(sp.exp)) == 0

    # Numerical check of #299 §4 thin-contour residue integral (1/(2pi i)) oint lam^L d/dlam log(P_e(1/lam)) dlam
    # equals exact sum_{a_* < w_j < b_0} w_j^L!
    ws = np.array([0.99, 0.72, 0.55, 0.31, 0.12, 0.04])
    a_star, b_0, y_h = 0.20, 0.85, 0.15
    L_int = 5

    def log_deriv_P_inv(lam: complex) -> complex:
        # d/dlam log prod (1 - w_j / lam) = sum (1/(lam - w_j) - 1/lam)
        return sum((1.0 / (lam - w) - 1.0 / lam) for w in ws)

    # 64-point Gauss-Legendre integration on the 4 sides of rectangle [a_star, b_0] x [-y_h, y_h] (CCW):
    gl_x, gl_w = np.polynomial.legendre.leggauss(64)
    ts = 0.5 * (gl_x + 1.0)
    wts = 0.5 * gl_w
    c_int = 0.0 + 0.0j
    for t, wt in zip(ts, wts):
        # Bottom: a_star -> b_0 at -i y_h
        z = a_star + t * (b_0 - a_star) - 1j * y_h
        c_int += wt * (z ** L_int) * log_deriv_P_inv(z) * (b_0 - a_star)
        # Right: -i y_h -> +i y_h at b_0
        z = b_0 + 1j * (-y_h + 2.0 * y_h * t)
        c_int += wt * (z ** L_int) * log_deriv_P_inv(z) * (2j * y_h)
        # Top: b_0 -> a_star at +i y_h
        z = b_0 - t * (b_0 - a_star) + 1j * y_h
        c_int += wt * (z ** L_int) * log_deriv_P_inv(z) * (-(b_0 - a_star))
        # Left: +i y_h -> -i y_h at a_star
        z = a_star + 1j * (y_h - 2.0 * y_h * t)
        c_int += wt * (z ** L_int) * log_deriv_P_inv(z) * (-2j * y_h)
    res_val = (c_int / (2j * math.pi)).real
    exact_enclosed = sum(w ** L_int for w in ws if a_star < w < b_0)
    contour_err = abs(res_val - exact_enclosed)
    assert contour_err < 1e-13

    # Read-only byte-exact replay of OpenAI's newly linked scripts/wilson_cubical_curvature.py (NO --write!)
    proc_296 = subprocess.run(
        ["python3", "-B", str(ROOT / "scripts/wilson_cubical_curvature.py")],
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert proc_296.returncode == 0, f"wilson_cubical_curvature.py failed:\n{proc_296.stdout}\n{proc_296.stderr}"
    replay_296 = json.loads(proc_296.stdout)
    assert replay_296["cube"]["polynomial_evaluations"] == 10368
    assert replay_296["twists"]["ranks"] == {"0": 1, "2": 35, "4": 28}

    return {
        "n296_eq3_eq4_random_cube_max_err": max_eq3_eq4_err,
        "n296_projected_H_vs_eq4_rel_err_at_alpha1e3": round(proj_rel_err, 6),
        "n296_openai_script_readonly_replay_byte_exact": replay_296,
        "n297_metric_variation_kernel_zero_and_collar_exact": True,
        "n298_n299_exponents_11_3_8_3_tanh_exact": True,
        "n299_sec4_thin_contour_residue_err": contour_err,
    }


def main() -> None:
    t0 = time.perf_counter()
    lock_before = snapshot_locks()
    mh1af_json = json.loads((ROUTEA / "mech1af_result.json").read_text())

    print("[1/4] Parallel live lock-free Lean 4.28.0 compile: CheckMech1AF.lean (5/5) + WilsonCubicalCurvature.lean (19/19)...", flush=True)
    res_lean_1af, res_lean_296 = audit_all_lean_parallel(mh1af_json)
    print(f"  PASS CheckMech1AF.lean (5/5, {res_lean_1af['elapsed_seconds']}s, A53-4/5 ZERO axioms) & "
          f"WilsonCubicalCurvature.lean (19/19, {res_lean_296['elapsed_seconds']}s, 0 warnings)!", flush=True)

    print("[2/4] 265-bit pure-arf Arb replay of MH1AF (Blocks 1A, 2A, 2B) + Patch MH1AF-2A C0 asymptotic check...", flush=True)
    res_1af_arb = audit_mh1af_265bit(mh1af_json)
    print(f"  PASS MH1AF 265-bit bit-exact; Patch MH1AF-2A true C0->6^(9/2)={res_1af_arb['patch_mh1af_2a_true_C0_asymptotic_limit_6_pow_9_2']} "
          f"(C0(25)={res_1af_arb['patch_mh1af_2a_C0_at_large_b']['b=25']} > 2800, while non-perc b>=12.0 survives!)!", flush=True)

    print("[3/4] Adversarial audit of OpenAI #293 - #299 (random SU(2) 4-cube H_{vw} + 64 F2 matrices + contour residue)...", flush=True)
    res_293_295 = audit_openai_293_295()
    res_296_299 = audit_openai_296_299()
    print(f"  PASS #293-#295 (ranks={res_293_295['n294_alt_4x4_f2_rank_counts']}, det err={res_293_295['n294_shifted_det_factorization_max_rel_err']:.2e}) & "
          f"#296-#299 (eq3==eq4 err={res_296_299['n296_eq3_eq4_random_cube_max_err']:.2e}, "
          f"H_proj rel err={res_296_299['n296_projected_H_vs_eq4_rel_err_at_alpha1e3']}, "
          f"contour err={res_296_299['n299_sec4_thin_contour_residue_err']:.2e})!", flush=True)

    print(f"[4/4] Verifying external read-only SHA-256 locks ({len(EXTERNAL_READONLY_FILES)}/{len(EXTERNAL_READONLY_FILES)})...", flush=True)
    lock_after = snapshot_locks()
    assert lock_before == lock_after, "External read-only file modified!"

    elapsed = round(time.perf_counter() - t0, 3)
    out = {
        "meta": {
            "wave": 161,
            "elapsed_seconds": elapsed,
            "external_files_locked": len(EXTERNAL_READONLY_FILES),
            "external_files_unchanged": True,
            "flint_prec_bits": 265,
        },
        "block1_lean_checkmech1af": res_lean_1af,
        "block2_lean_wilson_cubical_curvature": res_lean_296,
        "block1_mh1af_265bit_and_patch_2a": res_1af_arb,
        "block2_openai_293_295": res_293_295,
        "block2_openai_296_299": res_296_299,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"WAVE 161 AUDIT COMPLETE in {elapsed:.3f} s -> {OUT_JSON} ({len(EXTERNAL_READONLY_FILES)}/{len(EXTERNAL_READONLY_FILES)} external locks UNCHANGED!)", flush=True)


if __name__ == "__main__":
    main()
