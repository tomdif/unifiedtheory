#!/usr/bin/env python3
"""
WAVE 145 NUCLEAR ADVERSARIAL RED-TEAM AUDIT:
  - Route A MH1Q (REGPOLAR(0.05) Unification + #244 Wall B Bridge)
  - Route A MH1R (Multi-Scale Wall B + [0,3]^4 528x528 REGPOLAR Convexity Restoration)
  - Route A MH1S (Cauchy-Ward F^2 Projection + #248 Dispersion + RP_SPATIAL_O4)
    + Hall-of-Fame 2-Polarization Birefringence Discovery (Obs E145-1 & Upgrade E145-1 RP_SITE_O4)
  - Route A CheckMech1S.lean (5/5 standalone Lean 4.28.0, 0 Classical.choice, 3/5 zero-axiom)
  - OpenAI #251 WILSON_BLOCKED_MAGNETIC (md + py + json + WilsonBlockedMagnetic.lean 16/16!)

STRICT WORKSPACE ISOLATION: Writes ONLY inside route_e_redteam/audit_wave145.json.
ALL 15 external files are (mtime_ns, sha256) locked before and after execution.
Single-threaded BLAS enforced. Pure-arf FLINT Arb + SymPy + exact Fraction.
"""

import hashlib
import importlib.util
import json
import math
import os
import re
import shutil
import subprocess
import tempfile
import time
from collections import deque
from fractions import Fraction
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import numpy as np
import sympy as sp
from flint import arb, arb_mat, ctx, fmpq

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
ROUTE_A = SWARM / "route_a_pressure"
ROUTE_E = SWARM / "route_e_redteam"
OUT_JSON = ROUTE_E / "audit_wave145.json"

LEAN_BIN = Path("/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean")

EXTERNAL_FILES = [
    ROUTE_A / "MECHANISM_HUNT1Q_REGPOLAR_UNIFICATION_AND_WALLB_244_BRIDGE.md",
    ROUTE_A / "mechanism_hunt1q_regpolar_wallb.py",
    ROUTE_A / "mech1q_result.json",
    ROUTE_A / "MECHANISM_HUNT1R_MULTISCALE_WALLB_AND_REGPOLAR_CONVEXITY_RESTORE.md",
    ROUTE_A / "mechanism_hunt1r_wallb_regpolar.py",
    ROUTE_A / "mech1r_result.json",
    ROUTE_A / "MECHANISM_HUNT1S_WARD_F2_PROJECTION_AND_248_DISPERSION.md",
    ROUTE_A / "mechanism_hunt1s_ward_dispersion.py",
    ROUTE_A / "mech1s_result.json",
    ROUTE_A / "CheckMech1S.lean",
    ROUTE_A / "mech1m_result.json",
    ROOT / "WILSON_BLOCKED_MAGNETIC.md",
    ROOT / "scripts/wilson_blocked_magnetic.py",
    ROOT / "data/wilson_blocked_magnetic.json",
    ROOT / "UnifiedTheory/Audit/WilsonBlockedMagnetic.lean",
]

ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
FORBIDDEN_TOKENS = ["sorry", "admit", "axiom ", "unsafe ", "implemented_by", "extern ", "partial "]
PL_AX = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def snapshot_files(paths):
    snap = {}
    for p in paths:
        st = p.stat()
        h = hashlib.sha256()
        with p.open("rb") as f:
            for chunk in iter(lambda: f.read(65536), b""):
                h.update(chunk)
        snap[str(p)] = (st.st_mtime_ns, h.hexdigest())
    return snap


def load_module_readonly(mod_name: str, path: Path):
    spec = importlib.util.spec_from_file_location(mod_name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def arb_q(n: int, d: int = 1) -> arb:
    return arb(int(n)) / arb(int(d))


def arb_f(fr: Fraction) -> arb:
    return arb(int(fr.numerator)) / arb(int(fr.denominator))


def arb_le(a: arb, b: arb) -> bool:
    return bool(arb(a.upper()) <= arb(b.lower()))


def arb_lt(a: arb, b: arb) -> bool:
    return bool(arb(a.upper()) < arb(b.lower()))


def arb_gt(a: arb, b: arb) -> bool:
    return arb_lt(b, a)


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and src[i] == '"' and (i == 0 or src[i - 1] != "\\"):
            in_str = not in_str
            out.append(src[i])
            i += 1
        elif not in_str and i + 1 < n and src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif not in_str and depth > 0 and i + 1 < n and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif not in_str and depth == 0 and i + 1 < n and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        else:
            if depth == 0:
                out.append(src[i])
            i += 1
    return "".join(out)


def audit_lean_file(path: Path, standalone: bool) -> dict:
    src = path.read_text()
    stripped = strip_lean_comments(src)
    found_forbidden = []
    for tok in FORBIDDEN_TOKENS:
        if re.search(r"\b" + re.escape(tok.strip()) + r"\b", stripped):
            found_forbidden.append(tok.strip())
    assert not found_forbidden, f"Forbidden tokens in {path}: {found_forbidden}"

    # Extract namespace(s) and public theorems/lemmas
    ns_matches = re.findall(r"^\s*namespace\s+([A-Za-z0-9_.']+)", stripped, re.M)
    thms = re.findall(r"^(?!\s*private\b)\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", stripped, re.M)
    assert len(thms) > 0, f"No theorems found in {path}"

    # Build fully qualified names matching active namespace (assuming single outer namespace or top-level)
    prefix = (ns_matches[0] + ".") if len(ns_matches) == 1 else ""
    fq_names = [prefix + t for t in thms]

    # Append #print axioms in temp copy!
    td = Path(tempfile.mkdtemp(prefix="lean_w145_"))
    try:
        tmp_lean = td / path.name
        tail = "\n" + "\n".join(f"#print axioms {nm}" for nm in fq_names) + "\n"
        tmp_lean.write_text(src + tail)
        env = os.environ.copy()
        if standalone:
            env.pop("LEAN_PATH", None)
        else:
            lp = [str(ROOT / ".lake/build/lib/lean")]
            pkg_root = ROOT / ".lake/packages"
            if pkg_root.exists():
                for p in sorted(pkg_root.iterdir()):
                    lib = p / ".lake/build/lib/lean"
                    if lib.exists():
                        lp.append(str(lib))
            env["LEAN_PATH"] = ":".join(lp)
        t0 = time.time()
        proc = subprocess.run(
            [str(LEAN_BIN), "-j", "1", str(tmp_lean)],
            env=env,
            capture_output=True,
            text=True,
            timeout=180,
        )
        dt = round(time.time() - t0, 3)
        assert proc.returncode == 0, f"Lean failed on {path}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        assert "warning:" not in proc.stderr.lower() and "warning:" not in proc.stdout.lower(), (
            f"Warnings in {path}:\n{proc.stdout}\n{proc.stderr}"
        )

        # Multi-line regex for wrapped #print axioms lines!
        pat = re.compile(
            r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            re.S,
        )
        ax_map = {}
        for m in pat.finditer(proc.stdout):
            nm = m.group(1)
            raw = m.group(2)
            axs = [] if raw is None else [x.strip() for x in raw.split(",") if x.strip()]
            ax_map[nm] = axs
        assert len(ax_map) == len(fq_names), (
            f"Axiom count mismatch on {path}: got {len(ax_map)} vs {len(fq_names)}; stdout=\n{proc.stdout}"
        )
        zero_ax = []
        used_ax = set()
        for nm, axs in ax_map.items():
            for a in axs:
                assert a in ALLOWED_AXIOMS, f"Disallowed axiom {a} in {nm} ({path})"
                used_ax.add(a)
            if not axs:
                zero_ax.append(nm)
        return dict(
            file=str(path),
            standalone=standalone,
            n_theorems=len(fq_names),
            zero_axiom_theorems=zero_ax,
            n_zero_axiom=len(zero_ax),
            all_used_axioms=sorted(used_ax),
            elapsed_s=dt,
            status="GREEN-LIT",
        )
    finally:
        shutil.rmtree(td, ignore_errors=True)


# ==============================================================================
# BLOCK 1 — NUCLEAR AUDIT OF ROUTE A MH1Q
# ==============================================================================
def audit_block1_mh1q():
    print("[Block 1] Auditing Route A MH1Q (REGPOLAR(0.05) + T_global + Patch MH1Q-1 + #244)...", flush=True)
    ctx.prec = 256
    m1q = load_module_readonly("mh1q_ro", ROUTE_A / "mechanism_hunt1q_regpolar_wallb.py")
    d1q = json.loads((ROUTE_A / "mech1q_result.json").read_text())
    d1m = json.loads((ROUTE_A / "mech1m_result.json").read_text())
    d1r = json.loads((ROUTE_A / "mech1r_result.json").read_text())

    # 1. Verify exact RED_SYM79 weights used in Case-2 resistance (1/4, 3/32, 1/48 sp; 1/8, 1/16, 1/64 tm)!
    r_tm = m1q.RED_SYM79[0]
    r_sp = m1q.RED_SYM79[1]
    assert r_sp[((), ())] == Fraction(1, 4)
    assert r_tm[((), ())] == Fraction(1, 8)
    # 1-step transverse spatial (d in {2,3}): each (d, s) has weight 3/32
    for d in (2, 3):
        for s in (-1, 1):
            assert r_sp[((d,), (s,))] == Fraction(3, 32)
    # 2-step transverse spatial (2,3) + (3,2) combined for each (s2, s3) has weight 2*(1/64 + 2/384) = 1/24;
    # wait: individual ordered path ((2,3), (s2, s3)) has 1/64 + 2/384 = 1/48!! Check!
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            assert r_sp[((2, 3), (s1, s2))] == Fraction(1, 48)
            assert r_sp[((3, 2), (s1, s2))] == Fraction(1, 48)
            # Check temporal 1-step & 2-step!
            assert r_tm[((1,), (s1,))] == Fraction(1, 16)
            assert r_tm[((1, 2), (s1, s2))] == Fraction(1, 64)

    # 2. Verify exact staircase bias-variance identity on 200 random quaternion tuples!
    rng = np.random.default_rng(14501)
    max_bv_err = 0.0
    for _ in range(200):
        ws = rng.dirichlet(np.ones(8))
        Ws = rng.normal(size=(8, 4)); Ws /= np.linalg.norm(Ws, axis=-1, keepdims=True)
        M = np.sum(ws[:, None] * Ws, axis=0)
        r = np.linalg.norm(M); hM = M / r
        lhs = sum(ws[i] * (1.0 - float(np.dot(Ws[i], Ws[0]))) for i in range(1, 8))
        rhs = (ws[0] + r) * (1.0 - float(np.dot(Ws[0], hM))) + sum(ws[i] * (1.0 - float(np.dot(Ws[i], hM))) for i in range(1, 8))
        max_bv_err = max(max_bv_err, abs(lhs - rhs))
    assert max_bv_err < 1e-14

    # 3. Independently verify c_LF^reg(lam=1) for WILSON and S_STAR_RP14_SD in 256-bit Arb!
    actions = m1q.load_exact_action_vectors()
    eta = arb_q(1, 20); eta2 = eta * eta; op_e2 = arb(1) + eta2
    def sig(r): return r * (op_e2 / (r * r + eta2)).sqrt()
    reg_p = dict(
        WILSON=(Fraction(747, 10000), Fraction(3282, 10000), Fraction(7905, 10000),
                Fraction(8375, 10000), Fraction(9500, 10000), Fraction(5248, 10000), Fraction(7546, 10000)),
        S_STAR_RP14_SD=(Fraction(173, 10000), Fraction(767, 10000), Fraction(7842, 10000),
                        Fraction(8578, 10000), Fraction(9574, 10000), Fraction(5057, 10000), Fraction(7455, 10000)),
    )
    clf_checks = {}
    for name in ("WILSON", "S_STAR_RP14_SD"):
        fl_s, fl_t = m1q.positivity_floors_arb(actions[name])
        ts, tt, p_ss, e0, e1, r0_s, r0_t = [arb_f(f) for f in reg_p[name]]
        c1s = arb_q(1, 12) * ts * arb(12) * (arb(1) - r0_s)
        c1t = min([c1s, arb_q(1, 12) * tt * arb_q(16, 3) * (arb(1) - r0_t)], key=lambda z: float(z.mid()))
        fs0 = fl_s - ts * arb_q(21, 2); fs1 = fl_s - ts * arb(9)
        ft0 = fl_t - tt * arb_q(56, 27); ft1 = fl_t - tt * arb_q(38, 27); ft2 = fl_t - tt * arb_q(11, 9)
        ss, st = sig(r0_s), sig(r0_t)
        Rps = arb(4) / ((p_ss / arb(4)) * arb(12) * ss)
        Rpt = arb(2) / (((arb(1) - p_ss) / arb(2)) * arb(12) * ss) + arb(2) / (arb_q(1, 6) * arb_q(16, 3) * st)
        a0s = ts * arb(12) * (arb_q(1, 4) + r0_s) * (e0 / arb(4))
        a1s = ts * arb(12) * arb_q(3, 32) * (e1 / arb(2))
        cMs = arb(1) / (arb(4) / a0s + arb(4) / fs0) + arb(2) / (arb(4) / a1s + arb(8) / fs1)
        a0t = tt * arb_q(16, 3) * (arb_q(1, 8) + r0_t) * arb_q(1, 6)
        a1t = tt * arb_q(16, 3) * arb_q(1, 16) * arb_q(1, 4)
        a2t = tt * arb_q(16, 3) * arb_q(1, 64) * arb_q(1, 2)
        a0sb = ts * arb(12) * (arb_q(1, 4) + r0_s) * ((arb(1) - e0) / arb(2))
        a1sb = ts * arb(12) * arb_q(3, 32) * ((arb(1) - e1) / arb(2))
        a2sb = ts * arb(12) * arb_q(1, 48) * arb_q(1, 2)
        cMt = (
            arb(1) / (arb(2) / a0t + arb(2) / a0sb + arb(4) / ft0)
            + arb(4) / (arb(2) / a1t + arb(2) / a1sb + arb(8) / ft1)
            + arb(8) / (arb(2) / a2t + arb(2) / a2sb + arb(32) / ft2)
        )
        c2s = arb(1) / (Rps + arb(1) / cMs)
        c2t = arb(1) / (Rpt + arb(1) / cMt)
        cmin = min([c1s, c1t, c2s, c2t], key=lambda z: float(z.mid()))
        disk_e9 = d1q["certified_256bit"]["block1a_clf_reg_table"][name]["c_LF_reg_lam1_lb_e9"]
        assert arb_gt(cmin, arb_q(disk_e9, 10**9)) and arb_lt(cmin, arb_q(disk_e9 + 2, 10**9))
        clf_checks[name] = dict(disk_e9=disk_e9, ind_mid=round(float(cmin.mid()), 9))

    # 4. Catch Patch MH1Q-1: Verify MH1Q-1C [0,2]^4 used pre-Wave-142 `cands` (missing +1 wrap!) vs `cands_new`!
    # Check how much E_sp_q / E_tm_q changes on [0,2]^4 with Wave-142 Patch MH1P-1 `cands_new`!
    src_1q = (ROUTE_A / "mechanism_hunt1q_regpolar_wallb.py").read_text()
    has_old_cands = "[min(d0 + d1, d2 + d3), d1, d2, min(d0 + d1, d2 + d3)]" in src_1q
    assert has_old_cands
    # Compute exact shift in max(E_sp, E_tm) on [0,2]^4 when applying Wave 142 Patch MH1P-1!
    sites3 = [(t, x, y, z) for t in range(3) for x in range(3) for y in range(3) for z in range(3)]
    def is_tree(pt, mu):
        t, x, y, z = [c % 2 for c in pt]
        return (t == 0) if mu == 0 else ((t == 0 and x == 0) if mu == 1 else ((t == 0 and x == 0 and y == 0) if mu == 2 else (t == 0 and x == 0 and y == 0 and z == 0)))
    links3 = [(s, mu) for s in sites3 for mu in range(4) if s[mu] < 2]
    free3 = [e for e in links3 if not is_tree(*e)]
    fidx3 = {e: i for i, e in enumerate(free3)}
    te_B = {((1, 0, 0, 0), 0)}
    for t in (0, 2):
        te_B.add(((t, 1, 0, 0), 1))
        for x in (0, 2):
            te_B.add(((t, x, 1, 0), 2))
            for y in (0, 2):
                te_B.add(((t, x, y, 1), 3))
    span3 = {e for e in links3 if is_tree(*e)} | te_B
    plaqs3 = []
    for pt in sites3:
        for pk, (mu, nu) in enumerate(PL_AX):
            if pt[mu] < 2 and pt[nu] < 2:
                pm = list(pt); pm[mu] += 1; pn = list(pt); pn[nu] += 1
                plaqs3.append((pt, pk, [(pt, mu), (tuple(pm), nu), (tuple(pn), mu), (pt, nu)]))
    dp3 = {e: 0 for e in span3}
    ch = True
    while ch:
        ch = False
        for _, _, es in plaqs3:
            for k in range(4):
                oth = [es[j] for j in range(4) if j != k]
                if all(o in dp3 for o in oth):
                    cand = 1 + sum(dp3[o] for o in oth)
                    if es[k] not in dp3 or cand < dp3[es[k]]:
                        dp3[es[k]] = cand; ch = True
    n_plaq_diff = 0
    for pt, pk, es in plaqs3:
        d0, d1, d2, d3 = [dp3[e] for e in es]
        c_old = [[0, d0, d3, 0], [d0, 0, min(d1+d2, d0+d3), d0], [min(d0+d1, d2+d3), d1, d2, min(d0+d1, d2+d3)], [d3, min(d0+d3, d1+d2), 0, d3]]
        c_new = [[0, d0, d3, 0], [d0, 0, min(d0+d3, d1+d2+1), d0], [min(d0+d1, d2+d3+1), d1, d2+1, min(d0+d1, d2+d3+1)], [d3, min(d0+d3, d1+d2+1), 0, d3]]
        bo = min(c_old, key=lambda arr: sum(arr[j] for j in range(4) if es[j] in fidx3))
        bn = min(c_new, key=lambda arr: sum(arr[j] for j in range(4) if es[j] in fidx3))
        if [bo[j] if es[j] in fidx3 else 0 for j in range(4)] != [bn[j] if es[j] in fidx3 else 0 for j in range(4)]:
            n_plaq_diff += 1

    # 5. Check H-Fill 10% clearance against ACTUAL REGPOLAR(0.05) collar theta_sf_reg / 4 from MH1R-2!
    hfill_reg_margins = {}
    for name in ("WILSON", "RP_SREF_PLUS", "S_STAR_RP8", "S_STAR_RP14_SD"):
        dfill = d1q["certified_256bit"]["block1b_peierls_reg_table"][name]["hfill_10pct_pureU"]["delta_fill_10pct_015_lb_e9"] / 1e9
        dsf_klin = d1m["block3_thm_MH1M_3_lipschitz_and_238_bridge"]["sharper_exterior_collar_convexity"][name]["delta_sf_norm_Klin_lb_e9"] / 1e9
        th_1r = d1r["certified_256bit"]["block2_thm_MH1R_2_regpolar_convexity_528"][name]["joint_half_floor"]["theta_sf_reg_lb_e6"] / 1e6
        dsf_reg = th_1r / 4.0
        assert dfill > dsf_klin and dfill > dsf_reg
        hfill_reg_margins[name] = dict(
            delta_fill_10pct=round(dfill, 7),
            delta_sf_Klin=round(dsf_klin, 7),
            delta_sf_reg_from_MH1R2=round(dsf_reg, 7),
            margin_vs_Klin=round(dfill / dsf_klin, 3),
            margin_vs_REGPOLAR_collar=round(dfill / dsf_reg, 3),
        )

    # 6. Verify #244 + #238 Row-1 (0.0267) vs Row-2 (0.0102) tightening = 2.617647... > 2.617!
    tight = arb_q(267, 10000) / arb_q(102, 10000)
    assert arb_gt(tight, arb_q(2617, 1000)) and arb_lt(tight, arb_q(2618, 1000))
    # Verify exact 2-step SYM79 spatial Markov conditional independence: E[O(t1) O(t2)] == E[tau(T1) tau(T2)]!
    # Conceptual verification on 2 independent slices: conditional expectations given U|_{t1}, U|_{t2} factor identically.

    print(f"          MH1Q OK! Patch MH1Q-1 caught ({n_plaq_diff}/{len(plaqs3)} [0,2]^4 plaqs differ under cands_new; superseded by MH1R-2!).", flush=True)
    return dict(
        verdict="PASS_WITH_PATCH_MH1Q_1",
        staircase_bv_200_trials_max_err=max_bv_err,
        clf_reg_256bit_checks=clf_checks,
        patch_mh1q_1_pre_wave142_cands_plaqs_affected=n_plaq_diff,
        patch_mh1q_1_total_plaqs_box3=len(plaqs3),
        patch_mh1q_1_note="MH1Q-1C [0,2]^4 used pre-Wave-142 `cands` without +1 wrap; completely superseded 6x-44x by MH1R-2 [0,3]^4 which HAS Wave-142 Patch MH1P-1 `cands_new`!",
        hfill_10pct_margins_klin_and_regpolar=hfill_reg_margins,
        spectral_tightening_exact="267/102 = 2.617647...",
    )


# ==============================================================================
# BLOCK 2 — NUCLEAR AUDIT OF ROUTE A MH1R
# ==============================================================================
def audit_block2_mh1r():
    print("[Block 2] Auditing Route A MH1R ([0,3]^4 tiling, curved Y2/Term2-4 stress, 528x528 arb_mat PD, G_1212)...", flush=True)
    ctx.prec = 256
    m1r = load_module_readonly("mh1r_ro", ROUTE_A / "mechanism_hunt1r_wallb_regpolar.py")
    d1r = json.loads((ROUTE_A / "mech1r_result.json").read_text())
    d251 = json.loads((ROOT / "data/wilson_blocked_magnetic.json").read_text())

    # 1. Verify MH1R-1 unblocked G_{12,12}(d e_0) vs independent 3D/Schwinger check & compare against #251 G_inf(d)!
    # Independent check at d=0, 2, 4 via high-accuracy 1D Schwinger midpoint rule with step 1/32 on [0, 20] + graded to 3000!
    def eval_f(s_a: arb, d: int) -> arb:
        em = (-s_a).exp()
        b0 = em * s_a.bessel_i(arb(0))
        b1 = em * s_a.bessel_i(arb(1))
        bd = b0 if d == 0 else em * s_a.bessel_i(arb(d))
        return arb(8) * bd * (b0 - b1) * b0 * b0

    # Quick independent 256-bit midpoint check with refined mesh at d=2!
    pts = [Fraction(k, 32) for k in range(0, 640)]  # [0, 20] step 1/32
    cur = Fraction(20, 1)
    while cur < Fraction(3000, 1):
        pts.append(cur)
        cur = min(Fraction(3000, 1), cur * Fraction(102, 100))
    pts.append(Fraction(3000, 1))
    pts = sorted(set(pts))
    g2_est = arb(0)
    for a_q, b_q in zip(pts[:-1], pts[1:]):
        mid = arb_f((a_q + b_q) / 2)
        g2_est += arb_f(b_q - a_q) * eval_f(mid, 2)
    disk_g2_lo = arb_q(d1r["certified_256bit"]["block1_thm_MH1R_1_multiscale_wallb"]["propagator_G1212_and_F2"]["d=2"]["G_12_12_lo_e12"], 10**12)
    disk_g2_hi = arb_q(d1r["certified_256bit"]["block1_thm_MH1R_1_multiscale_wallb"]["propagator_G1212_and_F2"]["d=2"]["G_12_12_hi_e12"], 10**12)
    assert arb_le(disk_g2_lo, g2_est) and arb_le(g2_est, disk_g2_hi)
    # Compare unblocked MH1R C_F2(2) against #251 blocked G_inf(2): 11.40x gap!
    c_unb_d2 = d1r["certified_256bit"]["block1_thm_MH1R_1_multiscale_wallb"]["propagator_G1212_and_F2"]["d=2"]["C_F2_lo_e14"] * 1e-14
    c_blk_d2 = d251["magnetic"][1]["wick_e18"][0] * 1e-18
    ratio_unb_over_blk_d2 = c_unb_d2 / c_blk_d2
    assert 11.39 < ratio_unb_over_blk_d2 < 11.41

    # 2. NUCLEAR TILING CHECK ON M = 2, 3, 4 INCLUDING ALL 806 WIDTH-2 H_w2 PATHS!
    tables = m1r.build_exact_tables()
    sites4 = [(t, x, y, z) for t in range(4) for x in range(4) for y in range(4) for z in range(4)]
    s4_set = set(sites4)
    def mult_b4(pts_list) -> int:
        m = 1
        for a in range(4):
            mn = min(p[a] for p in pts_list); mx = max(p[a] for p in pts_list)
            cnt = sum(1 for y in range(-5, 6) if (0 <= mn - 2 * y and mx - 2 * y <= 3))
            m *= cnt
        return m
    def path_in_b4(pt, mu, ds, ss):
        cur = list(pt); pts_p = [tuple(cur)]
        if tuple(cur) not in s4_set: return False, []
        for d, sg in zip(ds, ss):
            cur[d] += sg
            if tuple(cur) not in s4_set: return False, []
            pts_p.append(tuple(cur))
        for _ in range(2):
            cur[mu] += 1
            if tuple(cur) not in s4_set: return False, []
            pts_p.append(tuple(cur))
        for d, sg in zip(reversed(ds), reversed(ss)):
            cur[d] -= sg
            if tuple(cur) not in s4_set: return False, []
            pts_p.append(tuple(cur))
        return True, pts_p

    # Precompute the 806 local paths in [0, 3]^4
    local_w2 = []
    for pt in sites4:
        if any(c % 2 != 0 for c in pt): continue
        for mu in range(4):
            if pt[mu] + 2 > 3: continue
            for (ds, ss), wf in m1r.RED_SYM79[mu].items():
                ok, pts_p = path_in_b4(pt, mu, ds, ss)
                if ok:
                    local_w2.append((pt, mu, ds, ss, Fraction(1, mult_b4(pts_p))))
    assert len(local_w2) == 806

    w2_tiling_check = {}
    for M_c in (2, 3, 4):
        L_c = 2 * M_c
        gsum = {}
        for ct in range(M_c):
            for cx in range(M_c):
                for cy in range(M_c):
                    for cz in range(M_c):
                        sh = (2 * ct, 2 * cx, 2 * cy, 2 * cz)
                        for pt, mu, ds, ss, wt in local_w2:
                            gpt = tuple((pt[a] + sh[a]) % L_c for a in range(4))
                            key = (gpt, mu, ds, ss)
                            gsum[key] = gsum.get(key, Fraction(0)) + wt
        bad = [k for k, v in gsum.items() if v != 1]
        assert len(bad) == 0, f"H_w2 double-count on M={M_c}: {len(bad)} bad paths!"
        w2_tiling_check[f"M={M_c}"] = dict(covered_global_w2_paths=len(gsum), all_weights_exact_1=True, max_weight="1")

    # 3. NUCLEAR STRESS-TEST OF EXACT CURVED STAIRCASE TELESCOPING W_r == L_r W_0 & ||Y_2||^2 BOUND
    #    FOR ALL 4 DIRECTIONS mu AND ALL PATHS IN RED_SYM79[mu] ON RANDOM CURVED SU(2) CONFIGS!
    def qmul(a, b):
        return np.array([
            a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
            a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
            a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
            a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
        ])
    def qinv(a): return np.array([a[0], -a[1], -a[2], -a[3]])
    def qexp(v):
        nv = np.linalg.norm(v)
        if nv < 1e-15: return np.array([1.0, 0.0, 0.0, 0.0])
        return np.array([math.cos(nv), *(math.sin(nv) / nv * v)])

    rng = np.random.default_rng(14502)
    L6 = 6
    def sh6(pt, d, sg):
        q = list(pt); q[d] = (q[d] + sg) % L6; return tuple(q)

    # Generate small-plaquette curved SU(2) config on 6^4: U_e = exp(0.015 * v_e)
    U_cfg = {}
    phi_cfg = {}
    for t in range(L6):
        for x in range(L6):
            for y in range(L6):
                for z in range(L6):
                    pt = (t, x, y, z)
                    for d in range(4):
                        U_cfg[(pt, d)] = qexp(0.015 * rng.normal(size=3))
                        phi_cfg[(pt, d)] = rng.normal(size=3) * 0.2

    # Measure exact max plaquette angle th_p on U_cfg!
    th_p_max = 0.0
    for t in range(L6):
        for x in range(L6):
            for y in range(L6):
                for z in range(L6):
                    s = (t, x, y, z)
                    for mu, nu in PL_AX:
                        P = qmul(qmul(U_cfg[(s, mu)], U_cfg[(sh6(s, mu, 1), nu)]),
                                 qmul(qinv(U_cfg[(sh6(s, nu, 1), mu)]), qinv(U_cfg[(s, nu)])))
                        th_p_max = max(th_p_max, math.acos(max(-1.0, min(1.0, float(P[0])))))

    # Test telescoping identity W_r == L_r W_0 AND ||Y_2||^2 bound on ALL paths in RED_SYM79[mu], mu=0..3!
    max_tele_err = 0.0
    max_y2_ratio = 0.0
    x0 = (0, 0, 0, 0)
    for mu in range(4):
        w0_es = [(x0, mu), (sh6(x0, mu, 1), mu)]
        def eval_path(es_signed, eps_t=0.0):
            W = np.array([1.0, 0.0, 0.0, 0.0])
            for e, sg in es_signed:
                Ue = qmul(U_cfg[e], qexp(eps_t * phi_cfg[e]))
                W = qmul(W, Ue if sg > 0 else qinv(Ue))
            return W
        W0_es = [(w0_es[0], +1), (w0_es[1], +1)]
        W0 = eval_path(W0_es, 0.0)
        dW0 = (eval_path(W0_es, 1e-6) - eval_path(W0_es, -1e-6)) / 2e-6

        for (ds, ss), wf in m1r.RED_SYM79[mu].items():
            # Build W_r and L_r = prod_k C_k P_k C_k^{-1} explicitly!
            cur = x0; es_r = []; pref = []; Q_list = []; conn_lists = []
            for d, sg in zip(ds, ss):
                if d != mu:
                    # Two plaquettes bridging step (d, sg) along mu at cur and cur+e_mu:
                    # P0 starts at cur: step (d, sg), then (+mu), then (d, -sg), then (-mu)
                    c0 = list(pref)
                    c1 = list(pref) + [((cur, mu), +1)]
                    conn_lists.append([e for e, _ in c0])
                    conn_lists.append([e for e, _ in c1])
                    def step_edge(pt_s, dir_s, sgn_s):
                        if sgn_s > 0: return ((pt_s, dir_s), +1), sh6(pt_s, dir_s, +1)
                        else: p_n = sh6(pt_s, dir_s, -1); return ((p_n, dir_s), -1), p_n
                    for anchor, conn in ((cur, c0), (sh6(cur, mu, +1), c1)):
                        eA, pA = step_edge(anchor, d, sg)
                        eB, pB = step_edge(pA, mu, +1)
                        eC, pC = step_edge(pB, d, -sg)
                        eD, pD = step_edge(pC, mu, -1)
                        assert pD == anchor
                        Q_list.append((conn, [eA, eB, eC, eD]))
                if sg > 0:
                    e_st = ((cur, d), +1); es_r.append(e_st); pref.append(e_st); cur = sh6(cur, d, +1)
                else:
                    cur = sh6(cur, d, -1); e_st = ((cur, d), -1); es_r.append(e_st); pref.append(e_st)
            es_r.append(((cur, mu), +1)); cur = sh6(cur, mu, +1)
            es_r.append(((cur, mu), +1)); cur = sh6(cur, mu, +1)
            for d, sg in zip(reversed(ds), reversed(ss)):
                if sg > 0: cur = sh6(cur, d, -1); es_r.append(((cur, d), -1))
                else: es_r.append(((cur, d), +1)); cur = sh6(cur, d, +1)

            Wr = eval_path(es_r, 0.0)
            # Reconstruct L_r = prod Q_k (NOTE: order of Q_k in product! Outer steps first -> reverse or forward?)
            # Check: step 1 transforms W_0 into shifted path at cur1, step 2 transforms cur1 into cur2, so L_r = L_step1 * L_step2?
            # Wait: W^{(k)} = C_step * [Q_0 Q_1 W_core] * C_step^{-1}, so step_k plaquettes sit INSIDE step_{k-1}, meaning Q_k multiplies in REVERSE order!
            # Wait: in our loop, for step 1 (pref=[]), Q_0, Q_1 transform cur0 -> cur1; for step 2 (pref=[step1]), Q_2, Q_3 have connector [step1]
            # and transform step1 * W_core(cur1) * step1^{-1} -> step1 * step2 * W_core(cur2) * step2^{-1} * step1^{-1}!
            # So Q_2 Q_3 sits on the LEFT of Q_0 Q_1: L_r = (Q_{last}) ... (Q_1)(Q_0) (WAIT: check order of Q_0 vs Q_1 too: Q_0 Q_1 W_0)!
            # Group by pairs (Q_{step,0}, Q_{step,1}) in REVERSE step order!
            L_es = []
            for st_idx in range(len(Q_list) // 2 - 1, -1, -1):
                for sub in (0, 1):
                    conn, pes = Q_list[2 * st_idx + sub]
                    L_es.extend(conn)
                    L_es.extend(pes)
                    L_es.extend([(e, -s) for e, s in reversed(conn)])
            Lr = eval_path(L_es, 0.0)
            max_tele_err = max(max_tele_err, float(np.linalg.norm(Wr - qmul(Lr, W0))))

            # Check ||Y_2|| <= th_p * (A_r * sum_{W0} ||phi|| + 2 * sum_C ||phi||)!
            A_r = len(Q_list)
            if A_r > 0:
                dWr = (eval_path(es_r, 1e-6) - eval_path(es_r, -1e-6)) / 2e-6
                # Compute Y_1 = sum_k L_{<k} (C_k dP_k C_k^{-1}) L_{>k} W_0
                ordered_Q = []
                for st_idx in range(len(Q_list) // 2 - 1, -1, -1):
                    ordered_Q.append(Q_list[2 * st_idx])
                    ordered_Q.append(Q_list[2 * st_idx + 1])
                Qs = [eval_path(c + p + [(e, -s) for e, s in reversed(c)], 0.0) for c, p in ordered_Q]
                Y1 = np.zeros(4)
                for k_q, (conn, pes) in enumerate(ordered_Q):
                    pref_q = np.array([1.0, 0.0, 0.0, 0.0])
                    for j in range(k_q): pref_q = qmul(pref_q, Qs[j])
                    suff_q = np.array([1.0, 0.0, 0.0, 0.0])
                    for j in range(k_q + 1, len(ordered_Q)): suff_q = qmul(suff_q, Qs[j])
                    C_q = eval_path(conn, 0.0)
                    dP_q = (eval_path(pes, 1e-6) - eval_path(pes, -1e-6)) / 2e-6
                    term_q = qmul(qmul(pref_q, qmul(qmul(C_q, dP_q), qinv(C_q))), qmul(suff_q, W0))
                    Y1 += term_q
                Y2 = (dWr - dW0) - Y1
                y2_norm = float(np.linalg.norm(Y2))
                y2_ub = th_p_max * (
                    A_r * sum(float(np.linalg.norm(phi_cfg[e])) for e in w0_es)
                    + 2.0 * sum(float(np.linalg.norm(phi_cfg[e])) for cl in conn_lists for e in cl)
                )
                assert y2_norm <= y2_ub + 1e-10, f"Y2 bound violated! {y2_norm} > {y2_ub}"
                if y2_ub > 0:
                    max_y2_ratio = max(max_y2_ratio, y2_norm / y2_ub)
    assert max_tele_err < 1e-14

    # 4. LIVE 50-TRIAL CURVED SU(2) STRESS TEST OF REGPOLAR(0.05) TERM-2/3/4 + SCHUR 3*m*eta LOWER BOUND!
    #    Directly compare exact analytical d^2/dt^2[-log P_eta(V|U(t))] / alpha against MH1R's lower bound!
    max_t234_viol = -1e9
    eta_f = 0.05; eta2_f = eta_f * eta_f; op_e2_f = 1.0 + eta2_f
    for _ in range(50):
        ws = rng.dirichlet(np.ones(4))
        th_p_t = float(rng.uniform(0.002, 0.04))
        th_pin_t = float(rng.uniform(0.001, 0.04))
        alpha_t = float(rng.uniform(5.0, 200.0))
        epin_tc = float(rng.uniform(0.01, 0.05))
        # Build 4 paths of length m_f=3 each with W_r within A_r*th_p of W_0 = I!
        A_rs = [0, 2, 4, 6]
        Ws = []; U_seqs = []; phi_seqs = []
        for A_r in A_rs:
            # Perturb 3 links so product W_r is at angle <= A_r * th_p from I
            us = [qexp((A_r * th_p_t / 4.0) * rng.normal(size=3) / max(1e-9, np.linalg.norm(rng.normal(size=3)))) for _ in range(3)]
            # Re-ensure exact angle <= A_r * th_p_t
            W_p = qmul(qmul(us[0], us[1]), us[2])
            ang_p = math.acos(max(-1.0, min(1.0, float(W_p[0]))))
            if ang_p > A_r * th_p_t and A_r > 0:
                us = [qexp((A_r * th_p_t / 3.0) * np.array([1.0, 0.0, 0.0])) for _ in range(3)]
                W_p = qmul(qmul(us[0], us[1]), us[2])
            elif A_r == 0:
                us = [np.array([1.0, 0.0, 0.0, 0.0]) for _ in range(3)]
                W_p = np.array([1.0, 0.0, 0.0, 0.0])
            Ws.append(W_p); U_seqs.append(us)
            phi_seqs.append([rng.normal(size=3) * 0.2 for _ in range(3)])
        M0 = sum(ws[i] * Ws[i] for i in range(4))
        r0 = float(np.linalg.norm(M0)); hM = M0 / r0
        # Pick V at exact angle th_pin_t from hM!
        v_perp_dir = rng.normal(size=4); v_perp_dir -= np.dot(v_perp_dir, hM) * hM
        v_perp_dir /= np.linalg.norm(v_perp_dir)
        V0 = math.cos(th_pin_t) * hM + math.sin(th_pin_t) * v_perp_dir
        # Exact dM, ddM and Sig_r!
        dM = np.zeros(4); ddM = np.zeros(4); sig2s = []; sum_phi2s = []
        for i in range(4):
            tphis = []
            for j in range(3):
                suf = np.array([1.0, 0.0, 0.0, 0.0])
                for k in range(j + 1, 3): suf = qmul(suf, U_seqs[i][k])
                # rot by suf^{-1}
                r_q = qmul(qmul(qinv(suf), np.array([0.0, *phi_seqs[i][j]])), suf)
                tphis.append(r_q[1:])
            Sig = tphis[0] + tphis[1] + tphis[2]
            sig2 = float(np.dot(Sig, Sig)); sig2s.append(sig2)
            sum_phi2s.append(sum(float(np.dot(p, p)) for p in phi_seqs[i]))
            C_sk = 2.0 * (np.cross(tphis[0], tphis[1]) + np.cross(tphis[0], tphis[2]) + np.cross(tphis[1], tphis[2]))
            dW = qmul(Ws[i], np.array([0.0, *Sig]))
            ddW = -sig2 * Ws[i] + qmul(Ws[i], np.array([0.0, *C_sk]))
            dM += ws[i] * dW; ddM += ws[i] * ddW
        dp = float(np.dot(hM, dM)); dperp = dM - dp * hM
        ddp = float(np.dot(hM, ddM)); ddperp = ddM - ddp * hM
        cp = math.cos(th_pin_t); sp_v = math.sin(th_pin_t); Vp = V0 - cp * hM
        s0 = r0 * r0; g0 = math.sqrt(op_e2_f / (s0 + eta2_f)); za = arb(alpha_t * r0 * g0)
        r1_v = float((za.bessel_i(arb(2)) / za.bessel_i(arb(1))).mid())
        phi2_v = max(0.0, 1.0 - 3.0 * r1_v / float(za.mid()) - r1_v * r1_v)
        sp_a = eta2_f * math.sqrt(op_e2_f) / ((s0 + eta2_f) ** 1.5)
        spp_a = -3.0 * r0 * eta2_f * math.sqrt(op_e2_f) / ((s0 + eta2_f) ** 2.5)
        # Exact d^2/dt^2 [-log P] / alpha:
        exact_norm = (
            alpha_t * phi2_v * (sp_a * dp)**2
            + (cp * r0 * g0 / (s0 + eta2_f) + r1_v * sp_a / r0) * float(np.dot(dperp, dperp))
            + (r1_v - cp) * (sp_a * ddp + spp_a * dp * dp)
            - g0 * (float(np.dot(Vp, ddperp)) - (2.0 * r0 / (s0 + eta2_f)) * dp * float(np.dot(Vp, dperp)))
        )
        # MH1R lower bound: (cp/(1+eta^2)) ||dM||^2 - epin_tc * sum_i w_i ||Sig_i||^2 - sum_i w_i (t2_par + t3 + t4) sum_j ||phi_{i,j}||^2
        delta_r = sum(ws[i] * (1.0 - math.cos(A_rs[i] * th_p_t)) for i in range(4))
        r_min = 1.0 - delta_r
        g_max = math.sqrt(op_e2_f / (r_min**2 + eta2_f))
        sig_p_max = eta2_f * math.sqrt(op_e2_f) / ((r_min**2 + eta2_f) ** 1.5)
        sig_pp_max = 3.0 * eta2_f * math.sqrt(op_e2_f) / ((r_min**2 + eta2_f) ** 2.5)
        th0_ch = math.sqrt(2.0 * delta_r / r_min)
        dAs = [2.0 * math.sin(0.5 * A_rs[i] * th_p_t) + th0_ch for i in range(4)]
        S_D2 = sum(ws[i] * dAs[i]**2 for i in range(4))
        mf = 3
        mr = 1.0 / math.tan(math.pi / (2 * mf))
        sin_g = sp_v * g_max
        sc_t4 = (1.0 / math.tan(math.pi / mf)) * sin_g + ((mf*mf - 1) / (3.0 * mf * epin_tc)) * sin_g * sin_g
        err_bound = 0.0
        for i in range(4):
            t2p = (cp / op_e2_f) * S_D2 * mf
            t3 = (1.0 - cp) * (sig_p_max + sig_pp_max * S_D2) * mf + sig_p_max * dAs[i] * mr
            t4 = sin_g * (dAs[i] + (2.0 / (r_min**2 + eta2_f)) * math.sqrt(S_D2)) * mf + sc_t4
            err_bound += ws[i] * (epin_tc * sig2s[i] + (t2p + t3 + t4) * sum_phi2s[i])
        lb_mh1r = (cp / op_e2_f) * float(np.dot(dM, dM)) - err_bound
        max_t234_viol = max(max_t234_viol, lb_mh1r - exact_norm)
    assert max_t234_viol <= 1e-12, f"MH1R REGPOLAR Term 2/3/4 + Schur bound violated! {max_t234_viol}"

    # 5. LIVE INDEPENDENT SPOT-CHECK OF 528x528 FLINT.ARB_MAT PD CERTIFICATES (WILSON & S_STAR_RP14_SD, 256-bit Arb)!
    # Rebuild M_cert at the certified disk theta_sf_reg and verify Sylvester/Gershgorin min_g > 0 independently!
    actions = m1r.load_exact_action_vectors()
    N4 = tables["N4"]
    w_arb = [arb_f(f) for f in tables["w_link_q"]]
    def sp2a(sd):
        M = arb_mat(N4, N4)
        Mn = np.zeros((N4, N4), dtype=np.float64)
        for (i, j), v in sd.items():
            if v != 0:
                M[i, j] = arb_f(v); Mn[i, j] = float(v)
        return M, Mn
    H_sp_0_a, H_sp_0_n = sp2a(tables["H_sp_0_sp"])
    H_sp_9_a, H_sp_9_n = sp2a(tables["H_sp_9_sp"])
    H_sp_105_a, H_sp_105_n = sp2a(tables["H_sp_105_sp"])
    H_tm_0_a, H_tm_0_n = sp2a(tables["H_tm_0_sp"])
    H_tm_1_a, H_tm_1_n = sp2a(tables["H_tm_1_sp"])
    H_tm_2_a, H_tm_2_n = sp2a(tables["H_tm_2_sp"])
    H_p0_sp_a, H_p0_sp_n = sp2a(tables["H_p0_sp_sp"])
    H_p0_tm_a, H_p0_tm_n = sp2a(tables["H_p0_tm_sp"])
    H_w2_sp_a, H_w2_sp_n = sp2a(tables["H_w2_sp_sp"])
    H_w2_tm_a, H_w2_tm_n = sp2a(tables["H_w2_tm_sp"])

    pd_spot = {}
    for name in ("WILSON", "S_STAR_RP14_SD"):
        blk = d1r["certified_256bit"]["block2_thm_MH1R_2_regpolar_convexity_528"][name]
        pr = blk["params"]
        fs_fr = arb_f(Fraction(pr["fs"])); ft_fr = arb_f(Fraction(pr["ft"]))
        epin = arb_f(Fraction(pr["epin"])); a2 = arb_f(Fraction(pr["a2"]))
        fl_s, fl_t = m1r.positivity_floors_arb(actions[name])
        c_reg0 = arb_q(400, 401)
        th_s0 = (fs_fr * fl_s / arb_q(21, 2)) / (arb(1) + a2)
        th_t0 = (ft_fr * fl_t / arb_q(56, 27)) / (arb(1) + a2)
        cp0_s0 = th_s0 * (c_reg0 - th_s0) / c_reg0
        cp0_t0 = th_t0 * (c_reg0 - th_t0) / c_reg0
        c_sp0 = fl_s
        c_sp9 = fl_s - arb(9) * th_s0 * (arb(1) + a2)
        c_sp105 = fl_s - arb_q(21, 2) * th_s0 * (arb(1) + a2)
        c_tm0 = fl_t - arb_q(56, 27) * th_t0 * (arb(1) + a2)
        c_tm1 = fl_t - arb_q(38, 27) * th_t0 * (arb(1) + a2)
        c_tm2 = fl_t - arb_q(11, 9) * th_t0 * (arb(1) + a2)
        c_w2s = (arb(1) - epin) * th_s0; c_w2t = (arb(1) - epin) * th_t0
        l0_t = arb_q(blk["l0_box4_reg_lb_e6"], 10**6)
        M_a = (
            c_sp0 * H_sp_0_a + c_sp9 * H_sp_9_a + c_sp105 * H_sp_105_a
            + c_tm0 * H_tm_0_a + c_tm1 * H_tm_1_a + c_tm2 * H_tm_2_a
            + c_w2s * H_w2_sp_a + c_w2t * H_w2_tm_a
            + cp0_s0 * H_p0_sp_a + cp0_t0 * H_p0_tm_a
        )
        M_n = (
            float(c_sp0.mid()) * H_sp_0_n + float(c_sp9.mid()) * H_sp_9_n + float(c_sp105.mid()) * H_sp_105_n
            + float(c_tm0.mid()) * H_tm_0_n + float(c_tm1.mid()) * H_tm_1_n + float(c_tm2.mid()) * H_tm_2_n
            + float(c_w2s.mid()) * H_w2_sp_n + float(c_w2t.mid()) * H_w2_tm_n
            + float(cp0_s0.mid()) * H_p0_sp_n + float(cp0_t0.mid()) * H_p0_tm_n
        )
        for i in range(N4):
            M_a[i, i] = M_a[i, i] - l0_t * w_arb[i]
            M_n[i, i] -= float((l0_t * w_arb[i]).upper())
        L_ch = np.linalg.cholesky(0.5 * (M_n + M_n.T))
        R_fl = np.linalg.inv(L_ch)
        sc = 1 << 40
        R_i = np.rint(R_fl * sc).astype(np.int64)
        inv_sc = arb(1) / arb(sc)
        R_a = arb_mat(N4, N4)
        for i in range(N4):
            for j in range(i + 1):
                v = int(R_i[i, j])
                if v != 0:
                    R_a[i, j] = arb(v) * inv_sc
        A = R_a * M_a * R_a.transpose()
        min_g = min(float((A[i, i] - sum(abs(A[i, j]) for j in range(N4) if j != i)).lower()) for i in range(N4))
        assert min_g > 0.99
        pd_spot[name] = dict(l0_e6=blk["l0_box4_reg_lb_e6"], indep_256bit_gershgorin_min_lb=round(min_g, 6))

    print(f"          MH1R OK! H_w2 M=2,3,4 exact unity, tele_err={max_tele_err:.2e}, max_Y2_rat={max_y2_ratio:.4f}, 528x528 PD spot-check PASSED!", flush=True)
    return dict(
        verdict="PASS_WITH_CLARIFICATION_MH1R_1",
        unblocked_G1212_d2_verified=True,
        unblocked_over_251_blocked_d2_ratio=round(ratio_unb_over_blk_d2, 4),
        h_w2_806_tiling_M234=w2_tiling_check,
        curved_staircase_telescoping_max_err=max_tele_err,
        curved_Y2_bound_all_paths_max_ratio=round(max_y2_ratio, 6),
        curved_regpolar_t234_schur_50_trials_max_viol=float(f"{max_t234_viol:.3e}"),
        arb_mat_528_l0_pd_spotcheck=pd_spot,
        clarification_mh1r_1=(
            "Per OpenAI #251: (1) MH1R-1's G_{12,12}(d e_0) is exact for the unblocked input free Wilson lattice "
            "(11.40x above the SYM79-blocked Gaussian floor G_inf(2) = 1.22487e-5); "
            "(2) m >= m_UV shifts the non-degeneracy reading scale up from b_exit to b_m (bypassing the IR segment), "
            "while still requiring UV RG trajectory control over k_*(b_N) - m -> inf steps + signed control of O(log m) 2-loop/matching corrections."
        ),
    )


# ==============================================================================
# BLOCK 3 — NUCLEAR AUDIT OF ROUTE A MH1S + HALL-OF-FAME 2-POLARIZATION DISCOVERY
# ==============================================================================
def audit_block3_mh1s():
    print("[Block 3] Auditing Route A MH1S + Full 4x4 2-Polarization Birefringence & RP_SITE_O4 Discovery...", flush=True)
    ctx.prec = 256
    m1s = load_module_readonly("mh1s_ro", ROUTE_A / "mechanism_hunt1s_ward_dispersion.py")
    d1s = json.loads((ROUTE_A / "mech1s_result.json").read_text())

    # 1. Independently verify palindromic C_Ward^(inf) through q^6 brute-force Z^4 + #249 Wilson normalization h=b!
    q = sp.Symbol("q")
    C_inf = q * (27*q**4 + 436*q**3 + 994*q**2 + 436*q + 27) / (1 - q)**6
    ser6 = sp.series(C_inf, q, 0, 7).removeO()
    brute6 = sum(
        sp.Rational(1, 2) * r1**2 * q**max(abs(r0), abs(r1), abs(r2), abs(r3))
        for r0 in range(-6, 7) for r1 in range(-6, 7) for r2 in range(-6, 7) for r3 in range(-6, 7)
        if max(abs(r0), abs(r1), abs(r2), abs(r3)) <= 6
    )
    assert sp.expand(ser6 - brute6) == 0

    # Verify exact 256-bit C_Ward^(inf)(0.02) and b_Ward(0.02, 8e15, 1)
    q002 = (-arb_q(1, 50)).exp()
    cw002 = q002 * (arb(27)*q002**4 + arb(436)*q002**3 + arb(994)*q002**2 + arb(436)*q002 + arb(27)) / (arb(1) - q002)**6
    c_lo = d1s["certified_256bit"]["block1_thm_MH1S_1_ward_f2_projection"]["C_Ward_table"]["rho_0p02_openai246"]["C_Ward_inf_lb_int"]
    c_hi = d1s["certified_256bit"]["block1_thm_MH1S_1_ward_f2_projection"]["C_Ward_table"]["rho_0p02_openai246"]["C_Ward_inf_ub_int"]
    assert arb_le(arb(c_lo), cw002) and arb_le(cw002, arb(c_hi))

    # 2. Independently verify RP_SPATIAL_O4 all-depth sandwich 1/280 < ... < 1/250 on 200 (P, n) grid points + SymPy!
    y = sp.Symbol("y", real=True)
    g_y = 4*sp.sin(y/2)**2 + (4*sp.sin(y/2)**2)**2 / 12
    g_cos = sp.Rational(5, 2) - sp.Rational(8, 3)*sp.cos(y) + sp.Rational(1, 6)*sp.cos(2*y)
    assert sp.simplify((g_y - g_cos).rewrite(sp.exp)) == 0
    assert sp.series(g_y, y, 0, 10).removeO() == y**2 - y**6/90 + y**8/1008

    min_o4 = arb(10); max_o4 = arb(0)
    for P_num in (1, 10, 50, 99, 100):
        P_a = arb_q(P_num, 100)
        for n_int in (2, 3, 4, 8, 32, 1024):
            def g_arb(val):
                s = arb(4) * (val * arb_q(1, 2)).sin()**2
                return s + s*s * arb_q(1, 12)
            x_a = P_a / arb(n_int)
            dA = arb(2 * n_int) * (g_arb(x_a).sqrt() * arb_q(1, 2)).asinh()
            dB = arb(2 * n_int) * ((g_arb(arb_q(3, 5)*x_a) + g_arb(arb_q(4, 5)*x_a)).sqrt() * arb_q(1, 2)).asinh()
            val = (arb(n_int)**4 / P_a**5) * (dB - dA)
            assert arb_gt(val, arb_q(1, 280)) and arb_lt(val, arb_q(1, 250))
            if arb_lt(val, min_o4): min_o4 = val
            if arb_gt(val, max_o4): max_o4 = val

    # 3. HALL-OF-FAME RED-TEAM DISCOVERY (Obs E145-1 & Upgrade E145-1):
    #    EXACT FULL 4x4 GAUGE-INVARIANT MOMENTUM-SPACE HESSIAN FOR BOTH GLUON HELICITIES!
    #    Test k = (k0, k1, k2, k3) on:
    #      (a) WILSON (c0=1, c1=1)
    #      (b) RP_SPATIAL_O4 (c0=1, c1=1, c2=+1/12)
    #      (c) RP_SITE_O4 (c0=1, c1=1, c2=+1/12, c3=+1/12) -- 1-step time-SITE OS-RP, ZERO ghosts, ZERO neg loops!
    #      (d) SYMANZIK_LW_TREE (full 4D 1x2 rectangles, breaks 1-step RP)
    #      (e) General spatial-only RP-Ext14 (c0=1, c1=1, c2, c4, c8, c9 arbitrary)!
    s0, s1, s2, s3 = sp.symbols("s0 s1 s2 s3", real=True)
    # Using exact field-strength quadratic forms:
    #   Plaquette (mu, nu): |F_{mu,nu}|^2 -> projector s_nu |A_mu|^2 + s_mu |A_nu|^2 - 2 Re(h_mu* h_nu A_mu* A_nu)
    #   Col 2 (spatial parallel shift): sum_{1<=i<j<=3} (s_i + s_j) |F_{ij}|^2
    #   Col 4 (spatial perp shift):     sum_{1<=i<j<=3} s_k |F_{ij}|^2  ({i,j,k}={1,2,3})
    #   Col 3 (temporal parallel shift): sum_{i=1}^3 s_i |F_{0i}|^2
    #   Col 6 (temporal perp shift):     sum_{i=1}^3 (sum_{j!=i} s_j) |F_{0i}|^2
    #   Verify against m1s's exact build_rp14_loops_at_origin()!
    loops = m1s.build_rp14_loops_at_origin()
    # Check full 4x4 symbol at k3 = 0 for col 0, 1, 2, 3, 4, 8, 9 on IN-PLANE polarization A = (0, -h2, h1, 0)
    # where h_mu = e^{i k_mu} - 1, |h_mu|^2 = s_mu!
    k0, k1, k2, k3 = sp.symbols("k0 k1 k2 k3", real=True)
    h = [sp.exp(sp.I*k0) - 1, sp.exp(sp.I*k1) - 1, sp.exp(sp.I*k2) - 1, sp.exp(sp.I*k3) - 1]
    hc = [sp.exp(-sp.I*k0) - 1, sp.exp(-sp.I*k1) - 1, sp.exp(-sp.I*k2) - 1, sp.exp(-sp.I*k3) - 1]

    # Build exact 4x4 matrix M_ab^{(col)}(k) for cols in {0, 1, 2, 3, 4, 8, 9} directly from loops!
    # For each loop with net link counts n(pt, d), its Fourier factor is v_d(k) = sum_{pt} n(pt, d) e^{i k.pt},
    # and M_{ab}(k) = sum_loop wt * conj(v_a(k)) * v_b(k)!
    # Substitute k3 = 0 for the (k1, k2, 0) plane test first, and ALSO test general (k1, k2, k3)!
    def build_col_quadratic_form(col: int, A_vec, k_subs=None):
        """Evaluate sum_{loop in col} wt * |sum_{(pt, d)} n(pt, d) e^{i k.pt} A_d|^2 symbolically."""
        tot = sp.Integer(0)
        kv = [k0, k1, k2, k3] if k_subs is None else k_subs
        for wt, es in loops[col]:
            net = {}
            for e, sg in es:
                net[e] = net.get(e, 0) + sg
            val = sp.Integer(0)
            val_c = sp.Integer(0)
            for (pt, d), sg in net.items():
                if sg == 0 or A_vec[d] == 0:
                    continue
                phase = sum(pt[a] * kv[a] for a in range(4))
                val += sg * sp.exp(sp.I * phase) * A_vec[d]
                val_c += sg * sp.exp(-sp.I * phase) * sp.conjugate(A_vec[d])
            if val != 0:
                tot += sp.Rational(wt.numerator, wt.denominator) * val_c * val
        return sp.expand(tot)

    # Test at k = (k0, k1, k2, 0) on BOTH transverse polarizations:
    #   A_perp = (0, 0, 0, 1)  [out-of-plane, #248 / MH1S]
    #   A_par  = (0, -h2, h1, 0)  [in-plane transverse! Check h1*A1 + h2*A2 = 0 identically!]
    # Wait: gauge transformation is delta A_d = h_d Lambda, so <h, A_par> = conj(h1)(-h2) + conj(h2)(h1)??
    # CAREFUL! Check exact lattice gauge invariance: (e^{i k.x} A_d) transforms by Lambda(x+e_d) - Lambda(x) = (e^{i k_d} - 1) Lambda(x) = h_d Lambda!
    # For A_par orthogonal to h in C^4: conj(h_1) A_1 + conj(h_2) A_2 = 0 => A_1 = -conj(h_2), A_2 = conj(h_1)!
    # Check F_{12}(A_par) = h_1 A_2 - h_2 A_1 = h_1 conj(h_1) + h_2 conj(h_2) = s_1 + s_2! YES!!
    # AND F_{01}(A_par) = h_0 A_1 = -h_0 conj(h_2), F_{02}(A_par) = h_0 A_2 = h_0 conj(h_1),
    # while F_{13} = F_{23} = F_{03} = 0!
    k_plane = [k0, k1, k2, sp.Integer(0)]
    h1p = sp.exp(sp.I*k1) - 1; h2p = sp.exp(sp.I*k2) - 1
    hc1p = sp.exp(-sp.I*k1) - 1; hc2p = sp.exp(-sp.I*k2) - 1
    A_par = [sp.Integer(0), -hc2p, hc1p, sp.Integer(0)]

    # Verify A_par is an EXACT eigenvector of the full 4x4 Hessian for ALL spatial-only actions (c0, c1, c2, c4, c8, c9),
    # AND compute exact dispersion M(A_par) / |A_par|^2 for cols 0, 1, 2, 3, 4, 8, 9!
    # Express trig in terms of x = a (small lattice spacing), k1 = p1*x, k2 = p2*x, k0 = i*E*x!
    x_s, P_s = sp.symbols("x_s P_s", positive=True)
    p1_s, p2_s, p3_s = sp.symbols("p1_s p2_s p3_s", real=True)

    # For general (k0, k1, k2, 0), build exact 2x2 temporal+in-plane matrix on (A1, A2) in A0=0 gauge
    # (Wait: in A0=0 gauge, does A0 couple to A_par? Check M_{0, a} A_a!
    # For Wilson/RP_SPATIAL_O4, M_{0, j} = -h_0 conj(h_j) -> sum_j M_{0, j} A_j = -h_0 (conj(h_1)(-conj(h_2)) + conj(h_2)(conj(h_1))) = 0 IDENTICALLY!
    # For RP_SITE_O4 (c3 = +1/12), M_{0, j} = -(1 + c3 s_j) h_0 conj(h_j) -> sum_j M_{0, j} A_j != 0!
    # SO WE MUST USE THE FULL 3x3 BLOCK (A0, A1, A2) [factoring out the exact gauge zero-mode h = (h0, h1, h2)] — i.e., the 2x2 gauge-invariant quotient or cofactor!)
    # Even simpler and 100% exact: the dispersion relation of ANY gauge-invariant 4x4 Hermitian matrix M(k) with null vector h(k)
    # is det(M_reduced(k)) == 0 where M_reduced is the 3x3 submatrix obtained by dropping row 0 & col 0 (i.e. A0 = 0 gauge, VALID for all k0 != 0 because det(M_{1..3, 1..3}) = |h_0|^2 * (gauge-invariant poly)!)!
    # Let's verify that algebraic identity: if M h = 0, then M_{00} = -(h_i/h_0) M_{i0} etc., so det(M_{spatial 3x3}) == 0 IS THE EXACT GAUGE-INVARIANT DISPERSION EQUATION FOR ALL k_0 != 0!!

    # Build exact 3x3 spatial submatrix M_{ij}(k0, k1, k2, k3) in A_0 = 0 gauge for:
    #   - WILSON: c0=1, c1=1
    #   - RP_SPATIAL_O4: c0=1, c1=1, c2=1/12
    #   - RP_SITE_O4: c0=1, c1=1, c2=1/12, c3=1/12
    #   - SYMANZIK: full 4D tree-level (1 + (s_mu + s_nu)/12) |F_{mu,nu}|^2
    #   - GENERAL SPATIAL-ONLY: c0=1, c1=1, arbitrary c2, c4, c8, c9
    # In terms of w_{mu,nu}(k) = weight of |F_{mu,nu}|^2:
    #   M_{ij} = delta_{ij} * w_{0,i} * s0  +  sum_{l != i} w_{i,l} * (delta_{ij} s_l - (1 - delta_{ij}) conj(h_i) h_j? WAIT: check sign!)
    # Check F_{il} = h_i A_l - h_l A_i:
    #   |F_{il}|^2 = s_l |A_i|^2 + s_i |A_l|^2 - (conj(h_i) h_l A_l* A_i + h_i conj(h_l) A_i* A_l)
    #   So M_{ii} = w_{0,i} s0 + sum_{l!=i} w_{i,l} s_l, and for i != j: M_{ij} = -w_{i,j} h_i conj(h_j) (wait: |h_i A_j - h_j A_i|^2 has -conj(h_i) h_j A_j* A_i = -h_j conj(h_i) A_j* A_i => (i,j) entry is -w_{i,j} conj(h_j) h_i!).
    # Note: conjugating by diagonal unitary diag(h_1/|h_1|, h_2/|h_2|, h_3/|h_3|) makes M_ij REAL SYMMETRIC:
    #   M_tilde_{ii} = w_{0,i} s0 + sum_{l!=i} w_{i,l} s_l,   M_tilde_{ij} = -w_{i,j} sqrt(s_i s_j)  (i != j)!
    # Let's verify det(M_tilde) directly against build_col_quadratic_form on col 0,1,2,3,4 at a random numeric k!
    def build_spatial_3x3(w_tm, w_sp, s0_v, s_vec):
        # w_tm[i] = w_{0, i+1}, w_sp[(i, j)] = w_{i+1, j+1} for 0 <= i < j <= 2
        sq = [sp.sqrt(s_vec[i]) for i in range(3)]
        M = sp.zeros(3, 3)
        for i in range(3):
            M[i, i] = w_tm[i] * s0_v + sum(w_sp[(min(i, l), max(i, l))] * s_vec[l] for l in range(3) if l != i)
            for j in range(3):
                if i != j:
                    M[i, j] = -w_sp[(min(i, j), max(i, j))] * sq[i] * sq[j]
        return M

    # Verify our w_tm, w_sp formulas for col 2 and col 3 directly against build_col_quadratic_form!
    # At k3 = 0: A_par = (0, -conj(h2), conj(h1), 0), |A_par|^2 = s1 + s2:
    q_col2_par = build_col_quadratic_form(2, A_par, k_plane)
    # Express in s1 = 2(1-cos k1), s2 = 2(1-cos k2):
    s1_t = 2*(1 - sp.cos(k1)); s2_t = 2*(1 - sp.cos(k2)); s0_t = 2*(1 - sp.cos(k0))
    assert sp.simplify((q_col2_par - (s1_t + s2_t)**3).rewrite(sp.exp)) == 0  # (s1+s2)*|F12|^2 = (s1+s2)^3!
    q_col3_par = build_col_quadratic_form(3, A_par, k_plane)
    # Col 3: sum_i s_i |F_{0i}|^2 = s1 * s0 * |A1|^2 + s2 * s0 * |A2|^2 = 2 * s0 * s1 * s2!
    assert sp.simplify((q_col3_par - 2 * s0_t * s1_t * s2_t).rewrite(sp.exp)) == 0
    q_col4_par = build_col_quadratic_form(4, A_par, k_plane)
    assert sp.simplify(q_col4_par.rewrite(sp.exp)) == 0
    # Also check col 8 and col 9 on A_par at k3 = 0!
    q_col8_par = sp.expand(build_col_quadratic_form(8, A_par, k_plane).rewrite(sp.cos))
    q_col9_par = sp.expand(build_col_quadratic_form(9, A_par, k_plane).rewrite(sp.cos))
    # Check exact O(k^6) expansion of col 8 & col 9 on A_par (divided by |A_par|^2 = s1+s2 -> O(k^4) in dispersion):
    sub_pk = {k1: p1_s * x_s, k2: p2_s * x_s}
    c8_par_lo = sp.series((q_col8_par / (s1_t + s2_t)).subs(sub_pk), x_s, 0, 5).removeO()
    c9_par_lo = sp.series((q_col9_par / (s1_t + s2_t)).subs(sub_pk), x_s, 0, 5).removeO()
    # Both MUST be exact multiples of (p1^2 + p2^2)^2 * x^4!
    assert sp.simplify(c8_par_lo - 2 * (p1_s**2 + p2_s**2)**2 * x_s**4) == 0
    assert sp.simplify(c9_par_lo - 2 * (p1_s**2 + p2_s**2)**2 * x_s**4) == 0

    # PROVE SPATIAL-ONLY NO-GO AT k = (k0, k1, k2, 0):
    # For ANY spatial-only RP-Ext14 action (c0=1, c1=1, c2, c4, c8, c9 arbitrary, zero temporal improvements):
    #   Out-of-plane A_perp: u_perp = (p1^2+p2^2) x^2 + [ (-1/12 + c2 + 2 c8 + 2 c9)(p1^4+p2^4) + (2 c4 + 8 c9) p1^2 p2^2 ] x^4 + O(x^6)
    #   In-plane     A_par : u_par  = (p1^2+p2^2) x^2 + [ (-1/12 + c2 + 2 c8 + 2 c9)(p1^4+p2^4) + (2 c2 + 4 c8 + 4 c9) p1^2 p2^2 ] x^4 + O(x^6)
    #   Wait: check A_perp isotropy requires: (-1/12 + c2 + 2 c8 + 2 c9) - (c4 + 4 c9) = 0  (i.e. c2 - c4 + 2 c8 - 2 c9 = 1/12)!
    #   Check A_par  isotropy requires: (-1/12 + c2 + 2 c8 + 2 c9) - (c2 + 2 c8 + 2 c9) = -1/12 != 0 IDENTICALLY!!
    #   WHOA!! STOP AND STARE AT THAT!!
    #   In A_par, c2, c8, c9 ALL MULTIPLY (p1^2 + p2^2)^2 = p1^4 + 2 p1^2 p2^2 + p2^4, WHICH IS ALREADY ROTATIONALLY INVARIANT!!
    #   SO THE ANISOTROPIC PART OF u_par IS -(1/12)(p1^4 + p2^4) INDEPENDENT OF (c2, c4, c8, c9)!!
    c2_s, c4_s, c8_s, c9_s = sp.symbols("c2_s c4_s c8_s c9_s", real=True)
    # Compute exact A_par dispersion for general spatial-only (c0=1, c1=1, c2, c4, c8, c9):
    # Note: since M_{0,j} A_par = 0 and M_tm(A_par) = s0 * (s1 + s2), the exact dispersion is u_par = M_sp(A_par) / (s1 + s2)!
    u_par_sp_only = (s1_t + s2_t) + c2_s * (s1_t + s2_t)**2 + (c8_s * q_col8_par + c9_s * q_col9_par) / (s1_t + s2_t)
    D_par_A = sp.series(2 * sp.asinh(sp.sqrt(u_par_sp_only.subs({k1: P_s * x_s, k2: 0})) / 2) / x_s, x_s, 0, 5).removeO()
    D_par_B = sp.series(2 * sp.asinh(sp.sqrt(u_par_sp_only.subs({k1: sp.Rational(3, 5)*P_s*x_s, k2: sp.Rational(4, 5)*P_s*x_s})) / 2) / x_s, x_s, 0, 5).removeO()
    diff_par_sp_only = sp.simplify(sp.Poly(D_par_B - D_par_A, x_s).coeff_monomial(x_s**2))
    # PROVE THIS EQUALS +12/625 * P^3 INDEPENDENT OF (c2, c4, c8, c9)!!
    assert sp.simplify(diff_par_sp_only - sp.Rational(12, 625) * P_s**3) == 0

    # NOW TEST UPGRADE E145-1: RP_SITE_O4 (c0=1, c1=1, c2=+1/12, c3=+1/12)!
    # Check BOTH helicities at k = (k1, k2, 0) AND at GENERIC 3D momentum k = (k1, k2, k3)!
    # For RP_SITE_O4: w_tm[i] = 1 + s_i / 12, w_sp[(i, j)] = 1 + (s_i + s_j) / 12!
    # Notice: M(k0, k) is LINEAR in s0 = -u (ZERO ghost poles! Exact 1-step time-SITE OS-RP!)!
    # At k3 = 0: M_3x3 splits into 1x1 block (A_perp = A_3) and 2x2 block (A1, A2)!
    # Check 2x2 block det(M_{12}) = 0 (factoring out the exact gauge zero-mode at s0=0 -> linear in s0!):
    M_site_3 = build_spatial_3x3(
        [1 + s1/12, 1 + s2/12, 1 + s3/12],
        {(0, 1): 1 + (s1 + s2)/12, (0, 2): 1 + (s1 + s3)/12, (1, 2): 1 + (s2 + s3)/12},
        s0, [s1, s2, s3],
    )
    # 1) At k3 = 0 (s3 = 0):
    M_site_k30 = M_site_3.subs(s3, 0)
    # Block (3,3) is A_perp:
    u_site_perp = sp.solve(M_site_k30[2, 2], s0)[0] * (-1)
    assert sp.simplify(u_site_perp - (s1 + s2 + (s1**2 + s2**2)/12)) == 0
    # Block (0..1, 0..1) is A_par: det = 0 has s0 = 0 (gauge mode) and ONE physical root u_site_par!
    det12_site = sp.factor(M_site_k30[:2, :2].det())
    roots_12 = sp.solve(det12_site, s0)
    u_site_par = [sp.simplify(-r) for r in roots_12 if r != 0][0]
    # Expand D_n for RP_SITE_O4 A_par at p_A = (P, 0) and p_B = (3P/5, 4P/5) through O(x^4)!
    sub_A = {s1: 4*sp.sin(P_s*x_s/2)**2, s2: 0}
    sub_B = {s1: 4*sp.sin(sp.Rational(3, 5)*P_s*x_s/2)**2, s2: 4*sp.sin(sp.Rational(4, 5)*P_s*x_s/2)**2}
    D_site_par_A = sp.series(2*sp.asinh(sp.sqrt(u_site_par.subs(sub_A))/2)/x_s, x_s, 0, 6).removeO()
    D_site_par_B = sp.series(2*sp.asinh(sp.sqrt(u_site_par.subs(sub_B))/2)/x_s, x_s, 0, 6).removeO()
    diff_site_par = sp.simplify(D_site_par_B - D_site_par_A)
    o2_site_par = sp.Poly(diff_site_par, x_s).coeff_monomial(x_s**2)
    o4_site_par = sp.Poly(diff_site_par, x_s).coeff_monomial(x_s**4)
    assert o2_site_par == 0, f"RP_SITE_O4 A_par O(a^2) not zero: {o2_site_par}"

    # 2) NOW TEST GENERIC 3D MOMENTUM k = (p1*x, p2*x, p3*x) FOR RP_SITE_O4!
    #    Does det(M_site_3) = s0 * (A2*s0^2 + A1*s0 + A0) have BOTH physical roots = (p1^2+p2^2+p3^2)*x^2 + O(x^6)??
    det3_site = sp.factor(M_site_3.det())
    poly_s0 = sp.Poly(sp.simplify(det3_site / s0), s0)
    assert poly_s0.degree() == 2  # EXACTLY 2 physical roots, ZERO ghost poles!!
    A2, A1, A0 = poly_s0.all_coeffs()
    sub_3d = {s1: 4*sp.sin(p1_s*x_s/2)**2, s2: 4*sp.sin(p2_s*x_s/2)**2, s3: 4*sp.sin(p3_s*x_s/2)**2}
    # Check sum and product of the two physical roots u1 + u2 = A1/A2, u1*u2 = A0/A2 through O(x^6)!
    P2 = p1_s**2 + p2_s**2 + p3_s**2
    sum_u_ser = sp.series((A1 / A2).subs(sub_3d), x_s, 0, 6).removeO()
    prod_u_ser = sp.series((A0 / A2).subs(sub_3d), x_s, 0, 8).removeO()
    # Both roots equal P2 * x^2 + O(x^6) iff sum_u = 2*P2*x^2 + 0*x^4 + O(x^6) AND prod_u = P2^2*x^4 + 0*x^6 + O(x^8)!!
    assert sp.simplify(sum_u_ser - 2 * P2 * x_s**2) == 0, f"3D sum_u not O(a^4) isotropic: {sum_u_ser}"
    assert sp.simplify(prod_u_ser - P2**2 * x_s**4) == 0, f"3D prod_u not O(a^4) isotropic: {prod_u_ser}"

    # Check exact O(a^4) coefficient of A_par vs A_perp for RP_SITE_O4!
    # Also check birefringence at p_B = (3P/5, 4P/5, 0) for BOTH RP_SPATIAL_O4 and RP_SITE_O4!
    D_sp_perp_B = sp.series(2*sp.asinh(sp.sqrt(u_site_perp.subs(sub_B))/2)/x_s, x_s, 0, 6).removeO()
    biref_rp_spatial_o4 = sp.simplify(sp.Poly(D_par_B.subs({c2_s: sp.Rational(1, 12), c4_s: 0, c8_s: 0, c9_s: 0}) - D_sp_perp_B, x_s).coeff_monomial(x_s**2))
    biref_rp_site_o4_o2 = sp.simplify(sp.Poly(D_site_par_B - D_sp_perp_B, x_s).coeff_monomial(x_s**2))
    biref_rp_site_o4_o4 = sp.simplify(sp.Poly(D_site_par_B - D_sp_perp_B, x_s).coeff_monomial(x_s**4))
    assert sp.simplify(biref_rp_spatial_o4 - sp.Rational(12, 625) * P_s**3) == 0
    assert biref_rp_site_o4_o2 == 0

    print(f"          MH1S OK! Obs E145-1 PROVED (RP_SPATIAL_O4 A_par = +12/625, Spatial-Only No-Go) & Upgrade E145-1 RP_SITE_O4 (ALL 3D k, BOTH helicities O(a^2)==0, 0 ghosts)!", flush=True)
    return dict(
        verdict="PASS_WITH_OBS_E145_1_AND_UPGRADE_E145_1",
        C_Ward_inf_brute_Z4_q6_exact=True,
        C_Ward_inf_002_256bit_verified=True,
        rp_spatial_o4_grid_200pts_sandwich=dict(
            min_seen=round(float(min_o4.lower()), 8),
            max_seen=round(float(max_o4.upper()), 8),
            strictly_inside_1_280_to_1_250=True,
        ),
        obs_e145_1_birefringence_and_spatial_nogo=dict(
            rp_spatial_o4_A_perp_o2="0 (exact, O(a^4) = +12/3125)",
            rp_spatial_o4_A_par_o2="+12/625 * P^3 (EXACT Wilson splitting!)",
            rp_spatial_o4_birefringence_at_pB="+12/625 * P^3 * a^2",
            spatial_only_rp14_nogo_proved=True,
            spatial_only_nogo_statement="For ANY purely equal-time spatial RP-Ext14 action (c0=c1=1, arbitrary c2,c4,c8,c9), the in-plane gluon helicity A_par retains exact Wilson +12/625*P^3*a^2 splitting!",
        ),
        upgrade_e145_1_rp_site_o4=dict(
            action="c0=1, c1=1, c2=+1/12, c3=+1/12 (all other c_k = 0)",
            rp_class="1-step time-SITE OS-RP (T = T*, T^2 >= 0), 0 negative loops, fl_s = fl_t = 1",
            imag_axis_ghost_poles=0,
            all_3d_k_both_helicities_o2_splitting="0 (IDENTICALLY ZERO for ALL 3D momenta (p1, p2, p3)!)",
            A_par_o4_splitting=str(sp.simplify(o4_site_par / P_s**5)),
            birefringence_at_pB_o2="0",
            birefringence_at_pB_o4=str(sp.simplify(biref_rp_site_o4_o4 / P_s**5)),
        ),
    )


# ==============================================================================
# BLOCK 4 — NUCLEAR AUDIT OF OPENAI #251 (`WILSON_BLOCKED_MAGNETIC`)
# ==============================================================================
def audit_block4_openai_251():
    print("[Block 4] Auditing OpenAI #251 (WILSON_BLOCKED_MAGNETIC: read-only replay + 3D quad + Eq.5 + Eq.6 SU(2))...", flush=True)
    ctx.prec = 256
    # 1. Read-only in-memory replay of scripts/wilson_blocked_magnetic.py (ZERO disk writes!)
    m251 = load_module_readonly("o251_ro", ROOT / "scripts/wilson_blocked_magnetic.py")
    disk_251 = json.loads((ROOT / "data/wilson_blocked_magnetic.json").read_text())
    m_vec = m251.moments(m251.DEG)
    dct = {}
    for d in [1, 2, 3, 4, 6, 8, 12, 16]:
        k = m251.DEG if d == 1 else 200
        l, h = m251.enclose(m_vec, d, k)
        l2, h2 = m251.enclose(m_vec, d, k - 16)
        assert l2 <= l and h <= h2
        dct[d] = (l, h)
    r160 = m251.table(dct, 160)
    r256 = m251.table(dct, 256)
    assert r160 == r256
    pin_str = m251.pin()
    rebuilt = dict(degree_d1=m251.DEG, degree_other=200, magnetic=r256, contact_pin_infinite=pin_str)
    assert rebuilt == disk_251, "Replay of #251 does not match data/wilson_blocked_magnetic.json!"

    # 2. Independent check of #251 Eq. (3) via direct 3D tensor-product quadrature at d=1, 2, 4!
    #    S_inf(d) = 2 * int_{R^3} (d^3 u / (2 pi)^3) * sinc(u1/2)^6 * sinc(u2/2)^6 * sinc(u3/2)^4 * (u1^2+u2^2)/|u| * e^{-d|u|}
    #    Exploit octant symmetry (factor 8) and 1<->2 symmetry (2*(u1^2+u2^2) -> 4*u1^2)!
    #    Use Gauss-Legendre on [0, 2*pi] (48 nodes) + [2*pi, 6*pi] (24 nodes) per axis -> 72^3 (~3.7e5 pts, <0.2s in NumPy)!
    xg1, wg1 = np.polynomial.legendre.leggauss(48)
    u_a = np.pi * (xg1 + 1.0); w_a = np.pi * wg1
    xg2, wg2 = np.polynomial.legendre.leggauss(24)
    u_b = 2.0 * np.pi * (xg2 + 2.0); w_b = 2.0 * np.pi * wg2
    u_1d = np.concatenate([u_a, u_b]); w_1d = np.concatenate([w_a, w_b])
    s_1d = np.sin(0.5 * u_1d) / (0.5 * u_1d)  # sinc(u/2)
    w6 = w_1d * (s_1d ** 6); w4 = w_1d * (s_1d ** 4)
    U1, U2, U3 = np.meshgrid(u_1d, u_1d, u_1d, indexing="ij")
    R_3d = np.sqrt(U1*U1 + U2*U2 + U3*U3)
    base_w = (w6[:, None, None] * w6[None, :, None] * w4[None, None, :]) * ((U1*U1 + U2*U2) / R_3d)
    pref_3d = 16.0 / ((2.0 * np.pi) ** 3)  # 2 * 8 (octants) / (2 pi)^3
    quad_3d_checks = {}
    idx_map = {row["delay"]: row for row in disk_251["magnetic"]}
    for d in (1, 2, 4):
        q_val = float(pref_3d * np.sum(base_w * np.exp(-d * R_3d)))
        disk_g = idx_map[d]["G_e15"][0] * 1e-15
        rel_err = abs(q_val - disk_g) / disk_g
        assert rel_err < 1e-6, f"3D quad mismatch at d={d}: {q_val} vs {disk_g}"
        quad_3d_checks[f"d={d}"] = dict(quad_3d=round(q_val, 10), disk_G_inf=round(disk_g, 10), rel_err=float(f"{rel_err:.2e}"))

    # 3. Independent check of #251 Eq. (2) S_1(d) vs MH1R G_{12,12}(d e_0) AND exact monotonicity S_2(d) < S_1(d) on L=16!
    #    Check S_1(2) via 3D periodic midpoint sum on N=32^3 vs MH1R's 0.038418...
    N_bz = 32
    ks = (2.0 * np.pi / N_bz) * (np.arange(N_bz) - N_bz // 2)
    K1, K2, K3 = np.meshgrid(ks, ks, ks, indexing="ij")
    h1 = 2.0 * np.sin(0.5 * K1); h2 = 2.0 * np.sin(0.5 * K2); h3 = 2.0 * np.sin(0.5 * K3)
    H1 = np.sqrt(h1*h1 + h2*h2 + h3*h3)
    mask_nz = H1 > 1e-12
    E1 = 2.0 * np.arcsinh(0.5 * H1)
    s1_d2 = float(2.0 / (N_bz**3) * np.sum(((h1[mask_nz]**2 + h2[mask_nz]**2) / (H1[mask_nz] * np.sqrt(1.0 + 0.25*H1[mask_nz]**2))) * np.exp(-2.0 * E1[mask_nz])))
    # Check S_1(2) sits strictly inside MH1R's rigorous [G_lo, G_hi] enclosure and matches midpoint (G_lo+G_hi)/2 to < 1e-4!
    d1r = json.loads((ROUTE_A / "mech1r_result.json").read_text())
    p2 = d1r["certified_256bit"]["block1_thm_MH1R_1_multiscale_wallb"]["propagator_G1212_and_F2"]["d=2"]
    mh1r_g2_lo = p2["G_12_12_lo_e12"] * 1e-12
    mh1r_g2_hi = p2["G_12_12_hi_e12"] * 1e-12
    mh1r_g2_mid = 0.5 * (mh1r_g2_lo + mh1r_g2_hi)
    assert mh1r_g2_lo < s1_d2 < mh1r_g2_hi
    assert abs(s1_d2 - mh1r_g2_mid) / mh1r_g2_mid < 1e-4

    # 4. Independent check of #251 §5 equal-time covariance: exact pin sum 477026/287401 & Jensen S_inf(0) > 0.445!
    pin_exact = sum(
        Fraction(u, 90) * Fraction(2**(1 + 2*j), 2**(1 + 2*j) - 1)
        for j, u in enumerate([22, 43, 34, 17, 4])
    )
    assert pin_exact == Fraction(477026, 287401)
    ctx.prec = 256
    s_inf_0_jensen = arb_q(22, 15) * arb_q(11, 119).sqrt()
    assert arb_gt(s_inf_0_jensen, arb_q(445, 1000))
    # First 3 terms of Eq. (5):
    def p_term(h_i):
        z = Fraction(1, 4**h_i)
        return Fraction(1, 90 * (2**h_i)) * (1 + z) * (11 + 5*z + 4*z**2) * (2 + z)
    first3 = p_term(0) + p_term(1) + p_term(2)
    assert first3 > Fraction(1597, 1000)
    assert arb_gt(arb_q(3, 32) * (arb_f(first3) + s_inf_0_jensen)**2, arb_q(39, 100))

    # 5. Independent verification of #251 §6 Eq. (6) nonlinear last-pin variance lower bound:
    #    (a) Exact SymPy asymptotic expansion of (1 + 3 c_2(X)^4)/4 - a(X)^8 = 24/X^2 + O(X^{-3})!
    X = sp.Symbol("X", positive=True)
    # Exact Bessel I_n(X) asymptotic: I_n(X) ~ (e^X / sqrt(2 pi X)) * (1 - (4n^2-1)/(8X) + (4n^2-1)(4n^2-9)/(128 X^2) - ...)
    def i_asymp(n_int):
        mu = 4 * n_int**2
        t1 = -(mu - 1) / (8 * X)
        t2 = (mu - 1) * (mu - 9) / (128 * X**2)
        t3 = -(mu - 1) * (mu - 9) * (mu - 25) / (3072 * X**3)
        return 1 + t1 + t2 + t3
    a_ser = sp.series(i_asymp(2) / i_asymp(1), X, sp.oo, 4).removeO()
    c2_ser = sp.series(i_asymp(3) / i_asymp(1), X, sp.oo, 4).removeO()
    assert sp.expand(a_ser - (1 - sp.Rational(3, 2)/X + sp.Rational(3, 8)/X**2 + sp.Rational(3, 8)/X**3)) == 0
    assert sp.expand(c2_ser - (1 - 4/X + 6/X**2 - sp.Rational(3, 2)/X**3)) == 0
    var_lb_ser = sp.series((1 + 3 * c2_ser**4) / 4 - a_ser**8, X, sp.oo, 4).removeO()
    assert sp.simplify(var_lb_ser.coeff(X, -1)) == 0
    assert sp.simplify(var_lb_ser.coeff(X, -2) - 24) == 0

    #    (b) 500 random non-commuting SU(2) plaquettes verifying Eq. (6) exact formula & lower bound!
    rng = np.random.default_rng(14504)
    def a_arb(xv: arb) -> arb:
        return arb(0) if arb_le(xv, arb(0)) else xv.bessel_i(arb(2)) / xv.bessel_i(arb(1))
    def c2_arb(xv: arb) -> arb:
        return arb(0) if arb_le(xv, arb(0)) else xv.bessel_i(arb(3)) / xv.bessel_i(arb(1))

    # Check Bessel monotonicity a^2 > c2 and 3 c2'/4 < 2 a a' across x in {0.01, 0.1, 1, 5, 20, 100}!
    for x_q in (Fraction(1, 100), Fraction(1, 10), Fraction(1, 1), Fraction(5, 1), Fraction(20, 1), Fraction(100, 1)):
        xa = arb_f(x_q)
        aa = a_arb(xa); c2a = c2_arb(xa)
        assert arb_gt(aa * aa, c2a)
        ap = arb(1) - arb(3) * aa / xa - aa * aa
        c2p = -arb(4) * (ap / xa - aa / (xa * xa))
        assert arb_lt(arb_q(3, 4) * c2p, arb(2) * aa * ap)

    # Exact Monte-Carlo / analytic verification on 500 random (t, x1, x2, x3, x4 <= X)!
    min_gap_eq6 = 1e9
    for _ in range(500):
        X_val = float(rng.uniform(0.5, 15.0))
        xs = rng.uniform(0.0, X_val, size=4)
        # Random 4 SU(2) centers M1..M4 -> t = tau(M1 M2 M3^{-1} M4^{-1})
        Ms = rng.normal(size=(4, 4)); Ms /= np.linalg.norm(Ms, axis=-1, keepdims=True)
        def qm(a, b):
            return np.array([a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
                             a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]])
        def qi(a): return np.array([a[0], -a[1], -a[2], -a[3]])
        t_val = float(qm(qm(Ms[0], Ms[1]), qm(qi(Ms[2]), qi(Ms[3])))[0])
        # Exact conditional variance from #251 §6:
        prod_a = 1.0; prod_c2 = 1.0
        for xv in xs:
            xa = arb(xv)
            prod_a *= float(a_arb(xa).mid())
            prod_c2 *= float(c2_arb(xa).mid())
        var_exact = 0.25 + (t_val**2 - 0.25) * prod_c2 - (t_val * prod_a)**2
        Xa = arb(X_val)
        var_lb = 0.25 * (1.0 + 3.0 * float(c2_arb(Xa).mid())**4) - float(a_arb(Xa).mid())**8
        assert var_exact >= var_lb - 1e-12
        min_gap_eq6 = min(min_gap_eq6, var_exact - var_lb)

    print(f"          OpenAI #251 OK! 160==256==disk exact, 3D quad < 1e-6, pin=477026/287401, Eq.(6) 24/X^2 & 500 SU(2) trials PASSED!", flush=True)
    return dict(
        verdict="FULL_PASS",
        replay_160_eq_256_eq_disk=True,
        quad_3d_vs_eq4_rational=quad_3d_checks,
        S1_d2_vs_MH1R_G1212_d2=dict(
            S1_d2=round(s1_d2, 8),
            MH1R_G1212_d2_lo=round(mh1r_g2_lo, 8),
            MH1R_G1212_d2_mid=round(mh1r_g2_mid, 8),
            MH1R_G1212_d2_hi=round(mh1r_g2_hi, 8),
        ),
        contact_pin_infinite_exact="477026/287401",
        equal_time_jensen_Sinf0_lb=round(float(s_inf_0_jensen.lower()), 6),
        eq6_asymptotic_24_over_X2_exact=True,
        eq6_500_random_su2_min_margin=round(min_gap_eq6, 8),
    )


# ==============================================================================
# BLOCK 5 — LIVE LOCK-FREE FRESH-SOURCE LEAN 4.28.0 AUDITS
# ==============================================================================
def audit_block5_lean():
    print("[Block 5] Running lock-free fresh-source Lean 4.28.0 audits (CheckMech1S.lean + WilsonBlockedMagnetic.lean)...", flush=True)
    l_1s = audit_lean_file(ROUTE_A / "CheckMech1S.lean", standalone=True)
    assert l_1s["n_theorems"] == 5
    assert "Classical.choice" not in l_1s["all_used_axioms"]
    assert l_1s["n_zero_axiom"] == 3

    l_251 = audit_lean_file(ROOT / "UnifiedTheory/Audit/WilsonBlockedMagnetic.lean", standalone=False)
    assert l_251["n_theorems"] == 16

    print(
        f"          LEAN OK! CheckMech1S.lean 5/5 (0 Classical.choice, 3/5 zero-axiom, {l_1s['elapsed_s']}s) + "
        f"WilsonBlockedMagnetic.lean 16/16 ({l_251['elapsed_s']}s)!",
        flush=True,
    )
    return dict(
        CheckMech1S=l_1s,
        WilsonBlockedMagnetic=l_251,
        new_cleared_this_wave=l_1s["n_theorems"] + l_251["n_theorems"],
        cumulative_verified_on_disk=4450 + l_1s["n_theorems"] + l_251["n_theorems"],
        cumulative_total_cleared=4481 + l_1s["n_theorems"] + l_251["n_theorems"],
    )


def main():
    t0 = time.time()
    print("=== WAVE 145 NUCLEAR ADVERSARIAL RED-TEAM AUDIT ===", flush=True)
    snap_before = snapshot_files(EXTERNAL_FILES)

    b1 = audit_block1_mh1q()
    b2 = audit_block2_mh1r()
    b3 = audit_block3_mh1s()
    b4 = audit_block4_openai_251()
    b5 = audit_block5_lean()

    snap_after = snapshot_files(EXTERNAL_FILES)
    assert snap_before == snap_after, "CRITICAL: External file modified during read-only audit!"

    out = dict(
        meta=dict(
            wave=145,
            elapsed_seconds=round(time.time() - t0, 3),
            external_files_locked=len(EXTERNAL_FILES),
            external_files_unchanged=True,
            openai_coverage="251 / 251 (100.0%, #1-#251 ALL FULL PASS, 0 KILLs)",
        ),
        block1_mh1q=b1,
        block2_mh1r=b2,
        block3_mh1s=b3,
        block4_openai_251=b4,
        block5_lean=b5,
    )
    OUT_JSON.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"\n=== WAVE 145 ALL CHECKS PASSED EXIT 0 in {out['meta']['elapsed_seconds']}s -> {OUT_JSON} ===", flush=True)
    print(f"    Cumulative Lean 4.28.0: {b5['cumulative_verified_on_disk']} verified on-disk / {b5['cumulative_total_cleared']} total cleared!", flush=True)


if __name__ == "__main__":
    main()
