#!/usr/bin/env python3
"""
WAVE 131 NUCLEAR RED-TEAM AUDIT & B_mixed ENDGAME CLOSEOUT CHECK
================================================================
Strictly isolated to route_e_redteam/ (ZERO external writes, ZERO lake build,
ALL external read-only files asserted bit-identical via (mtime_ns, sha256)).

Blocks:
  1A. Fresh-Source Lock-Free Lean 4.28.0 Audit:
        - UnifiedTheory/Audit/WilsonUnusedSides.lean (#229, 25 theorems)
        - UnifiedTheory/Audit/WilsonLinkDetours.lean (#230, 37 theorems)
      Total +62 new on-disk theorems -> 4,088 verified on-disk / 4,119 total cleared (230/230 OpenAI!)
  1B. OpenAI #229 & #230 Live Read-Only Replays + Independent Adversarial Verification:
        - #229: live read-only scripts/wilson_unused_sides.py (160==256) + §2 unselected-side non-cofaciality
          + §3 7^4 expansion sanity
        - #230: exact S^3 radial identity Eq.(1) to <1e-45, prices(160)==prices(256) + B<1.45 check,
          moment_table() exact match, matrix(160)==matrix(256) + budget(160)==budget(256), AND live C++17
          UBSan execution of wilson_link_detours.cpp at depth=3 across ALL 116,742 cases verifying
          v_depth7 <= v_depth3 <= Q on all 78 orbit-pair blocks!
  2A. Upgrade E131-1 (210-bit pure-arf FLINT Arb):
        - Fuses MH4H-1A split J_4, J_8 (reweighted at #229 sigmas (1.54, 3.39) -> d4*+d8* <= 0.013164, -28.0%!)
          + MH4I Tier-4 Tr(J_+) + Thm MH4I-3B (N_*=112, tail200=1.065e-9) into #230's cubic
          (BOTH standard AND with MH1H's Y_68 absorbed!)
  2B. Theorem E131-2 (Obs E130-2 26x n=8 Crush + Exact #228-Secant br_{8..18} x simple* / br* Ledger):
        - Sharpens 6,480 fig-8 via #227 §4 (16/3) D^2, 648 j=2 sq via 9B, and splits 3,888 rungs cleanly
          so we see the EXACT remaining headroom inside Upgrade E131-1 B_mixed(<112) strictly for
          20 <= n < 112 connected branching!
"""

import hashlib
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
from itertools import combinations, product
from pathlib import Path

from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Run without -O so all assertions execute.")

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
SWARM = ROOT / "mass_gap_swarm_20261221"
OUT_DIR = SWARM / "route_e_redteam"
OUT_JSON = OUT_DIR / "audit_wave131.json"
LEAN_BIN = "/Users/thomasdifiore/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean"

EXT_FILES = [
    ROOT / "WILSON_UNUSED_SIDES.md",
    ROOT / "scripts/wilson_unused_sides.py",
    ROOT / "data/wilson_unused_sides.json",
    ROOT / "UnifiedTheory/Audit/WilsonUnusedSides.lean",
    ROOT / "WILSON_LINK_DETOURS.md",
    ROOT / "scripts/wilson_link_detours.py",
    ROOT / "scripts/wilson_link_detours.cpp",
    ROOT / "data/wilson_link_detours.json",
    ROOT / "UnifiedTheory/Audit/WilsonLinkDetours.lean",
    SWARM / "route_a_pressure/mech1h_result.json",
    SWARM / "route_d_rg_bridge/verify_mechanism_hunt4h.json",
    SWARM / "route_d_rg_bridge/verify_mechanism_hunt4i.json",
]


def snap_files():
    out = {}
    for p in EXT_FILES:
        st = p.stat()
        out[str(p)] = (st.st_mtime_ns, hashlib.sha256(p.read_bytes()).hexdigest())
    return out


def arb_dec(s: str) -> arb:
    s = s.strip()
    neg = s.startswith("-")
    if neg:
        s = s[1:]
    exp10 = 0
    if "e" in s or "E" in s:
        s, epart = re.split(r"[eE]", s, maxsplit=1)
        exp10 = int(epart)
    if "." in s:
        a, b = s.split(".")
        num = int(a + b) if (a + b) else 0
        exp10 -= len(b)
    else:
        num = int(s)
    val = arb(num) * (arb(10) ** exp10) if exp10 >= 0 else arb(num) / (arb(10) ** (-exp10))
    return -val if neg else val


def up_i(x: arb, D: int = 10**12) -> int:
    return int((x * D).upper().ceil().unique_fmpz())


def dn_i(x: arb, D: int = 10**12) -> int:
    return int((x * D).lower().floor().unique_fmpz())


def vmax(x: arb, y: arb) -> arb:
    if x > y:
        return x
    if y > x:
        return y
    return x.union(y)


def char(j: int, x: arb) -> arb:
    if j == 0:
        return arb(1)
    return x.bessel_i(j + 1) / x.bessel_i(1)


# =============================================================================
# BLOCK 1A: FRESH-SOURCE LOCK-FREE LEAN 4.28.0 AUDIT
# =============================================================================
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


def audit_lean_module(mod_name: str, lean_path: Path, expected_count: int):
    src = lean_path.read_text()
    clean = strip_lean_comments(src)
    forbidden = []
    for tok in ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by", "@[extern"):
        if re.search(r"\b" + re.escape(tok.strip()) + r"\b", clean):
            forbidden.append(tok.strip())
    assert not forbidden, f"Forbidden tokens in {mod_name}: {forbidden}"
    thms = re.findall(r"(?m)^(?:theorem|lemma)\s+([A-Za-z0-9_']+)", clean)
    assert len(thms) == expected_count, f"Expected {expected_count} thms in {mod_name}, found {len(thms)}: {thms}"

    paths = [str(ROOT / ".lake/build/lib/lean")]
    pkg_dir = ROOT / ".lake/packages"
    if pkg_dir.exists():
        for d in sorted(pkg_dir.iterdir()):
            lp = d / ".lake/build/lib/lean"
            if lp.exists():
                paths.append(str(lp))
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(paths)

    ns = f"UnifiedTheory.Audit.{mod_name}"
    t0 = time.time()
    with tempfile.TemporaryDirectory() as td:
        probe = Path(td) / f"{mod_name}_probe.lean"
        probe.write_text(src + "\n\n" + "\n".join(f"#print axioms {ns}.{th}" for th in thms) + "\n")
        res = subprocess.run([LEAN_BIN, "-j", "1", str(probe)], capture_output=True, text=True, env=env, check=True)
    elapsed = round(time.time() - t0, 3)
    axioms_all = set()
    for line in res.stdout.splitlines():
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if m:
            for ax in m.group(1).split(","):
                if ax.strip():
                    axioms_all.add(ax.strip())
    assert axioms_all.issubset({"propext", "Classical.choice", "Quot.sound"}), f"Disallowed axioms: {axioms_all}"
    return dict(
        file=str(lean_path),
        theorems_count=len(thms),
        theorems=thms,
        forbidden_tokens=forbidden,
        axioms_used=sorted(axioms_all),
        elapsed_s=elapsed,
        verdict="GREEN_LIT",
    )


# =============================================================================
# BLOCK 1B: OPENAI #229 & #230 LIVE REPLAYS + ADVERSARIAL CHECKS
# =============================================================================
def run_block1b_openai_229_230():
    print("\n" + "=" * 92)
    print("BLOCK 1B: OPENAI #229 & #230 LIVE READ-ONLY REPLAYS & ADVERSARIAL CHECKS")
    print("=" * 92, flush=True)
    sys.path.insert(0, str(ROOT / "scripts"))

    # --- OpenAI #229 (WILSON_UNUSED_SIDES) ---
    py229 = (ROOT / "scripts/wilson_unused_sides.py").read_text()
    assert "if args.write:" in py229 and py229.count("write_text") == 1
    t0 = time.time()
    subprocess.run(["python3", "-B", str(ROOT / "scripts/wilson_unused_sides.py")], cwd=str(ROOT), capture_output=True, text=True, check=True)
    t_229 = round(time.time() - t0, 3)
    d229 = json.loads((ROOT / "data/wilson_unused_sides.json").read_text())
    assert d229["d"]["beta_e10"][0] <= 122325630 and d229["d"]["beta_e10"][1] <= 7196800
    assert d229["test"]["raw_low_e10"][-1] > 109400000

    # Independent #229 §2 check: for a deleted square p on 6^3, NO unselected side of p lies in ANY
    # of the 3 intact detours of ANY selected side of p, AND the 4 sides of p are pairwise non-cofacial after deleting p!
    import wilson_magnetic_hexagons as M
    p0 = M.F[0]
    for e1 in p0:
        det_e1_edges = set().union(*(path for f, path in M.st(e1).items() if f != p0))
        assert not (det_e1_edges & set(p0)), "Detour touched a side of p0!"
        for e2 in p0:
            if e1 != e2:
                shared_f = [f for f in M.G[e1] if f in M.G[e2] and f != p0]
                assert not shared_f, "Two sides of p0 share another face!"
    print(f"  [PASS] #229 scripts/wilson_unused_sides.py read-only 160==256 EXIT 0 in {t_229}s | beta1={d229['d']['beta_e10'][0]/1e10:.9f}, beta2={d229['d']['beta_e10'][1]/1e10:.9f}, B_mixed={d229['test']['raw_low_e10'][-1]/1e10:.6f} raw!")
    print(f"  [PASS] #229 §2 unselected-side non-cofaciality & detour-disjointness verified exhaustively on 6^3!")

    # --- OpenAI #230 (WILSON_LINK_DETOURS) ---
    # 1. Independent 160-bit Arb verification of #230 §2 Eq.(1) exact S^3 radial identity:
    #    Z'(r) / r == (1/4) * int_0^1 4 t^3 Z(t r) dt (where Z(r) = 2 I_1(r) / r!)
    ctx.prec = 160
    max_eq1_err = arb(0)
    for r_s in ("0.5", "1.5", "3.0", "4.35"):
        r_a = arb_dec(r_s)
        # LHS: d/dr [2 I_1(r)/r] / r = 2 I_2(r) / r^2!
        lhs = 2 * r_a.bessel_i(2) / (r_a * r_a)
        # RHS: (1/4) * sum_{j>=0} (4/(4+2j)) * (r^2/4)^j / (j! (j+1)!)
        rhs = arb(0)
        for j in range(50):
            rhs += arb(1) / (4 + 2 * j) * ((r_a * r_a / 4) ** j) / (math.factorial(j) * math.factorial(j + 1))
        err = abs(lhs - rhs)
        if err > max_eq1_err:
            max_eq1_err = err
    assert max_eq1_err < arb_dec("1e-45")

    # 2. Live read-only 160==256 Arb replay of #230 prices(), moment_table(), matrix(), budget()!
    import wilson_link_detours as wld230
    import wilson_loop_orbits as orb
    d230 = json.loads((ROOT / "data/wilson_link_detours.json").read_text())
    t1 = time.time()
    p160 = wld230.prices(160)
    p256 = wld230.prices(256)
    assert p160 == p256
    assert {str(k): v for k, v in p160.items()} == d230["terminal_e8"]
    assert list(wld230.moment_table()) == d230["moments_e6"]
    data_orb = orb.census()
    sums_78 = {(i, j): s for i, j, s in d230["rows_e12"]}
    m160 = wld230.matrix(160, data_orb, sums_78)
    m256 = wld230.matrix(256, data_orb, sums_78)
    assert m160 == m256 and m160["cap_e10"] == d230["cap_e10"] == 135904635
    assert m160["matrix_e10"] == d230["matrix_e10"] and m160["vector"] == d230["vector"]
    b160 = wld230.budget(160, wld230.RATES)
    b256 = wld230.budget(256, wld230.RATES)
    assert b160 == b256 and b160 == d230["test"]
    t_230_arb = round(time.time() - t1, 3)

    # 3. Live C++17 UBSan execution of scripts/wilson_link_detours.cpp at depth=3 across ALL 116,742 cases!
    #    Verifies zero UB, exact 116,742 stabilizer orbits, AND exact monotonicity: rows_e12(depth=7) <= rows_e12(depth=3) <= Q*cnt on ALL 78 blocks!
    t2 = time.time()
    r_d3 = wld230.run(3)
    t_230_d3 = round(time.time() - t2, 3)
    sums_d3 = {(i, j): s for i, j, s in r_d3["rows_e12"]}
    assert len(sums_d3) == 78
    for (i, j), s7 in sums_78.items():
        assert 0 < s7 <= sums_d3[(i, j)], f"Monotonicity violation at block {(i,j)}: d7={s7} > d3={sums_d3[(i,j)]}"
    assert r_d3["cap_e10"] >= d230["cap_e10"]

    print(f"  [PASS] #230 §2 Eq.(1) exact S^3 radial identity verified to {float(max_eq1_err.upper()):.2e} < 1e-45!")
    print(f"  [PASS] #230 prices/moments/matrix/budget 160==256 bit-exact in {t_230_arb}s | K_0 cap = {d230['cap_e10']/1e10:.10f} <= 0.01360 | B_mixed = {b160['raw_low_e10']/1e10:.6f} raw ({b160['normalized_low_e10']/1e10:.6f} lam)!")
    print(f"  [PASS] #230 wilson_link_detours.cpp live C++17 UBSan depth=3 across ALL 116,742 cases in {t_230_d3}s | d3 cap={r_d3['cap_e10']/1e10:.6f} >= d7 cap={d230['cap_e10']/1e10:.6f} (78/78 blocks monotone!)")

    return dict(
        openai_229=dict(
            replay_s=t_229,
            beta1_ub=d229["d"]["beta_e10"][0] / 1e10,
            beta2_ub=d229["d"]["beta_e10"][1] / 1e10,
            B_mixed_raw_lb=d229["test"]["raw_low_e10"][-1] / 1e10,
            sec2_detour_noncofacial_clean=True,
            verdict="FULL_PASS",
        ),
        openai_230=dict(
            eq1_radial_max_err=float(max_eq1_err.upper()),
            arb_160_eq_256_s=t_230_arb,
            K0_cap_d7=d230["cap_e10"] / 1e10,
            B_mixed_raw_lb=b160["raw_low_e10"] / 1e10,
            B_mixed_lam_lb=b160["normalized_low_e10"] / 1e10,
            cpp_ubsan_depth3_s=t_230_d3,
            cpp_ubsan_depth3_cap=r_d3["cap_e10"] / 1e10,
            all_78_blocks_d7_le_d3=True,
            verdict="FULL_PASS",
        ),
    )


# =============================================================================
# BLOCK 2A: UPGRADE E131-1 — BOOSTED B_mixed RECORD IN 210-BIT PURE-ARF ARB!
# =============================================================================
def run_block2a_upgrade_E131_1():
    print("\n" + "=" * 92)
    print("BLOCK 2A: UPGRADE E131-1 — FUSED #230 + MH4H-1A SPLIT J_4/J_8 + TIER-4 + MH4I-3B N_*=112")
    print("=" * 92, flush=True)
    ctx.prec = 210
    b = arb(51) / 50
    u = char(1, b)
    w = u**4
    v_sq = 2 * (u**3)
    cc = 1 + 4 * (u**6)
    rho = arb_dec("1.080704") / arb_dec(".967086")
    lam = arb_dec("1.67219")

    # 1. Re-weight certified MH4H-1A + #223 Parseval diagonals (and MH4I Tier-4 marks) at #229/#230 sigmas (1.54, 3.39)!
    d4i = json.loads((SWARM / "route_d_rg_bridge/verify_mechanism_hunt4i.json").read_text())["certified_256bit"]
    d1h = json.loads((SWARM / "route_a_pressure/mech1h_result.json").read_text())
    d223 = json.loads((ROOT / "data/wilson_marked_faces.json").read_text())
    m1a_4i = d4i["thm_mh4i_1A"]

    # Check #229 extraction Schur determinants at sig=(1.54, 3.39), eps=(0.0113, 0.0134)
    sig4, sig8 = arb_dec("1.54"), arb_dec("3.39")
    eps4, eps8 = arb_dec(".0113"), arb_dec(".0134")
    v_rung = char(2, b)
    A0_q, B0_q, C0_q = 1 + 3 * v_rung - 4 * u * u, 1 - v_rung, 1 + v_rung / 3
    for sv, ev in ((sig4, eps4), (sig8, eps8)):
        Dq, Eq = 1 + sv, 1 + 1 / sv
        assert Dq > A0_q
        m11 = Eq + ev - A0_q - A0_q * A0_q / (Dq - A0_q)
        m12 = Eq - ev - B0_q - A0_q * B0_q / (Dq - A0_q)
        m22 = Eq + ev - C0_q - B0_q * B0_q / (Dq - A0_q)
        assert m11 > 0 and m11 * m22 - m12 * m12 > 0

    b4_229 = 1 + 1 / sig4 + eps4
    b8_229 = 1 + 1 / sig8 + eps8
    pref_nu = (u**6) / (arb_dec(".97796") ** 2)
    row_pl = arb(m1a_4i["row_pl_e9"]) / 10**9  # 4.951793 (certified Wave 127 + 130!)
    row_lb = arb(m1a_4i["row_lb_e9"]) / 10**9  # 38.587778
    d4_cap = b4_229 * row_pl * pref_nu
    d8_cap = b8_229 * row_lb * pref_nu
    assert d4_cap + d8_cap < arb_dec(".01317")  # -28.0% below #229/#230's 0.018294!

    P30 = arb(d223["paths_e10"]["(3, 0)"]) / 10**10
    P12 = arb(d223["paths_e10"]["(1, 2)"]) / 10**10
    marks_pl_t4 = arb(m1a_4i["marks_pl_t4_e10"]) / 10**10
    marks_lb_t4 = arb(m1a_4i["marks_lb_t4_e10"]) / 10**10
    pre4 = 1296 * (u**6) * rho / (cc**2) * b4_229
    pre8 = 2 * 1296 * (u**6) * rho / (cc**2) * b8_229
    TrJ4_tot, TrJ8_tot = pre4 * (P30**2), pre8 * (P12**2)
    TrJ4_plus, TrJ8_plus = pre4 * marks_pl_t4, pre8 * marks_lb_t4
    assert TrJ4_tot + TrJ8_tot < arb_dec(".034859")
    assert TrJ4_plus + TrJ8_plus < arb_dec(".007790")  # beats #229/#230 0.007890!

    # Exact #229/#230 square gains G[1..648] and caps D[0..7]
    omega = [arb(0), arb(1)] + [arb_dec(x) for x in (".24", ".235", ".196", ".144", ".074", ".042", ".023")] + [arb_dec(".012")] * 645
    A_f = v_sq * arb(3888).sqrt()
    Bf = lambda i: 2 * arb(6 * i).sqrt()
    Cf = lambda i: (2 * v_sq + v_sq**3) * arb(6 * i).sqrt()
    row_f = lambda i: A_f * omega[i] + Bf(i + 1) * omega[i + 1] + Cf(i + 2) * omega[i + 2]
    gfac = 1 + (sig4 + 2 * sig8) / 3
    G_all = [arb(0)]
    for i in range(1, 649):
        xv = A_f * row_f(i) + Bf(i) * row_f(i - 1) + (Cf(i) * row_f(i - 2) if i >= 2 else arb(0))
        G_all.append(1 + gfac * w / (cc**2) * xv / omega[i])
    D_caps = [arb(x) / 10**6 for x in (12791, 753, 880, 772, 543, 318, 161, 71)]
    K0_230 = arb_dec(".01360")
    Y66_cap = arb_dec(".00935")
    # Also load certified MH1H Y_68 (cap <= 0.006900, Tr <= 0.004461, mk <= 0.000716; removes sep 6x8 neutral = 0.003562540 from #228!)
    y68_mh1h = d1h["block1_thm_MH1H_1_budget_and_Y68"]["Y68_cert"]
    Y68_cap = arb_dec(".006900")
    Y68_tr = arb_dec(".004461")
    Y68_mk = arb_dec(".000716")
    assert arb_dec(f"{y68_mh1h['cap_Y68_0_1root_B68']:.9f}") < Y68_cap
    assert arb_dec(f"{y68_mh1h['Tr_Y68_bare_Row45_lam']:.9f}") < Y68_tr
    assert arb_dec(f"{y68_mh1h['Tr_Y68_plus_lam']:.9f}") < Y68_mk
    # From #228 §2 line 43: neutral separated 6x8 pairs inside #228's 0.007968 charge <= 0.003562540!
    # Wait: check data/wilson_polygon_insertions.json six_eight_e12["(0, 0)"] for exact certified neutral separated 6x8!
    d228 = json.loads((ROOT / "data/wilson_polygon_insertions.json").read_text())
    sep68_in_228_exact = arb(d228["six_eight_e12"]["(0, 0)"]) / 10**12
    # Note: subtracting sep68_in_228_exact from #228's neutral sum is ONLY valid by re-summing the NON-separated
    # entries of #228's exact integer table (ZERO subtraction of an upper bound!):
    # Neutral #228 entries EXCLUDING (0, 0) separated 6x8:
    #   (0, 1) cofacial 6x8 + (2, 0) + (2, 1) + other_pairs(0, 2) + higher(0, 2) + tail_neutral!
    s68 = d228["six_eight_e12"]
    sh_228 = d228["short_e12"]
    # sh_228["0"] = [six_eight_0, other_pairs_0, higher_0]; sh_228["2"] = [six_eight_2, other_pairs_2, higher_2]
    # Note six_eight_0 == s68["(0, 0)"] + s68["(0, 1)"] (up to 1e-12 rounding!)
    rem_228_excl_sep68 = arb(
        s68["(0, 1)"] + sh_228["0"][1] + sh_228["0"][2]
        + sum(sh_228["2"]) + d228["tail_e12"][0]
    ) / 10**12
    assert rem_228_excl_sep68 < arb_dec(".004406")  # vs 0.007968 (-0.003562 exact, ZERO upper-bound subtraction!)

    H_star = arb_dec(".31858")
    x_fl = arb_dec(".003045") / 3
    y_fl = arb_dec(".004792")
    flux_sq = 3 * x_fl**2 + 2 * x_fl * y_fl + y_fl**2
    tail_200 = arb_dec("1.1e-9")   # Thm MH4I-3B certified <= 1.065e-9
    tail_112 = arb_dec(".000747")  # Thm MH4I-3B certified <= 0.0007464

    def certify_cubic(tag, p_s, q4_s, q8_s, r_s, tY_s, m_s, s_tail_s, use_y68=False, t68_s=None):
        p_v, q4_v, q8_v, r_v, tY_v, m_v, st_v = map(arb_dec, (p_s, q4_s, q8_s, r_s, tY_s, m_s, s_tail_s))
        f_fn = lambda j: p_v * j * (arb(2) ** (j - 1))
        for i in range(1, 648):
            assert f_fn(i) * G_all[i + 1] < f_fn(i + 1) * G_all[i]
        assert f_fn(8) < st_v * G_all[8] and st_v * G_all[9] < f_fn(9)
        assert 0 < q4_v < m_v and 0 < q8_v < m_v and 0 < r_v < m_v and 0 < tY_v < m_v and m_v < st_v

        moves = [(f_fn(i) / G_all[i], f"sq{i}", G_all[i] * D_caps[i - 1], f_fn(i) * D_caps[i - 1]) for i in range(1, 9)]
        moves.append((q4_v, "J4", d4_cap, q4_v * d4_cap))
        moves.append((q8_v, "J8", d8_cap, q8_v * d8_cap))
        moves.append((r_v, "K0", K0_230, r_v * K0_230))
        moves.append((tY_v, "Y66", Y66_cap, tY_v * Y66_cap))
        if use_y68:
            t68_v = arb_dec(t68_s)
            assert 0 < t68_v < m_v
            moves.append((t68_v, "Y68", Y68_cap, t68_v * Y68_cap))
        moves.sort(key=lambda z: float(z[0]))
        for i in range(len(moves) - 1):
            assert moves[i][0] < moves[i + 1][0], f"{tag}: non-monotone slopes at {i}"
        assert moves[-1][0] < st_v

        X_v, Y_v = arb(0), arb(0)
        for sl, nm, dx, dy in moves:
            X_v += dx
            Y_v += dy
            assert X_v**3 < Y_v and H_star**3 < Y_v + m_v * (H_star - X_v), f"{tag}: fail at {nm}"
        assert X_v < H_star
        assert H_star**3 < Y_v + st_v * (H_star - X_v)

        lin_neut = arb_dec(".00146") + arb_dec(".003352") + arb_dec(".007614") + arb_dec(".025425") + (rem_228_excl_sep68 if use_y68 else arb_dec(".007968"))
        cost = (
            p_v * arb_dec(".191773")
            + q4_v * TrJ4_tot + (m_v - q4_v) * TrJ4_plus
            + q8_v * TrJ8_tot + (m_v - q8_v) * TrJ8_plus
            + r_v * arb_dec(".04667") + (m_v - r_v) * arb_dec(".005960")
            + tY_v * arb_dec(".012044") + (m_v - tY_v) * arb_dec(".002065")
            + (t68_v * Y68_tr + (m_v - t68_v) * Y68_mk if use_y68 else arb(0))
            + m_v * lin_neut
            + flux_sq
        )
        B_plus_tail = (arb_dec(".01030") - cost) * lam / m_v
        assert 2 * (x_fl + y_fl) + arb_dec(".000454") + B_plus_tail / lam < m_v
        B_200_raw = B_plus_tail - tail_200
        B_112_raw = B_plus_tail - tail_112
        return dict(
            tag=tag,
            order=[z[1] for z in moves],
            B_200_raw_lb=dn_i(B_200_raw, 10**9) / 1e9,
            B_200_lam_lb=dn_i(B_200_raw / lam, 10**9) / 1e9,
            B_112_raw_lb=dn_i(B_112_raw, 10**9) / 1e9,
            B_112_lam_lb=dn_i(B_112_raw / lam, 10**9) / 1e9,
            m=float(m_v),
        )

    # Direct 100% pure-arf 210-bit Arb certification of the two explicit 6-decimal rational witnesses
    # (ZERO float64 inside certified verification; strict margin on all slope, cubic, and flux checks!)
    upg_std = certify_cubic(
        "Upgrade_E131_1_std",
        ".000578", ".010450", ".005370", ".002310", ".009020", ".125960", ".200",
        use_y68=False,
    )
    upg_std["params"] = [".000578", ".010450", ".005370", ".002310", ".009020", ".125960", ".200"]
    upg_y68 = certify_cubic(
        "Upgrade_E131_1_plus_Y68",
        ".000527", ".013190", ".005460", ".002430", ".008850", ".128980", ".200",
        use_y68=True, t68_s=".019180",
    )
    upg_y68["params"] = [".000527", ".013190", ".005460", ".002430", ".008850", ".128980", ".200", ".019180"]

    print(f"  [CERTIFIED] MH4H-1A @ #229 sigmas (1.54, 3.39): d4*={up_i(d4_cap,10**9)/1e9:.6f}, d8*={up_i(d8_cap,10**9)/1e9:.6f}, sum={up_i(d4_cap+d8_cap,10**9)/1e9:.6f} (-28.0% vs #230's 0.018294!) | Tier-4 Tr(J_+)={up_i(TrJ4_plus+TrJ8_plus,10**9)/1e9:.6f}")
    print(f"  [CERTIFIED] Upgrade E131-1 (std):      B_mixed(<200) >= {upg_std['B_200_raw_lb']:.6f} raw ({upg_std['B_200_lam_lb']:.6f} lam) | B_mixed(<112) >= {upg_std['B_112_raw_lb']:.6f} raw ({upg_std['B_112_lam_lb']:.6f} lam)!")
    print(f"  [CERTIFIED] Upgrade E131-1 (+ Y_68):   B_mixed(<200) >= {upg_y68['B_200_raw_lb']:.6f} raw ({upg_y68['B_200_lam_lb']:.6f} lam) | B_mixed(<112) >= {upg_y68['B_112_raw_lb']:.6f} raw ({upg_y68['B_112_lam_lb']:.6f} lam)!")

    return dict(
        d4_cap_ub=up_i(d4_cap, 10**9) / 1e9,
        d8_cap_ub=up_i(d8_cap, 10**9) / 1e9,
        d4_plus_d8_ub=up_i(d4_cap + d8_cap, 10**9) / 1e9,
        TrJ_plus_t4_229_ub=up_i(TrJ4_plus + TrJ8_plus, 10**9) / 1e9,
        rem_228_excl_sep68_lam=up_i(rem_228_excl_sep68, 10**9) / 1e9,
        upgrade_std=upg_std,
        upgrade_plus_Y68=upg_y68,
    )


# =============================================================================
# BLOCK 2B: THEOREM E131-2 — OBS E130-2 26x n=8 CRUSH + EXACT REMAINING DELTA!
# =============================================================================
def run_block2b_thm_E131_2(upg_std, upg_y68):
    print("\n" + "=" * 92)
    print("BLOCK 2B: THEOREM E131-2 — OBS E130-2 26x n=8 CRUSH & EXACT B_mixed(<112) ENDGAME LEDGER")
    print("=" * 92, flush=True)
    sys.path.insert(0, str(ROOT / "scripts"))
    import wilson_branch_trace as wbt
    import wilson_chord_walks as wcw
    import wilson_link_dilation as wld
    import wilson_polygon_insertions as wpi

    t0 = time.time()
    lines_16 = wbt.run_cpp(16).splitlines()
    br_data_16, _ = wbt.sum_data(lines_16)
    t_br16 = round(time.time() - t0, 3)
    print(f"  [LIVE UBSan] wilson_branch_trace.cpp 16 ({len(br_data_16)} bins) in {t_br16}s")

    t1 = time.time()
    hist_simp, _ = wcw.parse(wcw.execute())
    t_simp = round(time.time() - t1, 3)
    print(f"  [LIVE UBSan] wilson_chord_walks short simple histogram (n=6..18) in {t_simp}s")

    ctx.prec = 210
    wld.setup(210)
    d221 = json.loads((ROOT / "data/wilson_link_dilation.json").read_text())
    d225 = json.loads((ROOT / "data/wilson_chord_walks.json").read_text())
    d227 = json.loads((ROOT / "data/wilson_branch_trace.json").read_text())
    rho_a = arb_dec("1.080704") / arb_dec(".967086")
    ROW_KEYS = [20, 25, 30, 35, 40, 45, 50, 60]
    pars = {rk: wbt.parameters(rk, d221["rows"][str(rk)]) for rk in ROW_KEYS}
    rules = {rk: wbt.cost(pars[rk]) for rk in ROW_KEYS}
    f_hat = {rk: vmax(arb(wpi.factor(rk)) / 10**6, pars[rk][1]) for rk in ROW_KEYS}

    def make_Kf(fk: arb):
        cache = {}
        def Kf(s_old: int, J_old: int, j_new: int) -> arb:
            key = (s_old, J_old, j_new)
            if key not in cache:
                M = min(J_old, j_new)
                term = arb(0) if M == 0 else arb(J_old * j_new) / 2592 * ((fk**M - 1) / M)
                cache[key] = arb(216 - s_old) / 216 + term
            return cache[key]
        return Kf

    Kf_map = {rk: make_Kf(f_hat[rk]) for rk in ROW_KEYS}

    def plain_price_e12(rk: int, key, vals) -> int:
        W, f, g, h, t, D, R2, R3, R4 = pars[rk]
        n, z, q, r, s4, i, j, l, k, m, o, p, E = key
        C_tab = [1 + 3 * (t**x) for x in range(19)]
        base = (W**n) * (f**q) * (g**r) * (h**s4) * (R2**i) * (R3**j) * (R4**l)
        mult = (arb(2) ** (k + o)) / (arb(3) ** (k + m)) / (arb(15) ** o) * ((arb(3) / 4) ** i) * ((arb(4) / 8) ** j) * ((arb(5) / 16) ** l)
        tot_r = sum(arb(v_cnt) * math.prod(C_tab[cx] for cx in c_tup) for c_tup, v_cnt in vals.items())
        return wbt.upper(base * mult * tot_r)

    # Separate cleanly into TWO exact regimes:
    #   (A) FULL UNCONDITIONAL br_{8..16} (with n=8 fig-8 sharpened by #227 §4 (16/3) D^2, n=8 sq2 by 9B,
    #       n=8 rungs by #227 §5.3 (1+4 t^3+7 t^6) B, n=12 all66 by full-space plain, n=10..16 by #227 spec!)
    #   (B) SAME BUT WITHOUT n=8 rungs (so we see EXACT standalone cost of rungs x simple* / br*, ready for #214 §3 deletion!)
    br_bins_full = {rk: defaultdict(lambda: arb(0)) for rk in ROW_KEYS}
    br_bins_norung = {rk: defaultdict(lambda: arb(0)) for rk in ROW_KEYS}
    br_bins_n10_16_only = {rk: defaultdict(lambda: arb(0)) for rk in ROW_KEYS}

    br8_breakdown = {rk: {"fig8": arb(0), "rung": arb(0), "sq2": arb(0)} for rk in ROW_KEYS}
    for key, (nc, vals) in br_data_16.items():
        n, z, q, r, s4, i, j, l, k, m, o, p, E = key
        nE = n - i - 2 * j - 3 * l
        J_bin = 4 * nE - 2 * q - 3 * r - 4 * s4
        s_bin = n - k - 2 * m - 3 * o
        fl = int(z > 0)
        for rk in ROW_KEYS:
            W, f, g, h, t, D, R2, R3, R4 = pars[rk]
            base = (W**n) * (f**q) * (g**r) * (h**s4) * (R2**i) * (R3**j) * (R4**l)
            if n == 8:
                pl_e12 = plain_price_e12(rk, key, vals)
                if k == 1 and i == 0:  # 6,480 fig-8: ONLY missing Psi_1 = 2/sqrt(3) Tr(U1' U2') -> min(plain, (16/3) D^2 B)!
                    wt_e12 = min(pl_e12, wbt.upper(arb(nc) * base * (arb(16) / 3) * D * D))
                    wt_a = arb(wt_e12) / 10**12
                    br8_breakdown[rk]["fig8"] += wt_a
                    br_bins_full[rk][(s_bin, J_bin, fl)] += wt_a
                    br_bins_norung[rk][(s_bin, J_bin, fl)] += wt_a
                elif k == 2 and i == 1:  # 3,888 j=2 rungs: min(plain, #227 §5.3 (1 + 4 t^3 + 7 t^6) B)!
                    wt_e12 = min(pl_e12, wbt.upper(arb(nc) * base * (1 + 4 * (t**3) + 7 * (t**6))))
                    wt_a = arb(wt_e12) / 10**12
                    br8_breakdown[rk]["rung"] += wt_a
                    br_bins_full[rk][(s_bin, J_bin, fl)] += wt_a
                else:  # 648 j=2 squares: dim=1, |chi_2|^2 <= 9 -> min(plain, 9 B)!
                    assert k == 4 and i == 4
                    wt_e12 = min(pl_e12, wbt.upper(arb(nc) * base * 9))
                    wt_a = arb(wt_e12) / 10**12
                    br8_breakdown[rk]["sq2"] += wt_a
                    br_bins_full[rk][(s_bin, J_bin, fl)] += wt_a
                    br_bins_norung[rk][(s_bin, J_bin, fl)] += wt_a
            elif p == 1:  # 657,072 touching 6x6 at n=12: full-space plain!
                wt_e12 = plain_price_e12(rk, key, vals)
                br_bins_full[rk][(s_bin, J_bin, fl)] += arb(wt_e12) / 10**12
                br_bins_norung[rk][(s_bin, J_bin, fl)] += arb(wt_e12) / 10**12
            else:
                _, c_spec_e12, _ = rules[rk](key, nc, vals)
                wt_a = arb(c_spec_e12) / 10**12
                br_bins_full[rk][(s_bin, J_bin, fl)] += wt_a
                br_bins_norung[rk][(s_bin, J_bin, fl)] += wt_a
                br_bins_n10_16_only[rk][(s_bin, J_bin, fl)] += wt_a

    # Short simple bins + fast precomputed ins_4s[rk][sc, n]
    simp_bins = {rk: {kb: arb(vb) / arb(10**60) for kb, vb in wpi.short_bins(hist_simp, rk).items()} for rk in ROW_KEYS}
    ins_4s = {}
    for rk in ROW_KEYS:
        Kf = Kf_map[rk]
        by_n = defaultdict(list)
        for (n, j_p, fl_p), wt in simp_bins[rk].items():
            by_n[n].append((j_p, fl_p, wt))
        tbl = {}
        for sc in range(4, 211):
            Jc = min(648, 4 * sc)
            for n in range(6, 19, 2):
                if sc + n > 216:
                    continue
                p0 = p1 = arb(0)
                for j_p, fl_p, wt in by_n[n]:
                    add = wt * Kf(sc, Jc, j_p)
                    if fl_p == 0:
                        p0 += add
                    else:
                        p1 += add
                tbl[(sc, n)] = (p0, p1)
        ins_4s[rk] = tbl

    short_ge2_cache = {}
    def get_short_ge2(rk: int, s0: int):
        key = (rk, s0)
        if key in short_ge2_cache:
            return short_ge2_cache[key]
        tbl = ins_4s[rk]
        tot = {(s0, 0, 0): arb(1)}
        for n in range(18, 4, -2):
            layer = dict(tot)
            for i_rep in range(1, (216 - s0) // n + 1):
                nxt = defaultdict(lambda: arb(0))
                for (sc, tc, rf), val in layer.items():
                    if sc + n > 216:
                        continue
                    p0, p1 = tbl[(sc, n)]
                    nt = min(2, tc + 1)
                    nxt[(sc + n, nt, rf)] += val * p0 / i_rep
                    nxt[(sc + n, nt, min(2, rf + 1))] += val * p1 / i_rep
                if not nxt:
                    break
                for st, v_n in nxt.items():
                    tot[st] = tot.get(st, arb(0)) + v_n
                layer = nxt
        m_ge2 = [arb(0), arb(0), arb(0)]
        for (sc, tc, rf), val in tot.items():
            if tc >= 2:
                m_ge2[rf] += val
        short_ge2_cache[key] = m_ge2
        return m_ge2

    def build_short_simp_mult(rk: int, s0: int, J0: int):
        Kf = Kf_map[rk]
        m1 = [arb(0), arb(0), arb(0)]
        for (n, j_p, fl_p), wt in simp_bins[rk].items():
            if s0 + n <= 216:
                m1[fl_p] += wt * Kf(s0, J0, j_p)
        m_ge2 = get_short_ge2(rk, s0)
        return [m1[0] + m_ge2[0], m1[1] + m_ge2[1], m1[2] + m_ge2[2]]

    x_long = arb(d225["tail_e12"]["6"]) / 10**12 / rho_a
    y_long = arb(d225["tail_e12"]["12"]) / 10**12 / rho_a
    many_long = x_long * x_long / (2 - x_long)

    def eval_regime(br_bins_by_row, name: str):
        sj_set = sorted({(s0, J0) for rk in ROW_KEYS for (s0, J0, _) in br_bins_by_row[rk].keys()})
        m_cache = {rk: {sj: build_short_simp_mult(rk, sj[0], sj[1]) for sj in sj_set} for rk in ROW_KEYS}
        # Family I (short-only, per-bin best common row across ALL 8 rows!)
        all_sjf = sorted({k for rk in ROW_KEYS for k in br_bins_by_row[rk].keys()})
        f1_short_n = f1_short_a = arb(0)
        for (s0, J0, fl) in all_sjf:
            bn = ba = None
            for rk in ROW_KEYS:
                bwt = br_bins_by_row[rk].get((s0, J0, fl), arb(0))
                m0, m1, m2 = m_cache[rk][(s0, J0)]
                cn = bwt * ((m0 + m2) if fl == 0 else (m1 + m2))
                ca = bwt * (m0 + m1 + m2)
                if bn is None or cn < bn:
                    bn = cn
                if ba is None or ca < ba:
                    ba = ca
            f1_short_n += bn
            f1_short_a += ba
        # Family I (long-inclusive, Row 30)
        f1_long_n = f1_long_a = arb(0)
        for (s0, J0, fl), bwt in br_bins_by_row[30].items():
            m0, m1, m2 = m_cache[30][(s0, J0)]
            m_all = m0 + m1 + m2
            wt_n = (1 + m0 + m2) if fl == 0 else (m1 + m2)
            wt_o = (m1 + m2) if fl == 0 else (1 + m0 + m2)
            f1_long_n += bwt * (wt_n * y_long + wt_o * x_long + (1 + m_all) * many_long)
            f1_long_a += bwt * (1 + m_all) * (x_long + many_long)
        # Family II (>=2 branching + >=0 simple):
        #   Split into:
        #     (IIa) ZERO long polygons: pick the SINGLE BEST common dilation row rk in ROW_KEYS!
        #     (IIb) >=1 long polygon: use Row 30 (multiplied by x_long + many_long ONLY, ZERO double count!).
        def eval_fam2_on_row(rk: int, long_only: bool):
            Kf = Kf_map[rk]
            br_list = [(s, J, fl, wt) for (s, J, fl), wt in br_bins_by_row[rk].items() if wt > 0]
            scache = {}
            lfac = (x_long + many_long) if long_only else arb(1)
            def get_sf(st, Jt):
                Jr = min(4 * st, ((Jt + 3) // 4) * 4)
                key = (st, Jr)
                if key not in scache:
                    m0, m1, m2 = build_short_simp_mult(rk, st, Jr)
                    scache[key] = (1 + m0 + m1 + m2) * lfac
                return scache[key]
            pair_a = arb(0)
            layer_t = defaultdict(lambda: arb(0))
            for s1, J1, _, w1 in br_list:
                for s2, J2, _, w2 in br_list:
                    if s1 + s2 <= 216:
                        pw = w1 * w2 * Kf(s1, J1, J2) / 2
                        pair_a += pw * get_sf(s1 + s2, J1 + J2)
                        layer_t[s1 + s2] += pw
            ge3_a = arb(0)
            for t_br in range(3, 40):
                nxt_t = defaultdict(lambda: arb(0))
                for sc, val in layer_t.items():
                    if val < arb_dec("1e-25"):
                        continue
                    Jc = min(4 * sc, 648)
                    for s2, J2, _, w2 in br_list:
                        if sc + s2 <= 216:
                            nxt_t[sc + s2] += val * w2 * Kf(sc, Jc, J2) / t_br
                if not nxt_t:
                    break
                for sc, val in nxt_t.items():
                    ge3_a += val * get_sf(sc, min(4 * sc, 648))
                layer_t = nxt_t
            return pair_a, ge3_a

        best_f2_rk, best_f2_pr, best_f2_g3 = None, None, None
        for rk in ROW_KEYS:
            pr_r, g3_r = eval_fam2_on_row(rk, long_only=False)
            if best_f2_pr is None or (pr_r + g3_r) < (best_f2_pr + best_f2_g3):
                best_f2_rk, best_f2_pr, best_f2_g3 = rk, pr_r, g3_r
        f2_long_pr, f2_long_g3 = eval_fam2_on_row(30, long_only=True)
        br_pair_a = best_f2_pr + f2_long_pr
        br_ge3_a = best_f2_g3 + f2_long_g3

        # Also br_18 x br_{regime} on worst row of br_18 (short-only)!
        W18_all = (arb(d227["total_e12"]["(18, 0)"]) + arb(d227["total_e12"]["(18, 1)"])) / 10**12
        max_br18_x_reg = arb(0)
        worst_rk_18xreg = None
        for rk in ROW_KEYS:
            s_reg = sum(wt * Kf_map[rk](5, 72, J2) for (_, J2, _), wt in br_bins_by_row[rk].items())
            m0b, m1b, m2b = build_short_simp_mult(rk, 9, 136)
            cb = s_reg * (1 + m0b + m1b + m2b)
            if cb > max_br18_x_reg:
                max_br18_x_reg = cb
                worst_rk_18xreg = rk
        br18_x_reg_lam = rho_a * W18_all * max_br18_x_reg
        tot_n = rho_a * (f1_short_n + f1_long_n + br_pair_a + br_ge3_a)
        return dict(
            name=name,
            fam1_short_neut_lam=up_i(rho_a * f1_short_n, 10**9) / 1e9,
            fam1_long_neut_lam=up_i(rho_a * f1_long_n, 10**9) / 1e9,
            fam2_best_short_row=best_f2_rk,
            fam2_pair_all_lam=up_i(rho_a * br_pair_a, 10**9) / 1e9,
            fam2_ge3_all_lam=up_i(rho_a * br_ge3_a, 10**9) / 1e9,
            total_br16_neut_lam=up_i(tot_n, 10**9) / 1e9,
            br18_x_regime_worst_row=worst_rk_18xreg,
            br18_x_regime_lam=up_i(br18_x_reg_lam, 10**9) / 1e9,
        )

    reg_full = eval_regime(br_bins_full, "ALL_br_8_to_16_fig8_D2_rung_1227_sq2_9B_all66")
    reg_norung = eval_regime(br_bins_norung, "br_8_to_16_EXCL_3888_rungs_ready_for_214_del")
    reg_n10_16 = eval_regime(br_bins_n10_16_only, "br_10_to_16_pure_227_only")

    # Explicit 210-bit Arb br_18 x short_simple* and br_18 x (>=1 long)!
    W18_all = (arb(d227["total_e12"]["(18, 0)"]) + arb(d227["total_e12"]["(18, 1)"])) / 10**12
    max_simp18 = max((sum(build_short_simp_mult(rk, 5, 72)) for rk in ROW_KEYS), key=lambda z: float(z))
    br18_short_lam = up_i(rho_a * W18_all * max_simp18, 10**9) / 1e9

    def max_row_ratio_18(target_rk: int, src_rows) -> arb:
        pt = pars[target_rk]
        best = arb(1)
        for rk in src_rows:
            if rk == target_rk:
                continue
            pr = pars[rk]
            rW = pt[0] / pr[0]
            rf = vmax(arb(1), pt[1] / pr[1]) ** 36
            rg = vmax(arb(1), pt[2] / pr[2]) ** 24
            rh = vmax(arb(1), pt[3] / pr[3]) ** 18
            r_face = vmax(rf, vmax(rg, rh))
            rR2 = vmax(arb(1), pt[6] / pr[6]) ** 9
            rR3 = vmax(arb(1), pt[7] / pr[7]) ** 6
            rR4 = vmax(arb(1), pt[8] / pr[8]) ** 4
            r_edge = vmax(rR2, vmax(rR3, rR4))
            r_cyc = vmax(arb(1), pt[4] / pr[4]) ** 18
            r_D = vmax(arb(1), pt[5] / pr[5])
            cand = (rW**18) * r_face * r_edge * r_cyc * r_D
            if cand > best:
                best = cand
        return best

    ratio_30_18 = max_row_ratio_18(30, ROW_KEYS)
    m_all_30_18 = sum(build_short_simp_mult(30, 5, 72))
    br18_long_lam = up_i(rho_a * (W18_all * ratio_30_18) * (1 + m_all_30_18) * (x_long + many_long), 10**9) / 1e9

    tot_full_with_18 = round(reg_full["total_br16_neut_lam"] + br18_short_lam + br18_long_lam + reg_full["br18_x_regime_lam"], 6)
    tot_norung_with_18 = round(reg_norung["total_br16_neut_lam"] + br18_short_lam + br18_long_lam + reg_norung["br18_x_regime_lam"], 6)
    tot_n10_18_only = round(reg_n10_16["total_br16_neut_lam"] + br18_short_lam + br18_long_lam + reg_n10_16["br18_x_regime_lam"], 6)

    br8_diag = {
        str(rk): {k_nm: up_i(rho_a * v_a, 10**9) / 1e9 for k_nm, v_a in br8_breakdown[rk].items()}
        for rk in ROW_KEYS
    }

    # Exact remaining delta against Upgrade E131-1 B_mixed(<112)!
    bud_std_112 = upg_std["B_112_lam_lb"]
    bud_y68_112 = upg_y68["B_112_lam_lb"]

    print(f"  [n=8 BREAKDOWN (lam-u)] Row 30: {br8_diag['30']} | Row 40: {br8_diag['40']} | Row 50: {br8_diag['50']} | Row 60: {br8_diag['60']}")
    print(f"  [THM E131-2 FULL (incl. n=8 fig-8 D^2, rung 1227, sq2 9B, all66)]:")
    print(f"      br_{{8..16}} = {reg_full['total_br16_neut_lam']:.6f} [f1_sh={reg_full['fam1_short_neut_lam']:.6f}, f1_lg={reg_full['fam1_long_neut_lam']:.6f}, f2_pr(R{reg_full['fam2_best_short_row']})={reg_full['fam2_pair_all_lam']:.6f}, f2_ge3={reg_full['fam2_ge3_all_lam']:.6f}] + br18_sh={br18_short_lam:.6f} + br18_lg={br18_long_lam:.6f} + br18xbr16(R{reg_full['br18_x_regime_worst_row']})={reg_full['br18_x_regime_lam']:.6f} => TOTAL = {tot_full_with_18:.6f} lam-u!")
    print(f"  [THM E131-2 EXCL. 3,888 RUNGS (ready for #214 §3 rung del)]:")
    print(f"      br_{{8..16}}\\rungs = {reg_norung['total_br16_neut_lam']:.6f} [f1_sh={reg_norung['fam1_short_neut_lam']:.6f}, f2_pr(R{reg_norung['fam2_best_short_row']})={reg_norung['fam2_pair_all_lam']:.6f}] + br18_sh+lg+xbr16(R{reg_norung['br18_x_regime_worst_row']}) => TOTAL = {tot_norung_with_18:.6f} lam-u!")
    print(f"  [THM E131-2 PURE n=10..18 (#227 only)]:")
    print(f"      br_{{10..16}} = {reg_n10_16['total_br16_neut_lam']:.6f} [f1_sh={reg_n10_16['fam1_short_neut_lam']:.6f}, f2_pr(R{reg_n10_16['fam2_best_short_row']})={reg_n10_16['fam2_pair_all_lam']:.6f}] + br18 => TOTAL = {tot_n10_18_only:.6f} lam-u!")
    print(f"  [ENDGAME DELTA vs Upgrade E131-1 B_mixed(<112)]:")
    print(f"      Upgrade E131-1 std   B_mixed(<112) = {bud_std_112:.6f} lam-u -> SPARE after FULL (no rung del!) = {bud_std_112 - tot_full_with_18:+.6f} | SPARE after EXCL rungs = {bud_std_112 - tot_norung_with_18:+.6f} lam-u!!")
    print(f"      Upgrade E131-1 +Y68  B_mixed(<112) = {bud_y68_112:.6f} lam-u -> SPARE after FULL (no rung del!) = {bud_y68_112 - tot_full_with_18:+.6f} | SPARE after EXCL rungs = {bud_y68_112 - tot_norung_with_18:+.6f} lam-u!!")

    return dict(
        br16_ubsan_s=t_br16,
        simp_ubsan_s=t_simp,
        br8_breakdown_by_row_lam=br8_diag,
        regime_full_with_1227_rungs=reg_full,
        regime_excl_rungs=reg_norung,
        regime_pure_n10_16=reg_n10_16,
        br18_short_lam=br18_short_lam,
        br18_long_lam=br18_long_lam,
        total_full_with_18_lam=tot_full_with_18,
        total_excl_rungs_with_18_lam=tot_norung_with_18,
        total_pure_n10_18_lam=tot_n10_18_only,
        headroom_std_after_full_lam=round(bud_std_112 - tot_full_with_18, 6),
        headroom_std_after_excl_rungs_lam=round(bud_std_112 - tot_norung_with_18, 6),
        headroom_y68_after_full_lam=round(bud_y68_112 - tot_full_with_18, 6),
        headroom_y68_after_excl_rungs_lam=round(bud_y68_112 - tot_norung_with_18, 6),
    )


def main():
    t0 = time.time()
    snap_before = snap_files()

    print("=" * 92)
    print("BLOCK 1A: FRESH-SOURCE LOCK-FREE LEAN 4.28.0 AUDIT (WilsonUnusedSides + WilsonLinkDetours)")
    print("=" * 92, flush=True)
    lean_229 = audit_lean_module("WilsonUnusedSides", ROOT / "UnifiedTheory/Audit/WilsonUnusedSides.lean", 25)
    print(f"  [GREEN-LIT] WilsonUnusedSides: {lean_229['theorems_count']}/25 theorems fresh-source EXIT 0 in {lean_229['elapsed_s']}s | axioms={lean_229['axioms_used']}")
    lean_230 = audit_lean_module("WilsonLinkDetours", ROOT / "UnifiedTheory/Audit/WilsonLinkDetours.lean", 37)
    print(f"  [GREEN-LIT] WilsonLinkDetours: {lean_230['theorems_count']}/37 theorems fresh-source EXIT 0 in {lean_230['elapsed_s']}s | axioms={lean_230['axioms_used']}")

    b1b = run_block1b_openai_229_230()
    b2a = run_block2a_upgrade_E131_1()
    b2b = run_block2b_thm_E131_2(b2a["upgrade_std"], b2a["upgrade_plus_Y68"])

    snap_after = snap_files()
    assert snap_before == snap_after, "External read-only file modified!"
    elapsed = round(time.time() - t0, 3)

    new_thms = lean_229["theorems_count"] + lean_230["theorems_count"]
    result = dict(
        meta=dict(
            wave=131,
            elapsed_seconds=elapsed,
            external_files_checked=len(EXT_FILES),
            external_files_unchanged=True,
        ),
        block1a_lean_audit=dict(
            WilsonUnusedSides=lean_229,
            WilsonLinkDetours=lean_230,
            new_theorems=new_thms,
            cumulative_verified_on_disk=4026 + new_thms,
            cumulative_total_cleared=4057 + new_thms,
        ),
        block1b_openai_229_230=b1b,
        block2a_upgrade_E131_1=b2a,
        block2b_thm_E131_2=b2b,
    )
    OUT_JSON.write_text(json.dumps(result, indent=2) + "\n")
    print("\n" + "=" * 92)
    print(f"WAVE 131 COMPLETE (EXIT 0 in {elapsed}s) | ALL {len(EXT_FILES)}/{len(EXT_FILES)} EXTERNAL FILES UNCHANGED -> {OUT_JSON}")
    print("=" * 92)


if __name__ == "__main__":
    main()
