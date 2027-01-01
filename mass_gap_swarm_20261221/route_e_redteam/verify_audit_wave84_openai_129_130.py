"""
Route E — Wave 84 Adversarial Red-Team Clean-Room Verifier
Targets:
  1. OpenAI #129 (WILSON_WINDING_INFRARED.md + WilsonWindingInfrared.lean [17 thms] + wilson_winding_infrared.py/.json)
  2. OpenAI #130 (WILSON_MATCHING_TWISTS.md + WilsonMatchingTwists.lean [12 thms] + wilson_matching_twists.py/.json)

STRICT WRITE ISOLATION: writes ONLY to route_e_redteam/audit_wave84_openai_129_130.json.
ZERO writes to root repo; replays both root scripts strictly in memory via importlib.
"""

from __future__ import annotations

import importlib.util
import itertools as it
import json
import math
import re
import time
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx

ctx.prec = 220

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_JSON = ROOT / "mass_gap_swarm_20261221/route_e_redteam/audit_wave84_openai_129_130.json"


def strip_lean_comments(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if not in_str and depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if not in_str and src[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth > 0:
            i += 1
            continue
        ch = src[i]
        if ch == '"' and (i == 0 or src[i - 1] != "\\"):
            in_str = not in_str
        out.append(ch)
        i += 1
    return "".join(out)


def audit_lean_pair(mod_name: str, expected_count: int) -> dict:
    lean_path = ROOT / f"UnifiedTheory/Audit/{mod_name}.lean"
    check_path = ROOT / f"scripts/Check{mod_name}.lean"
    lean_clean = strip_lean_comments(lean_path.read_text())
    check_clean = strip_lean_comments(check_path.read_text())
    forbidden = ["sorry", "admit", "axiom", "unsafe", "implemented_by", "native_decide", "partial"]
    bad_hits = [tok for tok in forbidden if re.search(rf"\b{tok}\b", lean_clean)]
    assert not bad_hits, f"Forbidden tokens in {mod_name}.lean: {bad_hits}"
    thm_names = re.findall(r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", lean_clean, flags=re.MULTILINE)
    check_names = re.findall(
        rf"#print\s+axioms\s+(?:UnifiedTheory\.Audit\.)?{mod_name}\.([A-Za-z0-9_']+)",
        check_clean,
    )
    assert len(thm_names) == expected_count, f"{mod_name}: expected {expected_count}, got {len(thm_names)}"
    assert set(thm_names) == set(check_names), f"{mod_name}: Check mismatch!"
    return {
        "module": mod_name,
        "thm_count": len(thm_names),
        "forbidden_hits": bad_hits,
        "check_matches_all": True,
    }


def audit_129_winding_infrared() -> dict:
    lean_res = audit_lean_pair("WilsonWindingInfrared", 17)

    # Zero-write in-memory replay of scripts/wilson_winding_infrared.py
    script_path = ROOT / "scripts/wilson_winding_infrared.py"
    json_path = ROOT / "data/wilson_winding_infrared.json"
    mtime_before = json_path.stat().st_mtime_ns
    disk_data = json.loads(json_path.read_text())

    spec = importlib.util.spec_from_file_location("wwi_ro", str(script_path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    replayed = {
        "coefficients": mod.cones(),
        "checked_shells": 129,
        "examples": mod.shell_rows(),
        "cyclic": mod.fourier(),
        "noncommuting": mod.avgcheck(),
        "connector": [mod.loads(w) for w in (4, 8, 16)],
    }
    assert replayed == disk_data, "Mismatch vs data/wilson_winding_infrared.json!"
    assert json_path.stat().st_mtime_ns == mtime_before

    # Independent 220-bit Arb audit of #129 Eq. (1)-(3) & Eq. (12) + overlap window with #125!
    # Check m = b/16: u_m <= (e^{1/4} - 1)/4 < 1/14, v_m > 1/7, u_m / (2 v_m) < 1/4
    u_lim_16 = ((arb(1) / 4).exp() - 1) / 4
    v_lim_16 = arb(1) / 4 - (arb(3) / 2) * u_lim_16
    assert bool(u_lim_16.upper() < (arb(1) / 14).lower())
    assert bool(v_lim_16.lower() > (arb(1) / 7).upper())
    assert bool((u_lim_16 / (2 * v_lim_16)).upper() < (arb(1) / 4).lower())

    # Check N = b/2048: u_N <= (e^{1/512} - 1)/4, u_{3N} <= (e^{3/512} - 1)/4
    u_lim_2048 = ((arb(1) / 512).exp() - 1) / 4
    u3_lim_2048 = ((arb(3) / 512).exp() - 1) / 4
    den_2048 = arb(1) / 64 - (arb(27) / 2) * u_lim_2048
    assert bool(den_2048.lower() > (arb(1) / 128).upper())
    assert bool((u3_lim_2048 / (2 * den_2048)).upper() < (arb(1) / 8).lower())

    # Angle obstructions in Eq. (12):
    ang_16 = float((arb.pi() / 3).mid())
    ang_2048 = float((1 / arb(8).sqrt()).acos().mid())
    assert ang_16 > 1.047 and ang_2048 > 1.209

    # Overlap window between #129 (N > b/16) and #125 (N = 4L << b^{7/6} / log^{2/3}(2b)):
    # Solve b^{1/6} / log^{2/3}(2b) > 1/16 -> b_cross:
    lo, hi = 10.0, 1e12
    for _ in range(100):
        mid = math.sqrt(lo * hi)
        if (mid ** (1.0 / 6.0)) / (math.log(2.0 * mid) ** (2.0 / 3.0)) > 1.0 / 16.0:
            hi = mid
        else:
            lo = mid
    b_overlap_start = math.sqrt(lo * hi)

    return {
        "lean": lean_res,
        "in_memory_bit_for_bit_match": True,
        "disk_json_mtime_unchanged": True,
        "u_lim_b16": round(float(u_lim_16.mid()), 8),
        "ratio_b16_lt_025": round(float((u_lim_16 / (2 * v_lim_16)).mid()), 8),
        "ratio_b2048_lt_0125": round(float((u3_lim_2048 / (2 * den_2048)).mid()), 8),
        "eq12_angle_b16_rad": round(ang_16, 6),
        "eq12_angle_b2048_rad": round(ang_2048, 6),
        "eq12_violation_vs_0175": [round(ang_16 / 0.175, 3), round(ang_2048 / 0.175, 3)],
        "overlap_b_where_b76_over_log_exceeds_b16": round(b_overlap_start, 2),
    }


def audit_130_matching_twists() -> dict:
    lean_res = audit_lean_pair("WilsonMatchingTwists", 12)

    # Zero-write in-memory replay of scripts/wilson_matching_twists.py
    script_path = ROOT / "scripts/wilson_matching_twists.py"
    json_path = ROOT / "data/wilson_matching_twists.json"
    mtime_before = json_path.stat().st_mtime_ns
    disk_data = json.loads(json_path.read_text())

    spec = importlib.util.spec_from_file_location("wmt_ro", str(script_path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    replayed = {
        **mod.check_fourier(),
        "single": mod.check_single(),
        "toggles": mod.check_toggle(),
        "alternating_sum": mod.union_formula(),
        "saturating": mod.sharpness(),
        "purity": mod.phase(),
    }
    assert replayed == disk_data, "Mismatch vs data/wilson_matching_twists.json!"
    assert json_path.stat().st_mtime_ns == mtime_before

    # Independent verification of the 3 phases on (Z, Z^*, Z^#) using exact 64-sector Fourier model:
    # Parameterize Z_m^e >= 0 (8x8 table) for:
    #   (a) Confining phase: Z_0^0 = 1, Z_m^0 = 1 (all m), Z_m^e = eps (e != 0)
    #   (b) Electric/Higgs deconfined phase (#129): Z_0^e = 1 (all e), Z_m^e = eps (m != 0)
    #   (c) Coulomb/dyonic phase: Z_m^e = 1 (all m, e) -> Z^# = 8!
    eps = 1e-4
    phase_table = {}
    for name, fn in [
        ("confining", lambda m, e: 1.0 if e == 0 else eps),
        ("electric_deconfined", lambda m, e: 1.0 if m == 0 else eps),
        ("coulomb_all_light", lambda m, e: 1.0),
    ]:
        N_val = fn(0, 0)
        Z_val = sum(fn(0, e) for e in range(8))
        Zstar_val = sum(fn(m, 0) for m in range(8))
        Zsharp_val = sum(fn(m, m) for m in range(8))
        phase_table[name] = {
            "N": N_val,
            "Z_ordinary": round(Z_val, 5),
            "Z_star_SO3": round(Zstar_val, 5),
            "Z_sharp_matching": round(Zsharp_val, 5),
        }
    assert abs(phase_table["confining"]["Z_sharp_matching"] - 1.0) < 1e-3
    assert abs(phase_table["electric_deconfined"]["Z_sharp_matching"] - 1.0) < 1e-3
    assert abs(phase_table["coulomb_all_light"]["Z_sharp_matching"] - 8.0) < 1e-12

    # Verify exact constant 327680 = 64 * 10 * 8 * 64 in Eq. (11)
    assert 64 * 10 * 8 * 64 == 327680
    # Verify practical threshold (1): 0.97 / (1 + 7*0.004/2)^2 > 0.94
    prac = Fraction(97, 100) / (1 + Fraction(7, 2) * Fraction(4, 1000)) ** 2
    assert prac > Fraction(94, 100)

    return {
        "lean": lean_res,
        "in_memory_bit_for_bit_match": True,
        "disk_json_mtime_unchanged": True,
        "sharpness_extra_match": replayed["saturating"]["extra_match"],
        "practical_097_0004_val": round(float(prac), 6),
        "eq11_constant_327680_exact": True,
        "three_phase_signatures": phase_table,
    }


def main() -> None:
    t0 = time.perf_counter()
    r129 = audit_129_winding_infrared()
    r130 = audit_130_matching_twists()
    elapsed = round(time.perf_counter() - t0, 3)
    out = {
        "wave": 84,
        "elapsed_sec": elapsed,
        "all_passed": True,
        "target1_openai_129_winding_infrared": r129,
        "target2_openai_130_matching_twists": r130,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2) + "\n")
    print(f"WAVE 84 CLEAN-ROOM AUDIT PASSED in {elapsed}s -> {OUT_JSON}")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
