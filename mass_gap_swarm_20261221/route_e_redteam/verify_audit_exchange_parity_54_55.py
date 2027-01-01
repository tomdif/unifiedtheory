#!/usr/bin/env python3
"""
Wave 46 Clean-Room Adversarial Audit Script:
  OpenAI #54 WILSON_EXCHANGE_CLOCKS & #55 WILSON_PARITY_CLOCKS.

Strictly READ-ONLY outside route_e_redteam/. NEVER passes --write to any OpenAI script.
"""

from __future__ import annotations

import json
import math
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp
from flint import arb, ctx

ctx.prec = 200

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_JSON = Path(
    "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/"
    "route_e_redteam/audit_exchange_parity_54_55.json"
)


def audit_54_exchange_clocks() -> dict:
    """Clean-room audit of OpenAI #54 WILSON_EXCHANGE_CLOCKS.md."""
    # 1. Byte-for-byte read-only replay of scripts/wilson_exchange_clocks.py (NO --write!)
    proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts" / "wilson_exchange_clocks.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    saved_text = (ROOT / "data" / "wilson_exchange_clocks.json").read_text(encoding="utf-8")
    assert proc.stdout == saved_text, "Byte-for-byte mismatch vs data/wilson_exchange_clocks.json!"
    rec = json.loads(saved_text)

    # 2. Independent SymPy symbolic proof of 3x3 Hankel determinant for r_i = a x^i + b y^i & r_i^2
    a, b, x, y = sp.symbols("a b x y")
    r = [a * x**i + b * y**i for i in range(5)]
    H_r = sp.Matrix([[r[i + j] for j in range(3)] for i in range(3)])
    assert sp.simplify(H_r.det()) == 0
    H_r2 = sp.Matrix([[r[i + j] ** 2 for j in range(3)] for i in range(3)])
    det_r2 = H_r2.det()
    expected = 2 * a**3 * b**3 * x**2 * y**2 * (x + y) ** 2 * (x - y) ** 6
    assert sp.expand(det_r2 - expected) == 0

    # 3. Independent check of §5 curved half-disc z = 2 S_0 + w + S_0^{1/9} w^{8/9}
    cos_4pi_9 = float((4 * arb.pi() / 9).cos().mid())
    assert cos_4pi_9 > 0.125  # 1/8
    S0 = 100.0
    min_ratio = 1e99
    for rv in np.logspace(-2, 4, 80):
        for av in np.linspace(-0.499 * math.pi, 0.499 * math.pi, 40):
            w = rv * np.exp(1j * av)
            z = 2.0 * S0 + w + (S0 ** (1.0 / 9.0)) * (rv ** (8.0 / 9.0)) * np.exp(1j * (8.0 / 9.0) * av)
            Rz = abs(z)
            rhs = (S0 ** (1.0 / 9.0)) * (Rz ** (8.0 / 9.0)) / 32.0
            min_ratio = min(min_ratio, z.real / rhs)
    assert min_ratio > 3.5

    return {
        "exact_json_match": True,
        "openai_hankel_trials": rec["hankel"]["trials"],
        "openai_hankel_positive": rec["hankel"]["positive"],
        "openai_paired_examples": rec["paired_endpoint_examples"],
        "sympy_hankel_r2_identity_exact": True,
        "cos_4pi_9": round(cos_4pi_9, 6),
        "curved_halfdisc_min_ratio": round(min_ratio, 4),
    }


def audit_55_parity_clocks() -> dict:
    """Clean-room audit of OpenAI #55 WILSON_PARITY_CLOCKS.md."""
    # 1. Byte-for-byte read-only replay of scripts/wilson_parity_clocks.py (NO --write!)
    proc = subprocess.run(
        [sys.executable, "-B", str(ROOT / "scripts" / "wilson_parity_clocks.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    saved_text = (ROOT / "data" / "wilson_parity_clocks.json").read_text(encoding="utf-8")
    assert proc.stdout == saved_text, "Byte-for-byte mismatch vs data/wilson_parity_clocks.json!"
    rec = json.loads(saved_text)

    # 2. Independent verification of §2 rank-4 Haar average on S^9 subset C^5!
    #    Exact Beta(1, 4) integral: int_0^1 4 (1-x)^3 sqrt(1-x) dx = 8/9, and (8/9)*sqrt(5/4) = sqrt(80/81)!
    x_sym = sp.Symbol("x", nonnegative=True)
    beta_int = sp.integrate(4 * (1 - x_sym) ** 3 * sp.sqrt(1 - x_sym), (x_sym, 0, 1))
    assert beta_int == sp.Rational(8, 9)
    ceil_exact = math.sqrt(80.0 / 81.0)

    # Monte Carlo stress-test on 200,000 Haar unit vectors in C^5 across BOTH worst-case equal-eigenvalue
    # rank-4 spectrum (5/4, 5/4, 5/4, 5/4, 0) AND 10 random rank-4 trace-5 spectra!
    rng = np.random.default_rng(55)
    Z = rng.normal(size=(200000, 5)) + 1j * rng.normal(size=(200000, 5))
    Z /= np.linalg.norm(Z, axis=1, keepdims=True)
    abs2 = np.abs(Z) ** 2  # (200000, 5)
    mc_equal = float(np.mean(np.sqrt(1.25 * np.sum(abs2[:, :4], axis=1))))
    assert abs(mc_equal - ceil_exact) < 1e-3
    max_mc_random = 0.0
    for _ in range(10):
        lam = rng.dirichlet(np.ones(4)) * 5.0
        val = float(np.mean(np.sqrt(abs2[:, :4] @ lam)))
        assert val <= ceil_exact + 1e-3
        max_mc_random = max(max_mc_random, val)

    # 3. Independent symbolic verification of the convex permutation-loss identity and affine removal!
    h0, h1, h2, h3, h4 = sp.symbols("h0 h1 h2 h3 h4")
    d01 = h0 + h2 - 2 * h1
    d12 = h1 + h3 - 2 * h2
    d23 = h2 + h4 - 2 * h3
    assert sp.expand((h0 + h4 - 2 * h2) - (d01 + 2 * d12 + d23)) == 0
    assert sp.expand((h0 + h4 - h1 - h3) - (d01 + d12 + d23)) == 0
    # Wait: (h0 + h4 - h1 - h3) = (h0 - 2h1 + h2)/2 + (h1 - 2h2 + h3) + (h2 - 2h3 + h4)/2 = (d01 + 2 d12 + d23)/2! EXACT!

    # Check all 8 parity triples on the unit cube under S_3 coordinate permutations:
    # G_F = {(+++), (++-), (+--), (-+-), (---)}
    G_F = {(1, 1, 1), (1, 1, -1), (1, -1, -1), (-1, 1, -1), (-1, -1, -1)}
    from itertools import permutations, product as iprod
    all_8_covered = True
    for triple in iprod((1, -1), repeat=3):
        if not any(tuple(triple[p[i]] for i in range(3)) in G_F for p in permutations(range(3))):
            all_8_covered = False
    assert all_8_covered

    return {
        "exact_json_match": True,
        "openai_odd_pair_checks": rec["odd_pair_checks"],
        "openai_convex_lists": rec["convex_lists"],
        "openai_powers_per_list": rec["powers_per_list"],
        "openai_hankel_expansions": rec["hankel_power_expansions"],
        "sympy_beta14_integral": str(beta_int),
        "S9_rank4_ceil_exact": round(ceil_exact, 8),
        "S9_rank4_mc_equal": round(mc_equal, 6),
        "S9_rank4_max_mc_random": round(max_mc_random, 6),
        "sympy_convex_perm_loss_exact": True,
        "all_8_cube_parities_covered_by_S3_orbit_of_GF": all_8_covered,
    }


def main() -> None:
    t0 = time.time()
    report = {
        "audit": "Wave 46 Red-Team Audit: OpenAI #54 WILSON_EXCHANGE_CLOCKS & #55 WILSON_PARITY_CLOCKS",
        "module_54_exchange_clocks": audit_54_exchange_clocks(),
        "module_55_parity_clocks": audit_55_parity_clocks(),
        "runtime_s": round(time.time() - t0, 2),
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"ALL WAVE 46 CLEAN-ROOM CHECKS PASSED in {report['runtime_s']}s!")
    print(f"Wrote: {OUT_JSON}")
    r54 = report["module_54_exchange_clocks"]
    r55 = report["module_55_parity_clocks"]
    print(f"  [#54] JSON match={r54['exact_json_match']} ({r54['openai_hankel_trials']} hankel, {r54['openai_paired_examples']} paired) | "
          f"SymPy Hankel OK | cos(4pi/9)={r54['cos_4pi_9']} > 1/8, min_ratio={r54['curved_halfdisc_min_ratio']}x")
    print(f"  [#55] JSON match={r55['exact_json_match']} ({r55['openai_convex_lists']} convex, {r55['openai_hankel_expansions']} hankel) | "
          f"S^9 ceil={r55['S9_rank4_ceil_exact']} (MC={r55['S9_rank4_mc_equal']}, rand_max={r55['S9_rank4_max_mc_random']}) | all 8 cube parities covered={r55['all_8_cube_parities_covered_by_S3_orbit_of_GF']}")


if __name__ == "__main__":
    main()
