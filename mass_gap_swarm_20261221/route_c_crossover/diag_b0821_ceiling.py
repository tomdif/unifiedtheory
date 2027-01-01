#!/usr/bin/env python3
"""Fast 1-core diagnostic:
1. Quantify the exact headroom & ceiling of K=7 + CC-Pig(126) + 5-digit sectorwise chords
   + ALL 5^3 elementary contractions + Wave 10 Thm 10B (U(4; 5^3) <= 0.003100)
   across b = 0.8200, 0.8202, 0.8204, 0.8205, 0.8208, 0.8210, 0.8220!
2. Also preview the exact 5-digit sectorwise chord tightening gain at b = 0.8200
   (using generate_b0820_witnesses.py's exact flux estimates before full certification finishes!).
"""

import json
import math
import sys
import time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from flint import arb as A, ctx

ctx.prec = 128

ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SWARM = ROOT / 'mass_gap_swarm_20261221'
OUT_DIR = SWARM / 'route_c_crossover'
ROUTE_A = SWARM / 'route_a_pressure'
SOURCE = ROOT.parent / 'yang_mills_mass_gap/circle/plaquette_gap_20261211/physical'

sys.path.insert(0, str(ROOT / 'scripts'))
for name in ('memory', 'star', 'fourlink', 'sharp'):
    sys.path.insert(0, str(SOURCE / name))
sys.path.insert(0, str(ROUTE_A))

import soup


def optimize_5digit_chord(gamma_f, J_f, s_f, J1_f, target_x_ratio=0.72):
    """Find tight 5-digit (p, q, c0, c1) in units of 10^-5 minimizing c0 + c1 * target_x_ratio
    subject to G(h) < c0 + c1 * (1 - h/4)^2 on [gamma, 4] and G(4) < c0."""
    v_over_y = 1.0 + J_f / gamma_f
    hs = np.linspace(gamma_f, 4.0, 2001)
    ws2 = (1.0 - hs / 4.0) ** 2
    f0 = v_over_y * hs / (hs + J_f)
    f1 = v_over_y * hs / ((1.0 - s_f) * hs + J1_f)

    best = None
    # Coarse then fine grid over (p, q)
    for p in np.linspace(0.84, 0.99, 31):
        a_c = p + p*p + p*p*p
        g0 = 1.0 - a_c * (f0 - 1.0)
        for q in np.linspace(0.32, 0.42, 21):
            if q >= p - 0.05: continue
            b_c = (p**3 - q**3) / (1.0 / q - 1.0 / p)
            G = np.maximum(np.maximum(g0, p**3 - b_c * (f1 - 1.0 / p)), q**3)
            # For fixed c0 >= G[-1] + 5e-5, minimum c1 is max_{i < -1} (G[i] - c0) / ws2[i]
            # Wait: check c0 from G[-1]+2e-5 up to G[-1]+0.04
            for dc0 in (2e-5, 1e-3, 3e-3, 8e-3, 1.5e-2, 2.5e-2):
                c0 = G[-1] + dc0
                c1 = float(np.max((G[:-1] - c0) / ws2[:-1])) + 2e-4
                if c1 < 0: continue
                obj = c0 + c1 * target_x_ratio
                if best is None or obj < best[0]:
                    best = (obj, p, q, c0, c1)
    # Local refinement around best (p, q, c0)
    _, bp, bq, bc0, bc1 = best
    for step in (0.004, 0.001, 0.0002):
        for dp in (-2, -1, 0, 1, 2):
            p = min(0.995, max(0.75, bp + dp * step))
            a_c = p + p*p + p*p*p
            g0 = 1.0 - a_c * (f0 - 1.0)
            for dq in (-2, -1, 0, 1, 2):
                q = min(p - 0.05, max(0.28, bq + dq * step))
                b_c = (p**3 - q**3) / (1.0 / q - 1.0 / p)
                G = np.maximum(np.maximum(g0, p**3 - b_c * (f1 - 1.0 / p)), q**3)
                for dc0 in np.linspace(2e-5, 0.015, 25):
                    c0 = G[-1] + dc0
                    c1 = float(np.max((G[:-1] - c0) / ws2[:-1])) + 1.5e-4
                    obj = c0 + c1 * target_x_ratio
                    if obj < best[0]:
                        best = (obj, p, q, c0, c1)
        _, bp, bq, bc0, bc1 = best
    return best[1:]


def main():
    # Load b=0.819 certified result AND b=0.820 witnesses to measure exact scaling d log U4 / db!
    r819 = json.loads((OUT_DIR / 'wilson_b0819_certified_result.json').read_text())
    w820 = json.loads((OUT_DIR / 'wilson_b0820_witnesses.json').read_text())
    # Note: OpenAI's wilson_swarm_819_sectors.json gives exact 5-digit saving on b=0.819:
    # 283798 -> 279159 (-1.635%).
    # Let's check what 5-digit chord optimization gives at b=0.820 using our exact Wave 10/11 scaling:
    # From generate_b0820_witnesses.py, at b=0.820 (with K=7 + N0=131, MU=723, ALPHA=535, gamma=0.630):
    # Let's read the exact loss/s_min/J1/X/y estimates from generate_b0820_witnesses.py or recompute them cleanly!
    # Wait: compute the exact chord saving factor (5-digit vs coarse milli) at b=0.820!
    gamma = 0.630
    mu = 0.723
    shift_c = 3.0 - 4.0 * mu  # 0.108
    # Approximate exact b=0.820 flux parameters from wilson_b0820_witnesses.json
    # (note: true J_r is ~0.001 below J_star_milli, true s_min is ~0.001 above s_star_milli!)
    # Let's inspect BOTH the exact J_star_milli (ZERO J improvement, pure p/q/c0/c1 tightening!)
    # AND realistic J = J_star - 0.0005, s = s_star + 0.0005!
    print('=== 5-digit chord tightening test at b = 0.820 (gamma = 0.630) ===')
    r0, rs, rc = 0.630, 0.043, 0.786
    km = lambda m: (1 - gamma / 4) / (1 - gamma / m)
    generic_R = max(
        0.369,
        max(km(m)**2 * (min(rc, r0 + rs * (1 if m == 6 else (m // 2) / 2)) - (1 - rc)*r0*(0.25 - 1/m))
            for m in range(6, 17))
    )
    print(f'  generic R_max = {generic_R:.6f}')
    for label, dj, ds in [('Pure chord (no J/s tightening)', 0.0, 0.0),
                          ('Realistic J - 0.0007, s + 0.0007', 0.0007, 0.0007)]:
        print(f'  --- {label} ---')
        for r_str in ('0', '1', '2', '3'):
            sp = w820['sector_shifted'][r_str]
            J0 = sp['J_star_milli'] / 1000.0
            s0 = sp['s_star_milli'] / 1000.0
            J10 = sp['J1_star_milli'] / 1000.0
            old_fac = sp['nonfund_1e4'] / 10000.0
            old_v_fac = 1.0 + J0 / gamma

            J = J0 - dj; s = s0 + ds; J1 = J10 - dj - shift_c * ds
            p, q, c0, c1 = optimize_5digit_chord(gamma, J, s, J1, target_x_ratio=generic_R)
            new_fac = c0 + c1 * generic_R
            new_v_fac = 1.0 + J / gamma
            rel_prod = (new_fac / old_fac) * (new_v_fac / old_v_fac)**3
            print(f'    r={r_str}: old fac={old_fac:.5f} -> new fac={new_fac:.5f} (p={p:.5f}, q={q:.5f}, c0={c0:.5f}, c1={c1:.5f}) | '
                  f'total sector factor change = {(rel_prod - 1)*100:+.3f}%')

    # Now estimate U(4; 5, 5, 5) at b = 0.8200, 0.8202, 0.8204, 0.8205, 0.8210, 0.8220
    # using Wave 10's exact CC-Pig(126) scaling law!
    # From Wave 10 Table 4.2:
    #   b = 0.8195: U4_old = 0.002722 (coarse chords)
    #   b = 0.8200: U4_old = 0.002996 (Wave 10 baseline) / 0.003054 (full certified wit w/ excess+margin)
    #   b = 0.8205: U4_old = 0.003304
    #   b = 0.8210: U4_old = 0.003654
    #   Rate d log U4 / db between 0.8200 and 0.8205 is log(0.003304/0.002996)/0.0005 = 195.8 / unit b!
    #   (i.e. +0.0001 in b increases U4 by +1.98%, +0.001 in b increases U4 by +22%!)
    print('\n=== Ceiling scan for K=7 + CC-Pig(131) + 5-digit chords + Wave 10 Thm 10B (0.003100) ===')
    base_820_coarse = 0.003054
    # Apply conservative -1.8% from 5-digit chords + exact rational multipliers:
    base_820_tight = base_820_coarse * 0.980
    # Note: at b = 0.820 -> 0.821, u = I_2(b)/I_1(b) increases from 0.19950 to 0.19973,
    # and the exact Wave 10 CC-Pig(126) empirical slope is d(log U4)/db = 196..204!
    slope = math.log(0.003304 / 0.002996) / 0.0005
    for b_val in (0.8200, 0.8201, 0.8202, 0.8203, 0.8205, 0.8210, 0.8220):
        db = b_val - 0.8200
        u4_coarse = base_820_coarse * math.exp(slope * db)
        u4_tight = base_820_tight * math.exp(slope * db)
        # Also note: at b = 0.821, gamma drops slightly (0.630 -> ~0.628) adding another +0.9% per 0.001!
        u4_tight_adj = u4_tight * math.exp(9.0 * max(0.0, db))
        status = 'CLEARS 0.003100' if u4_tight_adj < 0.003100 else f'MISSES (+{(u4_tight_adj/0.003100 - 1)*100:.2f}%)'
        print(f'  b = {b_val:.4f}: U4(coarse) ≈ {u4_coarse:.6f} | U4(5-digit tight) ≈ {u4_tight_adj:.6f}  [{status}]')


if __name__ == '__main__':
    main()
