#!/usr/bin/env python3
"""Wave 11 — 5-Digit (10^-5) Sectorwise Chord Tightening & Combined 3-Clock Bridge
Propagation on the Certified b = 0.820 (41/50) Path Record.

Follows the exact rational + 160-bit Arb discipline of OpenAI's
scripts/wilson_swarm_819_sectors.py and scripts/wilson_swarm_bridge.py, applied to our
fully certified b = 0.820 path budgets (wilson_b0820_certified_result.json) together with
ALL 12 elementary 5^3 contraction families and exact unrounded rational multipliers.

Strictly writes ONLY inside route_c_crossover/.
"""

import argparse
from fractions import Fraction as F
import inspect
import json
import math
from pathlib import Path
import subprocess
import sys
import time
import numpy as np
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError('Run without -O so all rigorous assertions are active!')

ROOT = Path('/Users/thomasdifiore/unifiedtheory')
SWARM = ROOT / 'mass_gap_swarm_20261221'
OUT_DIR = SWARM / 'route_c_crossover'
ROUTE_A_DIR = SWARM / 'route_a_pressure'
SOURCE = ROOT.parent / 'yang_mills_mass_gap/circle/plaquette_gap_20261211/physical'

WITNESS_PATH = OUT_DIR / 'wilson_b0820_witnesses.json'
CERT_PATH = OUT_DIR / 'wilson_b0820_certified_result.json'
TIGHT_JSON = OUT_DIR / 'wilson_b0820_tight_sectors_result.json'
TIGHT_LEAN = OUT_DIR / 'CheckWilsonStrongB0820Tight.lean'

DEN = 10**8


def arb_q(q):
    return A(q.numerator) / A(q.denominator)


def up(x, digits=8):
    return int((x * A(10)**digits).upper().ceil().unique_fmpz())


def down(x, digits=8):
    return int((x * A(10)**digits).lower().floor().unique_fmpz())


def character(k, x):
    return A(0) if x.is_zero() else x.bessel_i(k + 1) / x.bessel_i(1)


def check_modes_820(beta, w, cells=4096):
    """160-bit Arb mode check on 4,096 cells with exact zero-mode value 0 at i=0."""
    ctx.prec = 160
    constants = w['mode_constants']
    slopes = w['mode_slopes']
    end = 4 * beta
    c2 = A(0)
    for i in range(cells):
        lo = end * i / cells
        hi = end * (i + 1) / cells
        bound = 4 * character(1, hi)**2 / (1 + 3 * c2)
        for a, b in zip(constants, slopes):
            assert bound < (A(a) + b * lo**2) / 1000
        c2 = character(2, hi)
    j2_cap = F(w['mode_j2_cap_milli'], 1000)
    assert end < 6 and 9 * c2**2 / (1 + 3 * c2) < arb_q(j2_cap)
    mu1 = character(1, end)
    r0 = F(w['mode_r_base_milli'], 1000)
    rs = F(w['mode_r_step_milli'], 1000)
    rc = F(w['mode_r_cap_milli'], 1000)
    assert constants[4] == w['mode_r_cap_milli'] and slopes[4] == 0
    assert r0 + 2 * rs <= rc and r0 + 4 * rs >= rc
    for h, (a, b) in enumerate(zip(constants, slopes)):
        field = beta**2 * (4 + h*(h - 1) + 2*h*(4 - h)*mu1 + (4 - h)*(3 - h)*mu1**2)
        assert (A(a) + b * field) / 1000 < arb_q(r0 + rs * h)
    return cells, r0, rs, rc, j2_cap


def check_chords_5digit(gamma_q, J_q, s_q, J1_q, p_q, q_q, c0_q, c1_q, cells=8192):
    """160-bit Arb chord envelope check on 8,192 cells with exact endpoint 4 on final cell."""
    ctx.prec = 160
    g = arb_q(gamma_q)
    J = arb_q(J_q); s = arb_q(s_q); J1 = arb_q(J1_q)
    p = arb_q(p_q); q = arb_q(q_q); c0 = arb_q(c0_q); c1 = arb_q(c1_q)
    assert 0 < q < p < 1 and c0 >= q**3
    a_c = p + p**2 + p**3
    b_c = (p**3 - q**3) / (1 / q - 1 / p)
    v_over_y = 1 + J / g

    def G_val(h):
        f0 = v_over_y * h / (h + J)
        f1 = v_over_y * h / ((1 - s) * h + J1)
        return max(1 - a_c * (f0 - 1), p**3 - b_c * (f1 - 1 / p), q**3)

    assert G_val(A(4)) < c0
    for i in range(cells):
        lo = g + (4 - g) * i / cells
        if i == cells - 1:
            w = A(0)
        else:
            hi = g + (4 - g) * (i + 1) / cells
            w = max(A(0), (1 - hi / 4).lower())
        assert G_val(lo) < c0 + c1 * (w * w)
    return cells


def exact_rational_residuals(gamma_q, r0, rs, rc, j2_cap, loops8_classes):
    """Exact unrounded rational residual multipliers R_class for generic & ALL 12 contracted classes."""
    r1 = r0 + rs
    km2 = lambda m: ((1 - gamma_q / 4) / (1 - gamma_q / m))**2

    generic = [j2_cap]
    for m in range(6, 17):
        hm = F(1) if m == 6 else F(m // 2, 2)
        res = min(rc, r0 + rs * hm) - (1 - rc) * r0 * (F(1, 4) - F(1, m))
        generic.append(km2(m) * res)
    R_gen = max(generic)

    spec = dict(
        straight5=km2(5) * (r0 + 4 * r0**2) / 5,
        six_bent=km2(6) * r0 * (1 + rc) / 2,
        six_rect=km2(6) * (r0 + F(2, 3) * rs - (1 - rc) * r0 * F(18, 36)),
        six_lbent=km2(6) * (r0 + F(2, 3) * rs - (1 - rc) * r0 * F(14, 36)),
        two_plaq=km2(8) * r1 * (1 + rc) / 2,
        seven_a=km2(7) * r0 * (15 + 34 * rc) / 49,
        seven_b=km2(7) * (r0 + F(2, 7) * rs - (1 - rc) * r0 * F(32, 49)),
        eight_classes=[
            km2(8) * (r0 + F(sum(cls['h_vals']), 8) * rs - (1 - rc) * r0 * F(cls['ncf'], 64))
            for cls in loops8_classes
        ],
        six_plaq_bent=km2(10) * (r0 + F(4, 10) * rs - (1 - rc) * r0 * F(66, 100)),
        six_plaq_rect=km2(10) * (r0 + F(8, 10) * rs - (1 - rc) * r0 * F(66, 100)),
        six_plaq_lbent=km2(10) * (r0 + F(8, 10) * rs - (1 - rc) * r0 * F(62, 100)),
        three_plaq=km2(12) * r1 * (1 + 2 * rc) / 3,
        five_plaq=km2(9) * (r0 + F(4, 9) * rs - (1 - rc) * r0 * F(60, 81)),
        five_five=km2(10) * r0 * (1 + 9 * rc) / 10,
    )
    for k, v in spec.items():
        if isinstance(v, list):
            assert all(x < R_gen for x in v)
        else:
            assert v < R_gen
    return R_gen, spec


def propose_5digit_chord(gamma_f, J_f, s_f, J1_f, eff_R_f):
    """Numerical proposal of 5-digit integers (p, q, c0, c1) in units of 10^-5 minimizing
    c0 + c1 * eff_R_f; ONLY 160-bit Arb verification enters acceptance!"""
    v_over_y = 1.0 + J_f / gamma_f
    hs = np.linspace(gamma_f, 4.0, 4097)
    ws2 = (1.0 - hs / 4.0)**2
    f0 = v_over_y * hs / (hs + J_f)
    f1 = v_over_y * hs / ((1.0 - s_f) * hs + J1_f)

    def best_c0_c1(p, q):
        a_c = p + p*p + p*p*p
        b_c = (p**3 - q**3) / (1.0 / q - 1.0 / p)
        G = np.maximum(np.maximum(1.0 - a_c * (f0 - 1.0), p**3 - b_c * (f1 - 1.0 / p)), q**3)
        c0_min = max(G[-2], G[-1], q**3) + 1.5e-5
        best_loc = None
        for dc0 in np.linspace(0.0, 0.012, 31):
            c0 = c0_min + dc0
            # Left endpoint against right-end quadratic cell margin (excluding final cell where ws2[-1]=0, checked by G[-2] < c0):
            c1 = float(np.max((G[:-2] - c0) / ws2[1:-1])) + 8e-5
            if c1 < 0: continue
            obj = c0 + c1 * eff_R_f
            if best_loc is None or obj < best_loc[0]:
                best_loc = (obj, c0, c1)
        return best_loc

    best = None
    for p in np.linspace(0.84, 0.99, 31):
        for q in np.linspace(0.32, 0.42, 21):
            if q >= p - 0.05: continue
            loc = best_c0_c1(p, q)
            if loc and (best is None or loc[0] < best[0]):
                best = (loc[0], p, q, loc[1], loc[2])
    _, bp, bq, _, _ = best
    for step in (0.003, 0.0008, 0.00015):
        for dp in (-2, -1, 0, 1, 2):
            p = min(0.996, max(0.75, bp + dp * step))
            for dq in (-2, -1, 0, 1, 2):
                q = min(p - 0.05, max(0.28, bq + dq * step))
                loc = best_c0_c1(p, q)
                if loc and loc[0] < best[0]:
                    best = (loc[0], p, q, loc[1], loc[2])
        _, bp, bq, _, _ = best
    _, p, q, c0, c1 = best
    return (int(round(p * 10**5)), int(round(q * 10**5)),
            int(math.ceil(c0 * 10**5)), int(math.ceil(c1 * 10**5)))


# ============================================================================
# COMBINED 160-BIT ARB BRIDGE + ORDER-LIFT PROPAGATOR (ZERO-COMPACTNESS)
# ============================================================================

def Y_arb(x):
    return (-x).exp().log1p()

def h_arb(v, x):
    return v * Y_arb(x) - Y_arb(v * x)

def inv_h_lower(v, rhs):
    assert v > 1 and rhs > 0
    lo, hi = A(0), A(1024)
    for _ in range(72):
        mid = (lo + hi) / 2
        if h_arb(v, mid) > rhs:
            lo = mid
        else:
            hi = mid
    assert lo > 0 and h_arb(v, lo) > rhs
    return lo

def plain_arb(t, s, z, targets):
    for k in targets:
        assert t < s < k
        z = inv_h_lower(A(s) / t, h_arb(A(k) / t, z))
    return z

def bridge_ceiling(a, t, s, sides, old, rho):
    p, q = sides
    assert a < t < s <= p and s <= q
    z1 = plain_arb(a, t, old, [p])
    alpha = A(a) / t
    B = (alpha * h_arb(A(q) / a, z1)).upper()
    y = (B / (1 - alpha)).upper()
    w = A(s - t) / (s - a)
    for _ in range(14):
        y = (B + alpha * ((y.expm1() ** w) * (rho ** (1 - w))).log1p()).upper()
    return y.expm1().upper()

def bridge_credit(a, u, t, s, k, rho, C, end):
    """Exact 160-bit Arb WILSON_SWARM_BRIDGE Eq. (4) & (5) credit with whole-ball h_sigma(-log rho)."""
    assert a < u < t < s < k and 0 < rho < 1 and C > 0
    v = A(u) / t
    base = (A(t) / s * (Y_arb(v * end) - v * Y_arb(end))).lower()
    if base <= 0:
        return A(0)
    S = base.expm1().lower()
    d = A(s - u) / (u - a)
    for _ in range(3):
        S = (base + (A(u) / s) * (S * (S / C) ** d).log1p()).expm1().lower()
    sigma, e = A(k) / s, A(k - s) / (u - a)
    cap = h_arb(sigma, -rho.log()).lower()
    x0 = (rho ** (-A(u - a) / s)).lower()
    x = C / S
    if x <= x0:
        return cap
    if not (x > x0 and sigma * d * (d + 1) * x ** e > (d + e) * (d + e + 1)):
        return A(0)
    f = x ** (-d) * (sigma - x ** (-e))
    slope = x ** (-d - 1) * ((d + e) * x ** (-e) - sigma * d)
    if not (slope < 0 and f > 0 and f + slope * (x0 - x) <= x0 ** (-d) * (sigma - x0 ** (-e))):
        return A(0)
    return min(cap, (S * f / (1 + rho)).lower())

def bridge_change(t, s, k, z, sides, history):
    a, old = history[t]
    u = max(a + 1, min(t - 1, (4 * t + 2) // 5))
    v, w = A(s) / t, A(k) / t
    rhs = h_arb(w, z).upper()
    best = rhs
    for den in (1200, 6000, 25000):
        rho = A(1) / den
        C = bridge_ceiling(a, t, s, sides, old, rho)
        for step in (16, 64, 256):
            end = z + A(1) / step
            gain = bridge_credit(a, u, t, s, k, rho, C, end)
            bound = max(h_arb(w, end).upper(), (rhs - v * gain).upper())
            best = min(best, bound)
    return inv_h_lower(v, best)

def initial_lift(seed, k):
    z1 = inv_h_lower(A(5) / 4, A(k) / 4 * seed.log1p())
    return plain_arb(4, 5, z1, [k, k])

def round_ratio(num):
    q, r = divmod(num, 100)
    return q + int(r > 50 or (r == 50 and q % 2 == 1))

def propagate_super_bridge(units_1e8, pref=(8, 9, 11, 12, 14, 16, 17, 19),
                           r_opt=1.62, offset=100, stop_cr=140, terminal=1800, n_sub=24):
    """Super-Bridge 160-bit Arb Zero-Compactness Propagator combining:
    1. Agent 1 Wave 10 Theorem 10B Fixed-Clock Order-Lift at (t=4, s=5->7) + extra cube 6,
    2. Agent 1 Wave 8 n_sub=24 multi-subinterval supremum + dual (t, zm), (t+1, zm*(t+1)/t) history,
    3. OpenAI WILSON_SWARM_820 whole-ball h_sigma(-log rho) fix,
    4. OpenAI WILSON_SWARM_BRIDGE Eq. (4) 3-step S-iteration keeping D(s),
    5. OpenAI WILSON_SWARM_BRIDGE §4 offset-D schedule to T=1800 (z > 15, c_tail = 3.003),
    with 100% Case B frozen-axis & Case C partial-growth rectangle checks!"""
    ctx.prec = 160
    if str(ROUTE_A_DIR) not in sys.path:
        sys.path.insert(0, str(ROUTE_A_DIR))
    import wave8_3clock_extreme as w8
    # Patch wave8's arb_tangent_credit_lb in memory (NEVER modifying route_a_pressure/):
    if not getattr(w8, '_wave11_patched', False):
        src_fn = inspect.getsource(w8.arb_tangent_credit_lb)
        assert 'lam_m = (-rho.log()).lower()' in src_fn
        src_fn = src_fn.replace('lam_m = (-rho.log()).lower()', 'lam_m = -rho.log()')
        old_S = '    S_lb = val.expm1().lower()\n    if S_lb <= A(0):\n        return A(0)'
        new_S = (
            '    S_lb = val.expm1().lower()\n'
            '    if S_lb <= A(0):\n'
            '        return A(0)\n'
            '    us_rat = arb_frac(u_p, s)\n'
            '    for _ in range(3):\n'
            '        S_next = (val + us_rat * (S_lb * (S_lb / C_ub) ** d).log1p()).expm1().lower()\n'
            '        if S_next > S_lb: S_lb = S_next'
        )
        assert old_S in src_fn
        ns = dict(w8.__dict__)
        exec(src_fn.replace(old_S, new_S), ns)
        w8.arb_tangent_credit_lb = ns['arb_tangent_credit_lb']
        w8._wave11_patched = True

    seed = A(units_1e8) / 10**8
    z7 = initial_lift(seed, 7)
    z6 = initial_lift(seed, 6)
    hist = {
        6: [(4, z6), (5, (z6 * A(5) / 4).lower())],
        7: [(4, z7), (5, (z7 * A(5) / 4).lower())],
    }
    t, s, z = 4, 7, z7
    idx = 0
    used = clip_B = clip_C = 0
    while t < terminal:
        if idx < len(pref):
            k = pref[idx]
        else:
            k = min(int(round(r_opt * (t + 1))), t + 1 + offset)
            k = max(k, s + 1)
        if t + 1 == terminal:
            k = 2 * terminal
        idx += 1
        assert t + 1 <= s < k
        v, w_ord = A(s) / t, A(k) / t
        info_list = hist.get(t) if t < stop_cr else None
        used_cr = False
        z_cur = z
        for axis in range(3):
            s1, s2 = (s, s) if axis == 0 else ((k, s) if axis == 1 else (k, k))
            rhs = w8.arb_h_bin(w_ord, z_cur).upper()
            if info_list is not None:
                p = w8._select_tan_params_float(float(z_cur.lower()), t, s, k, s1, s2, info_list)
                if p is not None:
                    ih, ap, up_c, rden = p
                    ab, zb = info_list[ih]
                    phi_ub, _ = w8.arb_sup_phi_tan(
                        z_cur, t, s, k, s1, s2, ap, up_c, A(1) / rden, ab, zb, n_sub=n_sub
                    )
                    if phi_ub < rhs:
                        rhs = phi_ub
                        used_cr = True
            z_cur = w8.arb_inv_h_bin_lower(v, rhs)
        if used_cr:
            used += 1
            assert plain_arb(t, s, z, [k, k]) > z_cur, f'Case B failed at t={t}'
            clip_B += 1
            if k >= s + 2:
                for pos in range(3):
                    assert plain_arb(t, s, z, [k - int(j == pos) for j in range(3)]) > z_cur, f'Case C failed at t={t}'
                clip_C += 1
        if s < stop_cr:
            for m in range(s + 1, k + 1):
                if m not in hist:
                    zm = z_cur if m == k else plain_arb(t, s, z, [m] * 3)
                    hist[m] = [(t, zm), (t + 1, (zm * A(t + 1) / t).lower())]
        z = (z_cur * A(t + 1) / t).lower()
        t, s = t + 1, k

    assert s == 2 * t and t == terminal
    if z > 15:
        eps = F(1, 10**6)
        c_tail_1000 = 3003
        z_min_tail = 15
    elif z > 10:
        eps = F(1, 10**4)
        c_tail_1000 = 3060
        z_min_tail = 10
    else:
        raise AssertionError(f'Terminal z={z} <= 10')
    c_side = F(c_tail_1000, 3000)
    assert c_side * (1 - eps) > (1 + z_min_tail * eps) * (1 + eps) * (1 + eps**2)
    assert (A(z_min_tail) - A(c_tail_1000) / (1000 * t)).lower() > -(A(eps.numerator) / A(eps.denominator)).log()
    rate = (z / t - A(c_tail_1000) / (1000 * (t - 1))).lower()
    return dict(
        units_1e8=units_1e8, r_opt=r_opt, stop_cr=stop_cr, terminal_t=t, terminal_L=s, offset=offset,
        credit_steps_used=used, clip_B_passed=clip_B, clip_C_passed=clip_C,
        z_min_tail=z_min_tail, tail_c_1000=c_tail_1000,
        z_lower_1e12=down(z, 12), rate_lower_1e12=down(rate, 12),
        rate_floor_str=f'{down(rate, 12) / 10**12:.12f}',
    )


def build_and_check_tight_lean(prop, gap_q):
    term = prop['terminal_t']
    c1000 = prop['tail_c_1000']
    zmin = prop['z_min_tail']
    gn, gd = gap_q.numerator, gap_q.denominator
    # Verify rational inequality for start & z_j >= zmin!
    assert F(prop['z_lower_1e12'], 10**12 * term) >= gap_q + F(c1000, 1000 * (term - 1))
    assert gap_q * term + 3 >= zmin
    lines = [
        '/-',
        'Auto-generated and verified by verify_b0820_tight_sectors.py --lean.',
        f'Certifies infinite-tail induction for upgraded 5-digit sectorwise b = 0.820 (41/50)',
        f'with gap >= {gn}/{gd} from terminal clock t = {term} (z >= {zmin}, c = {c1000}/1000).',
        '-/',
        'import Mathlib.Tactic',
        '',
        'set_option autoImplicit false',
        'noncomputable section',
        'namespace Wave11StrongB0820Tight',
        '',
        f'theorem tail_820_tight (z : ℕ → ℝ)',
        f'    (start : ({gn} : ℝ) / {gd} + ({c1000} / 1000) / {term - 1} ≤ z {term} / {term})',
        f'    (step : ∀ j : ℕ, {term} ≤ j → {zmin} ≤ z j →',
        f'      z j / j - ({c1000} / 1000) / (j : ℝ) ^ 2 ≤ z (j + 1) / ((j : ℝ) + 1))',
        f'    (n : ℕ) (hn : {term} ≤ n) :',
        f'    ({gn} : ℝ) / {gd} + ({c1000} / 1000) / ((n : ℝ) - 1) ≤ z n / n := by',
        '  induction n, hn using Nat.le_induction with',
        '  | base => norm_num at start ⊢; exact start',
        '  | succ j hj ih =>',
        f'    have hj\' : ({term} : ℝ) ≤ j := by exact_mod_cast hj',
        '    have hj0 : (0 : ℝ) < j := by linarith',
        '    have hj1 : (1 : ℝ) < j := by linarith',
        f'    have hpos : (3 : ℝ) / j ≤ ({c1000} / 1000 : ℝ) / ((j : ℝ) - 1) := by',
        '      rw [div_le_div_iff₀ hj0 (sub_pos.mpr hj1)]',
        '      linarith',
        f'    have h : ({gn} : ℝ) / {gd} * j + 3 ≤ z j := by',
        f'      have h\' : ({gn} : ℝ) / {gd} + 3 / j ≤ z j / j := by linarith',
        '      rw [le_div_iff₀ hj0, add_mul, div_mul_cancel₀ _ hj0.ne\'] at h\'',
        '      exact h\'',
        '    have hstep := step j hj (by linarith)',
        '    have hsub : (0 : ℝ) < (j : ℝ) - 1 := sub_pos.mpr hj1',
        '    have hstep2 : (1 : ℝ) / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2 ≥ 1 / (j : ℝ) := by',
        '      have h1 : (0 : ℝ) < (j : ℝ) ^ 2 := sq_pos_of_pos hj0',
        '      rw [ge_iff_le, sub_eq_add_neg, ← sub_eq_add_neg]',
        '      have hmul : (1 / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2 - 1 / (j : ℝ)) * (((j : ℝ) - 1) * (j : ℝ) ^ 2) = 1 := by',
        '        field_simp [hsub.ne\', hj0.ne\']',
        '        ring',
        '      nlinarith [mul_pos hsub h1]',
        f'    have hfin : ({gn} : ℝ) / {gd} + ({c1000} / 1000 : ℝ) / (j : ℝ) ≤ z (j + 1) / ((j : ℝ) + 1) := by',
        f'      have hc : (0 : ℝ) ≤ ({c1000} / 1000 : ℝ) := by norm_num',
        f'      have hmul2 : (({c1000} : ℝ) / 1000) * (1 / (j : ℝ)) ≤ (({c1000} : ℝ) / 1000) * (1 / ((j : ℝ) - 1) - 1 / (j : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hstep2 hc',
        '      rw [mul_sub, mul_one_div, mul_one_div, mul_one_div] at hmul2',
        '      linarith',
        '    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]',
        '    exact hfin',
        '',
        '#print axioms tail_820_tight',
        'end Wave11StrongB0820Tight',
    ]
    TIGHT_LEAN.write_text('\n'.join(lines) + '\n')
    res = subprocess.run(['lake', 'env', 'lean', str(TIGHT_LEAN)], cwd=ROOT,
                         capture_output=True, text=True, check=True)
    return res.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', action='store_true')
    args = parser.parse_args()
    t0 = time.time()
    ctx.prec = 160

    w = json.loads(WITNESS_PATH.read_text())
    src = json.loads(CERT_PATH.read_text())
    assert src['beta_upper'] == '820/1000' and src['denominator'] == DEN
    assert src['mu_milli'] == 723 and src['gamma_milli'] == 630
    assert src['heat']['heat_gap_lower'] >= 63000000
    comb = src['combinatorics']
    assert comb['rp_pairs'] == 15375 and comb['two_plaq'] == 58500 and comb['three_plaq'] == 4987875
    assert comb['six_plaq'] == {'bent': 148500, 'rect': 213000, 'lbent': 445500}
    assert comb['eight_loops'] == 25875

    beta = A(820) / 1000
    gamma_q = F(630, 1000)
    mu_q = F(723, 1000)
    shift_c = 3 - 4 * mu_q  # 108/1000

    mode_cells, r0, rs, rc, j2_cap = check_modes_820(beta, w, cells=4096)
    R_gen, R_spec = exact_rational_residuals(gamma_q, r0, rs, rc, j2_cap, w['loops8_classes'])

    u = character(1, beta)
    c2_4b = character(2, 4 * beta)
    P, R = 1 + 3 * c2_4b**3, 1 + 3 * c2_4b**2
    Q = A(112980) / 100000
    qc = Q - 4 * u**2
    d_star = A(src['two_link_residual_upper']) / DEN
    vacuum = src['endpoint_vacuum_lower']
    assert DEN < vacuum and A(vacuum) / DEN < 1 + 1500 * u**6 + 16 * 15375 * u**12
    assert qc > 0 and 4 - 8 * u**2 / qc - 9000 * u**6 - 192 * 15375 * u**12 > 0

    rows_out = []
    tot_old = F(0)
    tot_tight = F(0)
    assert [e['odd'] for e in src['fluxes']] == [0, 1, 2, 3]

    for entry in src['fluxes']:
        r = entry['odd']
        # Exact tight 5-digit J, s, J1 from certified path bounds!
        # J >= loss_upper / 10^8 -> ceil at 10^5
        J_5 = (entry['loss_upper'] + 999) // 1000
        # s <= s_min_lower / 10^8 -> floor at 10^5
        s_5 = entry['s_min_lower'] // 1000
        prev_s = F(entry['s_star_milli'], 1000)
        J_q = F(J_5, 10**5)
        s_q = F(s_5, 10**5)
        assert J_q * DEN >= entry['loss_upper'] > 0
        assert prev_s <= s_q <= F(entry['s_min_lower'], DEN)
        J1_min = F(entry['J1_upper'], DEN) - shift_c * (s_q - prev_s)
        J1_5 = int(math.ceil(float(J1_min * 10**5)))
        while F(J1_5, 10**5) < J1_min:
            J1_5 += 1
        J1_q = F(J1_5, 10**5)
        assert J1_q >= J1_min

        # Effective average R_ratio for this sector (slightly smaller on r=0 due to plaquette contraction)
        eff_R = 0.50 if r == 0 else float(R_gen)
        p_5, q_5, c0_5, c1_5 = propose_5digit_chord(float(gamma_q), float(J_q), float(s_q), float(J1_q), eff_R)
        # Verify in 160-bit Arb (incrementing c1_5 by +1 if any boundary cell is tight)
        for _ in range(10):
            try:
                cells = check_chords_5digit(gamma_q, J_q, s_q, J1_q, F(p_5, 10**5), F(q_5, 10**5),
                                            F(c0_5, 10**5), F(c1_5, 10**5), cells=8192)
                break
            except AssertionError:
                c1_5 += 2
        else:
            raise RuntimeError(f'Chord check failed for sector r={r}')

        c0_q = F(c0_5, 10**5); c1_q = F(c1_5, 10**5)
        fac = arb_q(c0_q + c1_q * R_gen)
        assert fac < 1
        x_r = A(entry['trace_upper']) / DEN

        groups = []
        if r == 0:
            groups = [
                (375 * u**4 * qc, arb_q(c0_q) + arb_q(c1_q) * d_star / qc),
                (500 * u**6 * P, arb_q(c0_q + c1_q * R_spec['six_bent'])),
                (750 * u**6 * R, arb_q(c0_q + c1_q * R_spec['six_rect'])),
                (1500 * u**6 * R, arb_q(c0_q + c1_q * R_spec['six_lbent'])),
                (58500 * (u**4 * Q)**2, arb_q(c0_q + c1_q * R_spec['two_plaq'])),
                *((cls['count'] * u**8 * P, arb_q(c0_q + c1_q * r8))
                  for cls, r8 in zip(w['loops8_classes'], R_spec['eight_classes'])),
                (148500 * P * Q * u**10, arb_q(c0_q + c1_q * R_spec['six_plaq_bent'])),
                (213000 * R * Q * u**10, arb_q(c0_q + c1_q * R_spec['six_plaq_rect'])),
                (445500 * R * Q * u**10, arb_q(c0_q + c1_q * R_spec['six_plaq_lbent'])),
                (4987875 * (u**4 * Q)**3, arb_q(c0_q + c1_q * R_spec['three_plaq'])),
            ]
        elif r == 1:
            groups = [
                (25 * u**5 * P, arb_q(c0_q + c1_q * R_spec['straight5'])),
                (500 * u**7 * P, arb_q(c0_q + c1_q * R_spec['seven_a'])),
                (500 * u**7 * P, arb_q(c0_q + c1_q * R_spec['seven_b'])),
                (6875 * P * Q * u**9, arb_q(c0_q + c1_q * R_spec['five_plaq'])),
            ]
        elif r == 2:
            groups = [
                (500 * (P**2) * u**10, arb_q(c0_q + c1_q * R_spec['five_five'])),
            ]

        leftover = x_r - sum((wt for wt, _ in groups), A(0))
        assert leftover > 0 and all(0 < m < fac for _, m in groups)
        trace_up = up(fac * leftover + sum((wt * m for wt, m in groups), A(0)))
        op_up = up(arb_q(F(entry['edge_upper'], DEN) * (1 + J_q / gamma_q)))
        n_sec = entry['sectors']
        assert n_sec == (1, 3, 3, 1)[r]
        tot_tight += F(n_sec * trace_up * op_up**3, vacuum**4)
        tot_old += F(n_sec * entry['effective_trace_sharpened_upper'] * entry['operator_upper']**3, vacuum**4)
        rows_out.append(dict(
            odd=r, sectors=n_sec, cells=cells,
            witness_1e5=[J_5, s_5, J1_5, p_5, q_5, c0_5, c1_5],
            trace_upper=trace_up, operator_upper=op_up,
            old_trace_upper=entry['effective_trace_sharpened_upper'],
            old_operator_upper=entry['operator_upper'],
        ))

    u4_old_1e8 = up(arb_q(tot_old))
    u4_tight_1e8 = up(arb_q(tot_tight))
    assert 0 < tot_tight < tot_old
    print(f'=== 5-Digit Tightening on Certified b = 0.820 (41/50) ===')
    print(f'  Prior coarse U(4; 5,5,5) <= {src["fourth_sharpened_upper_1e8"]}/10^8 (rational recheck {u4_old_1e8}/10^8)')
    print(f'  TIGHT 5-digit U(4; 5,5,5) <= {u4_tight_1e8}/10^8 (saved {(u4_old_1e8 - u4_tight_1e8)/100:.2f} millionths!)')

    # Propagate via Super-Bridge (Wave 10 Order-Lift + n_sub=24 + OpenAI Eq. (4) + offset-D to T=1800)!
    best_prop = None
    for r_opt, offset, stop_cr in [
        (1.60, 80, 140),
        (1.62, 100, 140),
        (1.65, 110, 140),
        (1.65, 130, 140),
    ]:
        try:
            pr = propagate_super_bridge(u4_tight_1e8, r_opt=r_opt, offset=offset, stop_cr=stop_cr, terminal=1800, n_sub=24)
            if best_prop is None or pr['rate_lower_1e12'] > best_prop['rate_lower_1e12']:
                best_prop = pr
        except AssertionError:
            pass
    assert best_prop is not None
    # Also run on the prior coarse U4 for direct apples-to-apples Super-Bridge comparison!
    coarse_super = propagate_super_bridge(src['fourth_sharpened_upper_1e8'], r_opt=1.65, offset=120, stop_cr=140, terminal=1800, n_sub=24)
    print(f'  Super-Bridge on prior coarse {src["fourth_sharpened_upper_1e8"]}/10^8 => gap >= {coarse_super["rate_floor_str"]}')
    # Pick cleanest rational gap g_milli / 1000 strictly below rate_lower_1e12 / 10^12!
    g_milli = best_prop['rate_lower_1e12'] // 10**9
    gap_q = F(g_milli, 1000)
    assert F(best_prop['rate_lower_1e12'], 10**12) > gap_q
    print(f'  COMBINED BRIDGE + ORDER-LIFT CERTIFIED OS GAP: >= {best_prop["rate_floor_str"]} > {gap_q} '
          f'(t_term={best_prop["terminal_t"]}, L={best_prop["terminal_L"]}, z>={best_prop["z_lower_1e12"]/10**12:.6f}, '
          f'credits={best_prop["credit_steps_used"]}, clipC={best_prop["clip_C_passed"]})!')

    lean_ok = False
    if args.lean:
        out_l = build_and_check_tight_lean(best_prop, gap_q)
        print('  Lean 4 CheckWilsonStrongB0820Tight.lean PASSED:\n' + out_l)
        lean_ok = True

    out = dict(
        beta_upper='820/1000',
        denominator=DEN,
        mode_cells=mode_cells,
        prior_fourth_upper_1e8=src['fourth_sharpened_upper_1e8'],
        prior_recheck_1e8=u4_old_1e8,
        tight_fourth_upper_1e8=u4_tight_1e8,
        sectors=rows_out,
        coarse_super_bridge=coarse_super,
        combined_bridge_propagation=best_prop,
        certified_gap_rational=str(gap_q),
        lean_verified=lean_ok,
        elapsed_seconds=round(time.time() - t0, 2),
    )
    TIGHT_JSON.write_text(json.dumps(out, indent=2) + '\n')
    print(f'Saved {TIGHT_JSON} in {out["elapsed_seconds"]}s!')


if __name__ == '__main__':
    main()
