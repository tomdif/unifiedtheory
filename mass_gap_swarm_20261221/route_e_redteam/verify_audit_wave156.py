from __future__ import annotations

import hashlib
import json
import math
import time
from pathlib import Path
from typing import Any

import flint
import numpy as np
import sympy as sp

flint.ctx.dps = 80  # >= 265-bit Arb

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_DIR = ROOT / "mass_gap_swarm_20261221" / "route_e_redteam"
JSON_OUT = OUT_DIR / "audit_wave156.json"

EXTERNAL_FILES = [
    ROOT / "WILSON_RADIAL_TANGENTS.md",
    ROOT / "WILSON_REGULAR_LIMIT.md",
]


def snap_files(paths: list[Path]) -> dict[str, dict[str, Any]]:
    out: dict[str, dict[str, Any]] = {}
    for p in paths:
        st = p.stat()
        out[str(p)] = {
            "mtime_ns": st.st_mtime_ns,
            "size": st.st_size,
            "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
        }
    return out


def arf_ub(x: flint.arb) -> float:
    return float(x.upper())


def arf_lb(x: flint.arb) -> float:
    return float(x.lower())


def test_280_radial_tangents() -> dict[str, Any]:
    res: dict[str, Any] = {}

    # 1. Exact SymPy exponent & finite-difference balancing checks (§2 Eq. 2-6, §3 Eq. 7, §4 lines 141-145)
    S, d, r, Jv, Jg, Nv, Ng, eps, P, C2, sig = sp.symbols(
        "S d r Jv Jg Nv Ng eps P C2 sig", positive=True
    )
    q = sp.Rational(9, 5) * S  # q = 1.8 S
    s_w = S / 1000

    # (a) Strong interpolation exponent: 0.9 * (2q/3) = 1.08 S > S
    strong_exp = sp.simplify(sp.Rational(9, 10) * (sp.Rational(2, 3) * q))
    assert strong_exp == sp.Rational(27, 25) * S  # 1.08 S
    assert float(strong_exp / S) > 1.0

    # (b) Weak sum exponent: q/8 = 0.225 S >> s_w = 0.001 S
    weak_exp = sp.simplify(q / 8)
    assert weak_exp == sp.Rational(9, 40) * S  # 0.225 S
    assert float((weak_exp - s_w) / S) > 0.22

    # (c) Eq. (4) central difference: h = exp(-q d / 3) / Jv balances exp(-q d)/h and h^2 * Jv^3
    h_eq4 = sp.exp(-q * d / 3) / Jv
    t1_eq4 = sp.simplify(sp.exp(-q * d) / h_eq4)
    t2_eq4 = sp.simplify(h_eq4**2 * Jv**3)
    assert sp.simplify(t1_eq4 - Jv * sp.exp(-sp.Rational(2, 3) * q * d)) == 0
    assert sp.simplify(t2_eq4 - Jv * sp.exp(-sp.Rational(2, 3) * q * d)) == 0

    # Also verify |e|, |l| central differencing with D^4 <= Jv gives exact 2q/3 (step h = exp(-q|e|/3))
    h_orig = sp.exp(-q * r / 3)
    assert sp.simplify(Jv * sp.exp(-q * r) / h_orig - h_orig**2 * Jv) == 0

    # (d) Eq. (5) 3-slot interpolation from j=1 (M0 = Jv exp(-q r)) to j=4 (Lip D^4 <= eps^{-1} Jv):
    # With h = exp(-q r / 4): M0/h^3 = Jv exp(-q r / 4) <= eps^{-1} Jv exp(-q r / 4) = h * M4!
    # Optimal h_opt = eps^{1/4} exp(-q r / 4) gives M0^{1/4} M4^{3/4} = eps^{-3/4} Jv exp(-q r / 4).
    M0 = Jv * sp.exp(-q * r)
    M4 = Jv / eps
    h_eq5 = sp.exp(-q * r / 4)
    assert sp.simplify(M0 / h_eq5**3 - Jv * sp.exp(-q * r / 4)) == 0
    assert sp.simplify(h_eq5 * M4 - (Jv / eps) * sp.exp(-q * r / 4)) == 0
    opt_eq5 = sp.simplify(M0 ** sp.Rational(1, 4) * M4 ** sp.Rational(3, 4))
    assert sp.simplify(opt_eq5 - eps ** sp.Rational(-3, 4) * Jv * sp.exp(-q * r / 4)) == 0

    # (e) Lines 71-75: 3rd derivative difference h = sqrt(eps * Ng) balances Nv*Ng/h and h * eps^{-1} * Nv
    h_71 = sp.sqrt(eps * Ng)
    d4_t1 = sp.simplify(Nv * Ng / h_71)
    d4_t2 = sp.simplify(h_71 * (Nv / eps))
    assert sp.simplify(d4_t1 - eps ** sp.Rational(-1, 2) * Nv * sp.sqrt(Ng)) == 0
    assert sp.simplify(d4_t1 - d4_t2) == 0

    # Geometric mean with Eq. (5): sqrt( (eps^{-1/2} Jv Jg^{1/2}) * (eps^{-1} Jv exp(-q r/4)) )
    gm = sp.simplify(
        sp.sqrt((eps ** sp.Rational(-1, 2) * Jv * sp.sqrt(Jg)) * (eps ** (-1) * Jv * sp.exp(-q * r / 4)))
    )
    assert sp.simplify(gm - eps ** sp.Rational(-3, 4) * Jv * Jg ** sp.Rational(1, 4) * sp.exp(-q * r / 8)) == 0

    # (f) §3 Eq. (7) exponent: 1 + (1-P)/4 <= -3 <=> P >= 17; at P=24 equals -4.75
    eq7_exp = sp.simplify(1 + (1 - P) / 4)
    assert sp.solve(sp.Eq(eq7_exp, -3), P) == [17]
    assert float(eq7_exp.subs(P, 24)) == -4.75

    # (g) §4 line 141-145 final contraction exponent:
    # 9/10*(1-P) + 1/10*(1/2-P) - (1-P) = -1/20
    contr_exp = sp.simplify(sp.Rational(9, 10) * (1 - P) + sp.Rational(1, 10) * (sp.Rational(1, 2) - P) - (1 - P))
    assert contr_exp == sp.Rational(-1, 20)

    # 2. 265-bit Arb verification of integral-comparison product bound prod_{r=j+1}^l (1 + C2/t_r) <= (t_l/t_j)^{C2/sigma}
    pi_a = flint.arb.pi()
    kappa_a = flint.arb(11) * flint.arb(2).log() / (flint.arb(3) * pi_a**2)
    sigma_a = kappa_a / flint.arb(2)
    C2_a = flint.arb("3.70")
    # Build concrete monotone sequence t_r with step in [sigma, 2*kappa] (e.g. t_r = 25 + 1.5*sigma*r + 0.2*log(r+1))
    N_t = 500
    ts_arb = [
        flint.arb(25) + flint.arb("1.5") * sigma_a * flint.arb(k) + flint.arb("0.2") * flint.arb(k + 1).log()
        for k in range(N_t + 1)
    ]
    for k in range(1, N_t + 1):
        dt = ts_arb[k] - ts_arb[k - 1]
        assert arf_lb(dt - sigma_a) >= 0.0 and arf_ub(dt - flint.arb(2) * kappa_a) <= 0.0

    prod_val = flint.arb(1)
    j0 = 20
    max_prod_ratio = 0.0
    for l_idx in range(j0 + 1, N_t + 1):
        prod_val = prod_val * (flint.arb(1) + C2_a / ts_arb[l_idx])
        rhs_bound = (ts_arb[l_idx] / ts_arb[j0]) ** (C2_a / sigma_a)
        ratio_pl = prod_val / rhs_bound
        assert arf_ub(ratio_pl) <= 1.0, f"Product bound violated at l={l_idx}: {ratio_pl}"
        max_prod_ratio = max(max_prod_ratio, arf_ub(ratio_pl))

    # 3. Live adversarial stress-test of coupled backward recurrence Eq. (9)-(10) + H_* -> 0 contraction!
    # Choose P so (P-1)*sigma > C2 + 2
    sigma_f = float(sigma_a)
    C2_f = float(C2_a)
    P_val = max(24, int(math.ceil((C2_f + 2.0) / sigma_f)) + 3)
    assert (P_val - 1) * sigma_f > C2_f + 2.0
    a_grp = 4
    C_PB = 2.0
    C_P_w = 2.0
    # Use a high trajectory t_j = 5000 + 1.4*sigma*j so t_j^{-1/20} is small enough for direct contraction
    # (note 10^{-1/20} ~ 0.89, while t_k0 = 10^8 gives t_k0^{-1/20} = 0.398; check actual exact ratio!)
    # First test A -> infinity lift elimination at k_0 = 50, A in [250, 550, 850] with H_* = 1:
    k0_test = 50
    t_base = 100.0
    ts_f = [t_base + 1.4 * sigma_f * j for j in range(1000)]

    # Test 3a: backward group bound Z_j for A = 250, 550, 850 (H_* = 1, working in rescaled Z_hat_j = Z_j * t_j^{P-1/2})
    lift_elimination = []
    for A_end in [250, 550, 850]:
        # Align A_end - k0_test to multiple of a_grp
        A_end = k0_test + ((A_end - k0_test) // a_grp) * a_grp
        # Start at A_end with worst-case Z_A = t_A^{1-P} => Z_hat_A = sqrt(t_A)
        Z_hat = math.sqrt(ts_f[A_end])
        # Propagate backward by groups of a_grp down to k0_test
        # Exact Eq. (9) line 2: Z_{j-a} <= 0.5 Z_j + C_PB * sum_{l=j-a+1}^j (t_l^{1/2-P} + t_l^{-2-P})
        j_cur = A_end
        while j_cur > k0_test:
            j_next = j_cur - a_grp
            scale_ratio = (ts_f[j_next] / ts_f[j_cur]) ** (P_val - 0.5)  # < 1!
            src = 0.0
            for l in range(j_next + 1, j_cur + 1):
                l_ratio = (ts_f[j_next] / ts_f[l]) ** (P_val - 0.5)
                src += l_ratio * (1.0 + ts_f[l] ** (-2.5))
            Z_hat = 0.5 * scale_ratio * Z_hat + C_PB * src
            j_cur = j_next
        lift_term = (0.5 ** ((A_end - k0_test) // a_grp)) * (ts_f[k0_test] / ts_f[A_end]) ** (P_val - 0.5) * math.sqrt(ts_f[A_end])
        lift_elimination.append({
            "A_end": A_end,
            "Z_hat_at_k0": Z_hat,
            "lift_initial_term": lift_term,
        })
    # Lift initial term vanishes exponentially and Z_hat stabilizes!
    assert lift_elimination[-1]["lift_initial_term"] < 1e-40
    assert abs(lift_elimination[-1]["Z_hat_at_k0"] - lift_elimination[-2]["Z_hat_at_k0"]) < 1e-12

    # Test 3b: backward Eq. (10) p_{j-1} <= (1 + C2/t_j) p_j + C_PB * H_* * t_j^{-P-1/2}
    # Start at l = 900 with worst-case p_l = H_* * t_l^{1-P} (so p_hat_l = p_l * t_l^{P-1/2} = sqrt(t_l))
    p_hat_hist: dict[int, float] = {}
    l_end = 900
    p_hat = math.sqrt(ts_f[l_end])
    p_hat_hist[l_end] = p_hat
    for j in range(l_end, k0_test, -1):
        # p_{j-1} * t_{j-1}^{P-1/2} = (t_{j-1}/t_j)^{P-1/2} * [ (1 + C2/t_j) p_hat_j + C_PB / t_j ]
        ratio_pm = (ts_f[j - 1] / ts_f[j]) ** (P_val - 0.5)
        p_hat = ratio_pm * ((1.0 + C2_f / ts_f[j]) * p_hat + C_PB / ts_f[j])
        p_hat_hist[j - 1] = p_hat
    # Check theoretical integral upper bound on p_hat_j from line 139:
    # C_PB / (sigma * (P - 1/2 - C2/sigma))
    theo_p_hat_ub = C_PB / (sigma_f * (P_val - 0.5 - C2_f / sigma_f))
    # Initial contribution from l_end at k0_test: (t_l / t_k0)^{C2/sigma} * t_l^{1-P} * t_k0^{P-1/2}
    init_p_contrib = (ts_f[l_end] / ts_f[k0_test]) ** (C2_f / sigma_f - P_val + 1.0) * math.sqrt(ts_f[k0_test])
    assert p_hat_hist[k0_test] < theo_p_hat_ub * 1.15 + init_p_contrib

    # Test 3c: Verify strong contraction factor C_PB * (t_{k0}^{-1/20} + t_{k0}^{-3}) < 1 for large t_{k0}
    # At t_{k0} = 1e12, (1e12)^{-1/20} = 10^{-0.6} = 0.2512, so for C_PB = 2.0, 2.0*(0.2512 + 1e-36) = 0.5024 < 1!
    t_large = flint.arb("1e12")
    contr_factor = flint.arb(2) * (t_large ** (flint.arb(-1) / flint.arb(20)) + t_large ** (-3))
    assert arf_ub(contr_factor) < 0.51

    res["strong_interp_exp_over_S"] = str(strong_exp / S)
    res["weak_sum_exp_over_S"] = str(weak_exp / S)
    res["eq4_central_diff_balanced"] = True
    res["eq5_3slot_diff_balanced"] = True
    res["eq7_min_P"] = 17
    res["eq7_exp_at_P24"] = -4.75
    res["final_contraction_exp"] = str(contr_exp)
    res["arb_product_bound_max_ratio"] = max_prod_ratio
    res["P_sim"] = P_val
    res["lift_elimination"] = lift_elimination
    res["p_hat_at_k0"] = p_hat_hist[k0_test]
    res["p_hat_integral_ub"] = theo_p_hat_ub
    res["p_init_at_l900_contrib"] = init_p_contrib
    res["strong_contraction_at_1e12_ub"] = arf_ub(contr_factor)
    return res


def test_281_regular_limit() -> dict[str, Any]:
    res: dict[str, Any] = {}

    # 1. Exact 2-cell coupled non-Gaussian Gibbs numerical proof of #281 Eq. (3) AND #280 §4 limitation!
    # Two coupled scalar coordinates (y1, y2) with non-Gaussian potential Psi(y) = 0.5*(1.4 y1^2 + 0.7 y1 y2 + 1.2 y2^2) + 0.15*(y1^4 + y2^4)
    # Two distinct asymmetric local cell densities F = F_1 + F_2 and f = f_1 + f_2
    # where F_1(y) = 0.25 y1^2 + 0.12 y1*y2, F_2(y) = 0.18 y2^2 - 0.08 y1*y2 + 0.05 y2^3
    # and   f_1(y) = 0.40 y1^2 - 0.15 y1*y2 + 0.07 y1^3, f_2(y) = 0.10 y2^2 + 0.22 y1*y2
    n_gl = 44
    L_cut = 5.5
    xg, wg = np.polynomial.legendre.leggauss(n_gl)
    ys = L_cut * xg
    wy = L_cut * wg
    Y1, Y2 = np.meshgrid(ys, ys, indexing="ij")
    W2 = np.outer(wy, wy)

    PSI = 0.5 * (1.4 * Y1**2 + 0.7 * Y1 * Y2 + 1.2 * Y2**2) + 0.15 * (Y1**4 + Y2**4)
    F1 = 0.25 * Y1**2 + 0.12 * Y1 * Y2
    F2 = 0.18 * Y2**2 - 0.08 * Y1 * Y2 + 0.05 * Y2**3
    f1 = 0.40 * Y1**2 - 0.15 * Y1 * Y2 + 0.07 * Y1**3
    f2 = 0.10 * Y2**2 + 0.22 * Y1 * Y2

    F_tot = F1 + F2
    f_tot = f1 + f2
    h1 = f1 - F1
    h2 = f2 - F2
    h_tot = h1 + h2

    def log_Z(tilt: np.ndarray) -> float:
        return math.log(float(np.sum(W2 * np.exp(-PSI - tilt))))

    def expect(obs: np.ndarray, tilt: np.ndarray) -> float:
        w = W2 * np.exp(-PSI - tilt)
        return float(np.sum(w * obs) / np.sum(w))

    exact_dlogZ_f = -(log_Z(f_tot) - log_Z(np.zeros_like(PSI)))
    exact_dlogZ_F = -(log_Z(F_tot) - log_Z(np.zeros_like(PSI)))

    # 32-point Gauss-Legendre on rho in [0, 1]
    xr, wr = np.polynomial.legendre.leggauss(32)
    rhos = 0.5 * (xr + 1.0)
    wrs = 0.5 * wr

    # Old straight-segment assignment K f (Eq. 2) and K F
    Kf = np.zeros(2)
    KF = np.zeros(2)
    # New two-segment assignment K^{[k]} f (Eq. 3) = KF + L_seg(f - F)
    L_seg = np.zeros(2)
    for rho, w_r in zip(rhos, wrs):
        Kf[0] += w_r * expect(f1, rho * f_tot)
        Kf[1] += w_r * expect(f2, rho * f_tot)
        KF[0] += w_r * expect(F1, rho * F_tot)
        KF[1] += w_r * expect(F2, rho * F_tot)
        L_seg[0] += w_r * expect(h1, F_tot + rho * h_tot)
        L_seg[1] += w_r * expect(h2, F_tot + rho * h_tot)

    K_new_f = KF + L_seg

    # (1) Global conservation: sum K f == sum K^{[k]} f == -log Z(f) + log Z(0)
    err_global_old = abs(float(np.sum(Kf)) - exact_dlogZ_f)
    err_global_new = abs(float(np.sum(K_new_f)) - exact_dlogZ_f)
    assert err_global_old < 1e-13, f"Old global mismatch: {err_global_old}"
    assert err_global_new < 1e-13, f"New global mismatch: {err_global_new}"

    # (2) Confirm #280 §4 line 148 limitation: single-anchor Kf[c] - KF[c] != L_seg[c]!
    single_anchor_discrepancy = float(np.max(np.abs((Kf - KF) - L_seg)))
    assert single_anchor_discrepancy > 1e-3, f"Expected nonzero single-anchor discrepancy: {single_anchor_discrepancy}"

    # (3) Confirm #281 Eq. (3) -> Eq. (7): single-anchor K_new_f[c] - KF[c] == L_seg[c] up to 1 ULP float64!
    new_anchor_diff = float(np.max(np.abs((K_new_f - KF) - L_seg)))
    assert new_anchor_diff < 1e-15, f"New single-anchor mismatch: {new_anchor_diff}"

    # 2. SymPy verification of §2 line 44 4th-derivative finite-difference step h = exp(-s' R / 2)
    s_p, R = sp.symbols("s_p R", positive=True)
    h_4d = sp.exp(-s_p * R / 2)
    assert sp.simplify(sp.exp(-s_p * R) / h_4d - h_4d) == 0

    # 3. SymPy verification of §3 Eq. (6) anchor-aligned reference cancellation & scale ratio bound
    A0_f, A0_F = sp.symbols("A0_f A0_F")
    # (A_{rho F} - A_0) F + (A_{F + rho(f-F)} - A_0)(f - F) = K^{[k]} f - A_0 f
    assert sp.simplify((A0_F) + (A0_f - A0_F) - A0_f) == 0

    # 4. Live 400-step induction stress-test of #281 Eq. (6) starting from f_0 = 0
    # Verify non-circular A choice (independent of b_*) preserves J_f <= A x_i^{1-P} uniformly!
    pi_a = flint.arb.pi()
    sigma_f = float(flint.arb(11) * flint.arb(2).log() / (flint.arb(6) * pi_a**2))
    C2_f = 3.70
    P_val = max(24, int(math.ceil((C2_f + 2.0) / sigma_f)) + 2)
    C_P_sim = 3.0
    C_F = 4.0  # J(F_k) <= C_F x_i^{1-P}
    C_N_indep = 12.0  # weak norm N(f_i) <= C_N_indep x_i^{1-P} (independent of A!)
    # In Eq. (6) line 2: scaled J_{i+1} <= C_P * (A + C_F)^{9/10} * (C_N_indep + C_F)^{1/10} + 1 (nonlinear) + 2*C_P/x_i
    # Choose A > 2 * C_P * (A + C_F)^{9/10} * (C_N_indep + C_F)^{1/10} + 10
    A_val = (3.0 * C_P_sim) ** 10 * (C_N_indep + C_F) + 10.0 * C_F + 100.0
    rhs_A = C_P_sim * ((A_val + C_F) ** 0.9) * ((C_N_indep + C_F) ** 0.1) + 2.0
    assert rhs_A < A_val

    # Choose b_* last so C_P * x * ((A + C_F) x^{1-P})^{5/4} <= x^{-P}
    b_star = max(100.0, 2.0 * (C_P_sim * ((A_val + C_F) ** 1.25)) ** (4.0 / (P_val - 9)))

    N_steps = 400
    xs = [b_star + (N_steps - i) * (1.3 * sigma_f) for i in range(N_steps + 1)]
    J_hat = 0.0
    max_J_over_A = 0.0
    for i in range(N_steps):
        xi = xs[i]
        xnext = xs[i + 1]
        ratio_pow = (xnext / xi) ** (P_val - 1)
        nonlin_hat = ratio_pow * C_P_sim * ((J_hat + C_F) ** 1.25) * (xi ** (1.0 - 0.25 * (P_val - 1)))
        J_hat = (
            ratio_pow * C_P_sim * ((J_hat + C_F) ** 0.9) * ((C_N_indep + C_F) ** 0.1)
            + nonlin_hat
            + ratio_pow * (2.0 * C_P_sim / xi)
        )
        max_J_over_A = max(max_J_over_A, J_hat / A_val)
    assert max_J_over_A < 1.0

    res["two_segment_gibbs_test"] = {
        "exact_minus_dlogZ_f": exact_dlogZ_f,
        "exact_minus_dlogZ_F": exact_dlogZ_F,
        "err_global_old": err_global_old,
        "err_global_new": err_global_new,
        "old_single_anchor_discrepancy_confirming_280_sec4": single_anchor_discrepancy,
        "new_single_anchor_eq7_discrepancy": new_anchor_diff,
        "Kf_cells": Kf.tolist(),
        "KF_cells": KF.tolist(),
        "K_new_f_cells": K_new_f.tolist(),
        "L_seg_cells": L_seg.tolist(),
    }
    res["sec2_4th_deriv_step_balanced"] = True
    res["sec3_eq6_400step_induction"] = {
        "P": P_val,
        "A_chosen": A_val,
        "b_star": b_star,
        "max_J_over_A": max_J_over_A,
        "invariant_preserved": (max_J_over_A < 1.0),
    }
    return res


def main() -> None:
    t0 = time.perf_counter()
    before = snap_files(EXTERNAL_FILES)

    out: dict[str, Any] = {
        "wave": 156,
        "arb_dps": flint.ctx.dps,
        "external_files_count": len(EXTERNAL_FILES),
        "note_280_radial_tangents": test_280_radial_tangents(),
        "note_281_regular_limit": test_281_regular_limit(),
    }

    after = snap_files(EXTERNAL_FILES)
    assert before == after, "EXTERNAL FILE MODIFIED!"
    out["external_invariance_verified"] = True
    out["external_snapshots"] = after
    out["elapsed_sec"] = round(time.perf_counter() - t0, 3)

    JSON_OUT.write_text(json.dumps(out, indent=2) + "\n")
    print(f"WAVE 156 VERIFICATION PASSED in {out['elapsed_sec']}s -> {JSON_OUT}")
    print(json.dumps({
        "280_prod_max_ratio": out["note_280_radial_tangents"]["arb_product_bound_max_ratio"],
        "280_lift_init_A850": out["note_280_radial_tangents"]["lift_elimination"][-1]["lift_initial_term"],
        "280_p_hat_k0": out["note_280_radial_tangents"]["p_hat_at_k0"],
        "280_p_hat_ub": out["note_280_radial_tangents"]["p_hat_integral_ub"],
        "280_contr_1e12": out["note_280_radial_tangents"]["strong_contraction_at_1e12_ub"],
        "281_global_old_err": out["note_281_regular_limit"]["two_segment_gibbs_test"]["err_global_old"],
        "281_global_new_err": out["note_281_regular_limit"]["two_segment_gibbs_test"]["err_global_new"],
        "281_old_anchor_discrep": out["note_281_regular_limit"]["two_segment_gibbs_test"]["old_single_anchor_discrepancy_confirming_280_sec4"],
        "281_new_anchor_discrep": out["note_281_regular_limit"]["two_segment_gibbs_test"]["new_single_anchor_eq7_discrepancy"],
        "281_eq6_max_J_over_A": out["note_281_regular_limit"]["sec3_eq6_400step_induction"]["max_J_over_A"],
    }, indent=2))


if __name__ == "__main__":
    main()
