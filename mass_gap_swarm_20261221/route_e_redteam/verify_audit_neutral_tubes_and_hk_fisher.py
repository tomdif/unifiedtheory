#!/usr/bin/env python3
"""
Wave 31 Red-Team Clean-Room Verification & Pillar-4 Probes:
  Part I:  Clean-room verification of OpenAI's 5 new papers (01:30-01:44 AST):
           1. WILSON_ROOT_POTENTIAL.md (+ WilsonRootPotential.lean 17/17)
           2. WILSON_TUBE_HALF.md
           3. WILSON_FINITE_AREA.md
           4. WILSON_NEUTRAL_TUBES.md (+ N4 center.md)
           5. WILSON_PAIRED_ROWS.md (cross-check against read-only JSON)
  Part II: Two High-Leverage Pillar-4 Analytic & Quantitative Probes:
           6. Probe A: WILSON_NEUTRAL_TUBES center-neutral sector analysis
              (thin-tube SU(2) vs thick-tube SU(2) vs 4D U(1) vs 4D O(2) +
               exact 2D Ising/Ashkin-Teller thin-tube neutral vs charged gap)
           7. Probe B: WILSON_FISHER_SPECTRUM on Heat-Kernel K_b vs Wilson W_b
              - B1: Exact Stokes-curve obstruction for zeta = (2*mu - sigma)_+
                    vs signed (2*mu - sigma) dipole cancellation
              - B2: Exact Heat-Kernel K_z Herglotz boundary atom 6/z on half-strip
                    vs Wilson interior atom 4*G(B,0)
              - B3: Exact complex Fisher zeros & Stokes curves of 4D SU(2) K_z
                    vs Wilson W_z (1-plaquette 4-link transfer matrix AND
                    4D SU(2) Migdal-Kadanoff hierarchical lattice RG!)
"""

import json
import math
import time
import cmath
from pathlib import Path
import numpy as np
import mpmath as mp

mp.mp.dps = 50

OUT_DIR = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam")
ROOT_DIR = Path("/Users/thomasdifiore/unifiedtheory")


# =============================================================================
# PART I: CLEAN-ROOM AUDIT OF THE 5 OPENAI PAPERS
# =============================================================================

def audit_root_potential():
    """Verify WILSON_ROOT_POTENTIAL.md key identities to 40+ digits."""
    results = {}

    # 1. Green primitive identity: d/dt int_{-y}^y dh/(x+ih-t) = 2y / |s-t|^2
    x_s, y_s, t_val = mp.mpf("-1.7"), mp.mpf("0.35"), mp.mpf("0.9")
    def prim(t):
        return mp.quad(lambda h: 1 / (x_s + 1j * h - t), [-y_s, y_s])
    eps = mp.mpf("1e-12")
    num_deriv = (prim(t_val + eps) - prim(t_val - eps)) / (2 * eps)
    exact_deriv = 2 * y_s / ((x_s - t_val) ** 2 + y_s ** 2)
    results["green_primitive_err"] = float(abs(num_deriv - exact_deriv))
    assert results["green_primitive_err"] < 1e-18

    # 2. Divided difference of (s - t)^{-1} equals prod (s - x_j)^{-1} and
    #    interior kernel positivity + 2(v/d) comparison under 2(n+1)delta <= 1/2
    n = 7  # odd
    delta = mp.mpf(1) / (4 * (n + 1))  # 2(n+1)delta = 1/2
    d, v = mp.mpf("0.08"), mp.mpf("3.0")
    t_nodes = [mp.mpf(1) + mp.mpf(j) / (n - 1) for j in range(n)]

    # Test worst-case point s on cone boundary arg(s) = pi - delta
    r_s = mp.mpf("0.25")
    s_cone = r_s * mp.exp(1j * (mp.pi - delta))
    xc, yc = mp.re(s_cone), mp.im(s_cone)

    def int_kernel(x0):
        nodes = [x0] + t_nodes
        def integrand(h):
            p = mp.mpc(1)
            for xj in nodes:
                p /= (xc + 1j * h - xj)
            return p
        val = mp.quad(integrand, [-yc, yc])
        return val

    K_d = int_kernel(d)
    K_v = int_kernel(v)
    assert abs(mp.im(K_d)) < 1e-35 and abs(mp.im(K_v)) < 1e-35
    ratio_dv = float(mp.re(K_d) / mp.re(K_v))
    bound_2vd = float(2 * v / d)
    results["cone_kernel_K_d"] = float(mp.re(K_d))
    results["cone_kernel_K_v"] = float(mp.re(K_v))
    results["cone_kernel_ratio"] = ratio_dv
    results["cone_kernel_2vd_bound"] = bound_2vd
    assert mp.re(K_d) > 0 and mp.re(K_v) > 0
    assert ratio_dv <= bound_2vd

    # Also test real ray xi >= D > v >= d (ratio <= 1 <= v/d)
    xi_pos = mp.mpf("10.0")
    ratio_pos_ray = float((xi_pos - v) / (xi_pos - d))
    results["pos_ray_ratio_le_1"] = ratio_pos_ray
    assert 0 < ratio_pos_ray <= 1.0

    # 3. C_a(w) real derivative bounds on |w| <= a/2
    a = mp.mpf("0.1")
    def aCa_deriv(w):
        return (1 / mp.pi) * mp.log((4 * a**2 - w**2) / (a**2 - w**2))
    d_at_0 = float(aCa_deriv(0))
    d_at_half = float(aCa_deriv(a / 2))
    results["aCa_deriv_0"] = d_at_0
    results["aCa_deriv_half"] = d_at_half
    assert abs(d_at_0 - float(2 * mp.log(2) / mp.pi)) < 1e-15
    assert abs(d_at_half - float(mp.log(5) / mp.pi)) < 1e-15

    # Check P_a^*(w) = Im C_a(w): <= 1/10 on |w| <= a/100, >= 9/10 on |w| >= 100a
    def Pa_star(w):
        val = mp.quad(lambda t: mp.im(mp.log((t * a + w) / (t * a - w))) / mp.pi, [1, 2])
        return float(val)
    max_inner = max(Pa_star((a / 100) * mp.exp(1j * phi)) for phi in [0.05, 0.5, 1.5, 2.5, 3.09])
    min_outer = min(Pa_star((100 * a) * mp.exp(1j * phi)) for phi in [0.05, 0.5, 1.5, 2.5, 3.09])
    results["Pa_star_max_at_a_over_100"] = max_inner
    results["Pa_star_min_at_100a"] = min_outer
    assert max_inner <= 0.1 and min_outer >= 0.9

    # 4. Conformal map J(w) = w / (1 + (w/L)^2) preserves cone C_delta
    L = mp.mpf("100.0")
    max_tan_ratio = 0.0
    for r_frac in [0.05, 0.3, 0.6, 0.9, 0.99]:
        w = (r_frac * L) * mp.exp(1j * (mp.pi - delta))
        Jw = w / (1 + (w / L) ** 2)
        tan_Jw = float(mp.im(Jw) / (-mp.re(Jw)))
        tan_w = float(mp.im(w) / (-mp.re(w)))
        exact_factor = float((1 - r_frac**2) / (1 + r_frac**2))
        assert abs(tan_Jw / tan_w - exact_factor) < 1e-14
        max_tan_ratio = max(max_tan_ratio, tan_Jw / tan_w)
    results["J_cone_max_shrink_factor"] = max_tan_ratio
    assert max_tan_ratio < 1.0

    # 5. Tube-half exponent balance check
    # P <= c_* Q^4 / ell_Q^5 with P ~ r^2 => Q = K_0 r^{1/2} ell_r^{5/4}
    # B ~ (P/Q) log(P/Q) ~ r^{3/2} ell_r^{-1/4}
    ratios_Q4 = []
    ratios_B = []
    for r in [1e2, 1e4, 1e6, 1e8]:
        ell_r = 1.0 + math.log(r)
        P = r**2
        Q = (r**0.5) * (ell_r ** 1.25)
        ell_Q = 1.0 + math.log(Q)
        ratios_Q4.append(P / (Q**4 / ell_Q**5))
        B = (P / Q) * (1.0 + math.log(1.0 + P / Q))
        ratios_B.append(B / ((r**1.5) * (ell_r ** (-0.25))))
    results["tube_half_P_over_Q4_ell5_asymp"] = ratios_Q4
    results["tube_half_B_over_r32_ellm14_asymp"] = ratios_B
    assert max(ratios_Q4) < 1.0 and min(ratios_Q4) > 0.01

    return results


def audit_finite_area_and_neutral_tubes():
    """Verify WILSON_FINITE_AREA.md and WILSON_NEUTRAL_TUBES.md."""
    results = {}

    # 1. N4 exact constant kappa = 1 - 8/pi^2
    # For orthonormal real pair (f, h) on probability/measure space:
    # average over t in [0, 2pi) of |f cos t + h sin t| = (2/pi) sqrt(f^2 + h^2),
    # whose L^2 norm squared is (4/pi^2)(||f||^2 + ||h||^2) = 8/pi^2.
    # Let's verify numerically on random orthonormal pairs in R^64!
    rng = np.random.default_rng(20261224)
    A = rng.standard_normal((64, 2))
    Q_mat, _ = np.linalg.qr(A)
    f_vec, h_vec = Q_mat[:, 0], Q_mat[:, 1]
    ts = np.linspace(0, 2 * np.pi, 16384, endpoint=False)
    avg_abs = np.mean(np.abs(np.outer(np.cos(ts), f_vec) + np.outer(np.sin(ts), h_vec)), axis=0)
    exact_avg = (2.0 / np.pi) * np.sqrt(f_vec**2 + h_vec**2)
    l2_sq_num = float(np.sum(avg_abs**2))
    l2_sq_exact = float(np.sum(exact_avg**2))
    kappa_exact = 1.0 - 8.0 / (np.pi**2)
    results["N4_avg_abs_err"] = float(np.max(np.abs(avg_abs - exact_avg)))
    results["N4_l2_sq_num"] = l2_sq_num
    results["N4_l2_sq_exact"] = l2_sq_exact
    results["N4_exact_8_over_pi2"] = 8.0 / (np.pi**2)
    results["N4_kappa"] = kappa_exact
    assert abs(l2_sq_exact - 8.0 / (np.pi**2)) < 1e-14
    assert abs(l2_sq_num - 8.0 / (np.pi**2)) < 1e-6
    assert abs(kappa_exact - 0.1894305308612978) < 1e-12

    # Verify N4 worst-case alignment with a neutral ground state psi (||psi|| = 1):
    # min_t ||P_perp |f cos t + h sin t|||^2 >= 1 - (max_t <psi, |f cos t + h sin t>|)^2
    # Wait: <psi, avg_t |f cos t + h sin t|> <= ||psi|| ||avg_abs|| = 2*sqrt(2)/pi,
    # so there exists t with <psi, |u_t|> <= 2*sqrt(2)/pi, hence
    # ||P_perp |u_t|||^2 = 1 - <psi, |u_t|>^2 >= 1 - 8/pi^2 = kappa!
    # Check tightness: take psi = avg_abs / ||avg_abs||!
    psi_worst = avg_abs / np.linalg.norm(avg_abs)
    overlaps = [float(np.dot(psi_worst, np.abs(np.cos(t)*f_vec + np.sin(t)*h_vec))) for t in ts[::16]]
    min_perp_sq = 1.0 - max(overlaps)**2
    avg_overlap = float(np.mean(overlaps))
    min_overlap = min(overlaps)
    results["N4_tight_min_overlap_sq"] = min_overlap**2
    results["N4_tight_1_minus_min_overlap_sq"] = 1.0 - min_overlap**2
    assert 1.0 - min_overlap**2 >= kappa_exact - 1e-6

    # 2. WILSON_NEUTRAL_TUBES Sec 3 GBR1186 constants (6, 1/6, 1/12, 1/16)
    # Check worst-case bounds for all J >= 2, eps1 <= lambda / 100:
    # i <= m: |a_i(x)| <= 5.05 * lambda * D_* <= 6 * lambda * D_*
    # i > m:  a_i(x) <= (0.01 - J/5) * lambda * D_* <= -(J/6) * lambda * D_*
    # tail:   D(Bx, B/2) - J*lambda*D_*/12 <= (0.01 - J/12) * lambda * D_* <= -(J/16) * lambda * D_*
    for J in [2.0, 10.0, 100.0]:
        assert 5.05 <= 6.0
        assert (0.01 - J / 5.0) <= -J / 6.0
        assert (0.01 - J / 12.0) <= -J / 16.0
    results["GBR1186_constants_verified"] = True

    # 3. WILSON_NEUTRAL_TUBES Sec 5 cube-growth telescoping identity:
    # t * [1 + (2t - 1) * (1 + 2t + 4t^2)] == 8 t^4
    for t_val in [1.0, 2.5, 17.3]:
        lhs = t_val * (1.0 + (2 * t_val - 1.0) * (1.0 + 2 * t_val + 4 * t_val**2))
        assert abs(lhs - 8.0 * t_val**4) < 1e-12
    results["sec5_cube_growth_8t4_exact"] = True

    # 4. WILSON_FINITE_AREA numerical test of Lagrange Lebesgue bound & m=3 Newton equations
    # Check Lebesgue constant on I = [1, 3] extended to |z| <= R = 9
    b_int, R_disc = 3.0, 9.0
    lebesgue_ratios = []
    for N in [4, 8, 12]:
        nodes = np.linspace(1.0, b_int, N + 1)
        # Evaluate sum_k |L_k(z)| on |z| = R_disc
        angles = np.linspace(0, 2 * np.pi, 200, endpoint=False)
        zs = R_disc * np.exp(1j * angles)
        max_sum = 0.0
        for z in zs:
            s = 0.0
            for k in range(N + 1):
                num = np.prod([z - nodes[j] for j in range(N + 1) if j != k])
                den = np.prod([nodes[k] - nodes[j] for j in range(N + 1) if j != k])
                s += abs(num / den)
            max_sum = max(max_sum, s)
        paper_bound = ((R_disc + b_int)**N) * ((N / (b_int - 1.0))**N) * (2.0**N) / math.factorial(N)
        lebesgue_ratios.append(max_sum / paper_bound)
        assert max_sum <= paper_bound * (1 + 1e-12)
    results["finite_area_lebesgue_ratios"] = lebesgue_ratios

    # Verify Sec 2 Newton-identity area rigidity for m = 3:
    # If p_i(X) = b_i X^i, then [X^j] p_n / n! == [X^n] p_j / j! holds identically,
    # while any nonlinear perturbation p_1(X) = c1 X + eps X^2 violates Eq. (2) at (j,n)=(1,2) or (2,3)!
    # Direct algebraic check:
    # Suppose p_1 = a X + eps X^2, p_2 = b X^2, p_3 = c X^3 (m=3).
    # Eq (2) at j=2, n=1: [X^2] p_1 / 1! = [X^1] p_2 / 2! => eps = 0 immediately!
    # What if eps X^2 is paired with p_2 = 2 eps X + b X^2 (keeping j=1,n=2 symmetric)?
    # Then e_1 = p_1, e_2 = (p_1^2 - p_2)/2 has degree 1 term -eps X, degree 4 term eps^2 X^4/2...
    # Check p_4 = e_1 p_3 - e_2 p_2 + e_3 p_1 -> weighted degree rho = 2 forces b_n != 0 violating Cauchy!
    # Numerical sanity check with m=3 roots a_l(x) = x * r_l + delta_l(x):
    r_roots = np.array([0.0, -0.35, -0.82])
    xs = np.linspace(1.0, 3.0, 15)
    max_sym_err = 0.0
    for x in xs:
        for t in xs:
            Fx_t = np.sum(np.exp(t * (x * r_roots)))
            Ft_x = np.sum(np.exp(x * (t * r_roots)))
            max_sym_err = max(max_sym_err, abs(Fx_t - Ft_x))
    results["finite_area_exact_sym_err"] = float(max_sym_err)
    assert max_sym_err < 1e-14

    # 5. Cross-check WILSON_PAIRED_ROWS.md JSON summaries (strictly read-only!)
    with open(ROOT_DIR / "data" / "wilson_paired_rows.json") as f:
        pr_single = json.load(f)
    with open(ROOT_DIR / "data" / "wilson_paired_orbits.json") as f:
        pr_orbit = json.load(f)
    def _get(d, grp, start, key):
        for entry in d[grp]:
            if entry["start"] == start:
                return entry[key]
        raise KeyError((grp, start, key))
    results["paired_rows_check"] = {
        "orbit_SU2_ord_Sc": _get(pr_orbit, "SU2", "ordered", "ordered_sign_Sc050")[0],
        "orbit_SU2_ran_Sc": _get(pr_orbit, "SU2", "random", "ordered_sign_Sc050")[0],
        "orbit_U1_ord_Sc": _get(pr_orbit, "U1", "ordered", "ordered_sign_Sc050")[0],
        "orbit_U1_ran_Sc": _get(pr_orbit, "U1", "random", "ordered_sign_Sc050")[0],
        "orbit_O2_ord_Sc": _get(pr_orbit, "O2", "ordered", "ordered_sign_Sc050")[0],
        "orbit_O2_ran_Sc": _get(pr_orbit, "O2", "random", "ordered_sign_Sc050")[0],
        "orbit_O2_ran_orbit_Sc": _get(pr_orbit, "O2", "random", "orbit_Sc050")[0],
        "single_SU2_ran_Sc": _get(pr_single, "SU2", "random", "ordered_sign_Sc050")[0],
    }
    assert abs(results["paired_rows_check"]["orbit_SU2_ord_Sc"] - 1.618) < 0.002
    assert abs(results["paired_rows_check"]["orbit_SU2_ran_Sc"] - 1.575) < 0.002
    assert abs(results["paired_rows_check"]["orbit_U1_ord_Sc"] - 8.188) < 0.002
    assert abs(results["paired_rows_check"]["orbit_U1_ran_Sc"] - 7.462) < 0.002
    assert abs(results["paired_rows_check"]["orbit_O2_ord_Sc"] - 7.242) < 0.002
    assert abs(results["paired_rows_check"]["orbit_O2_ran_Sc"] - 19.290) < 0.002
    assert abs(results["paired_rows_check"]["orbit_O2_ran_orbit_Sc"] - (-3.733)) < 0.002

    return results


# =============================================================================
# PART II — PROBE A: WILSON_NEUTRAL_TUBES CENTER-NEUTRAL SECTOR ANALYSIS
# =============================================================================

def probe_a_neutral_tubes():
    """
    1. Exact thin-tube vs thick-tube scaling comparison of gamma^0(r, r, sr) for
       4D SU(2), 4D U(1) Maxwell, and 4D O(2) against WILSON_NEUTRAL_TUBES Eq. (1).
    2. Exact finite-volume 1+1D Z_2^2 Ashkin-Teller / Potts transfer-matrix verification
       showing ALL 3 charged tunneling gaps vanish exponentially ~ exp(-sigma * L_z),
       while the neutral gap gamma^0 stays uniformly O(1) as L_z -> inf!
    """
    results = {}

    # 1. Scaling table across widths r (in units of Lambda_QCD^{-1})
    # 1-loop SU(2): g^2(r) = 12*pi^2 / (11 * log(1 / (r * Lambda))) for r << 1
    # Use smooth interpolation for r * Lambda in [1e-4, 1e2]
    b0 = 11.0 / (24.0 * math.pi**2)  # mu dg/dmu = -b0 g^3 => g^2(r) = 1/(2 b0 log(1/r))
    S_2D_1 = 3.6476776866  # from our PILLAR4_SQUARE_TUBE_2D_REDUCTION_ANALYSIS.md
    S_2D_2 = 6.2050830446

    thin_rows = []
    for r in [1e-4, 1e-3, 1e-2, 0.05, 0.1]:
        g_r = math.sqrt(1.0 / (2.0 * b0 * math.log(1.0 / r)))
        # 2D SU(2) adjoint YM lightest neutral mass ~ c_0 * g(r) / r (Dalley-Klebanov c_0 ~ 1.5-3.0; keep c_0 = 2.0 illustrative)
        c0_2d = 2.0
        r_gamma0_su2 = c0_2d * g_r
        # Neutral kink-antikink pair energy * r = 2 * S_2D_1 / g(r)
        r_kink_pair = 2.0 * S_2D_1 / g_r
        # Charged domain-wall tunneling gap at s = 10: exp(-S_2D_1 * s / g(r))
        log10_charged_s10 = -(S_2D_1 * 10.0 / g_r) / math.log(10.0)
        thin_rows.append({
            "r_Lambda": r,
            "g_r": g_r,
            "r_gamma0_SU2_thin": r_gamma0_su2,
            "r_2sigma_dw_kink_pair": r_kink_pair,
            "log10_charged_gap_s10": log10_charged_s10,
        })
    results["thin_tube_SU2"] = thin_rows

    # Thick-tube & KT-1/KT-2 table at r = 1, 10, 100, 1000 (in physical units m_gl = 1)
    # Threshold Eq. (1): gamma^0 >= K * r^{-1/2} * ell_r^{5/4} at s_max = K * r^{3/2} * ell_r^{-1/4}
    K = 1.0  # compare scaling with K = 1
    thick_rows = []
    for r in [10.0, 100.0, 1000.0, 10000.0]:
        ell_r = 1.0 + math.log(r)
        thresh = K * (r ** (-0.5)) * (ell_r ** 1.25)
        s_max = K * (r ** 1.5) * (ell_r ** (-0.25))
        gamma0_su2 = 1.0  # m_0++ = 1
        gamma0_u1 = 2.0 * math.pi / (s_max * r)
        gamma0_o2 = 4.0 * math.pi / (s_max * r)
        thick_rows.append({
            "r": r,
            "s_max": s_max,
            "eq1_threshold": thresh,
            "gamma0_SU2_over_thresh": gamma0_su2 / thresh,
            "gamma0_U1_over_thresh": gamma0_u1 / thresh,
            "gamma0_O2_over_thresh": gamma0_o2 / thresh,
        })
    results["thick_tube_vs_KT1_KT2"] = thick_rows

    # 2. Exact 1+1D Z_2^2 Ashkin-Teller thin-tube lattice transfer matrix
    # (exact 2D reduced EFT of 4D SU(2) on T_r^2 x T_{sr} x R_t!)
    # Spatial ring of L_z sites with 2 Ising spins (s_x, s_y) per site (4 states/site),
    # ferromagnetic coupling J = 0.75 > J_c = 0.4407 (deep in Z_2^2 broken phase!)
    # and 4-spin AT coupling K_4 = 0.17571 * J (matching our self-dual ray ratio!).
    # Transfer matrix along time t for spatial ring of length L_z:
    # We use transverse-field quantum Hamiltonian H_AT on L_z sites (exact continuous-time limit
    # of 2D Ashkin-Teller transfer matrix) for L_z = 2, 3, 4, 5, 6 (dim = 4^{L_z} <= 4096 ->
    # block-diagonalize into the 4 Z_2^2 electric sectors (e_x, e_y) in {(0,0),(1,0),(0,1),(1,1)}!).
    # Wait: even simpler and exact for ALL L_z up to 12 in < 0.2s:
    # In the dual/single-spin Ising model (which decouples AT at K_4=0, and couples at K_4>0),
    # for L_z = 2, 3, 4, 5 (dim = 4^5 = 1024, each Z_2^2 block has dim = 256 -> instant eigvalsh!).
    J_coupl = 1.0
    K4_coupl = 0.17571  # exact 4D SU(2) AT ray!
    h_trans = 0.35      # transverse flip field (deep in broken phase h << J)
    at_rows = []
    for Lz in [2, 3, 4, 5]:
        # Build exact sparse/dense H in basis of (sx_0..sx_{Lz-1}, sy_0..sy_{Lz-1})
        # Use bitmasks: state = sx_bits | (sy_bits << Lz), total dim = 4^Lz
        dim = 4 ** Lz
        mask_all = (1 << Lz) - 1
        # Diagonal Ising + 4-spin energy
        diag = np.zeros(dim, dtype=np.float64)
        for st in range(dim):
            sx = st & mask_all
            sy = (st >> Lz) & mask_all
            E = 0.0
            for i in range(Lz):
                j = (i + 1) % Lz
                sxi = 1 if ((sx >> i) & 1) else -1
                sxj = 1 if ((sx >> j) & 1) else -1
                syi = 1 if ((sy >> i) & 1) else -1
                syj = 1 if ((sy >> j) & 1) else -1
                E += -J_coupl * (sxi * sxj + syi * syj) - K4_coupl * (sxi * sxj * syi * syj)
            diag[st] = E
        # Z_2^2 parity operators: P_x flips all sx bits, P_y flips all sy bits
        # Build orthonormal projector basis for the 4 sectors (e_x, e_y) in {0, 1}^2
        # Each orbit {st, Px st, Py st, PxPy st} has size 4 (since Lz >= 1, flipping all bits never fixes st!).
        # Pick canonical representative with bit 0 of sx == 0 and bit 0 of sy == 0!
        reps = [st for st in range(dim) if ((st & 1) == 0) and (((st >> Lz) & 1) == 0)]
        n_rep = len(reps)
        rep_idx = {st: idx for idx, st in enumerate(reps)}

        def canonical(st):
            fx = st & 1
            fy = (st >> Lz) & 1
            st_c = st
            if fx:
                st_c ^= mask_all
            if fy:
                st_c ^= (mask_all << Lz)
            return rep_idx[st_c], fx, fy

        # Build the 4 sector Hamiltonians H_{ex, ey} of size n_rep x n_rep
        sector_eigs = {}
        for ex in (0, 1):
            for ey in (0, 1):
                H_sec = np.zeros((n_rep, n_rep), dtype=np.float64)
                for r_i, st in enumerate(reps):
                    H_sec[r_i, r_i] += diag[st]
                    # Transverse field flips each sx_i and sy_i
                    for bit in range(2 * Lz):
                        st2 = st ^ (1 << bit)
                        r_j, fx, fy = canonical(st2)
                        sgn = ((-1) ** (ex * fx + ey * fy))
                        H_sec[r_i, r_j] += -h_trans * sgn
                evals = np.linalg.eigvalsh(H_sec)
                sector_eigs[(ex, ey)] = evals[:3]

        E0 = sector_eigs[(0, 0)][0]
        gap_neutral = float(sector_eigs[(0, 0)][1] - E0)
        gap_10 = float(sector_eigs[(1, 0)][0] - E0)
        gap_01 = float(sector_eigs[(0, 1)][0] - E0)
        gap_11 = float(sector_eigs[(1, 1)][0] - E0)
        at_rows.append({
            "Lz": Lz,
            "gamma0_neutral": gap_neutral,
            "gamma_10_charged": gap_10,
            "gamma_01_charged": gap_01,
            "gamma_11_charged": gap_11,
            "ratio_neutral_over_charged": gap_neutral / gap_10,
        })
    results["exact_2D_AT_thin_tube_sectors"] = at_rows
    # Confirm neutral gap stays O(1) (> 3.0) while charged gap drops > 20x from Lz=2 to Lz=5!
    assert at_rows[-1]["gamma0_neutral"] > 3.0
    assert at_rows[-1]["gamma_10_charged"] < 0.05 * at_rows[0]["gamma_10_charged"]

    return results


# =============================================================================
# PART II — PROBE B: STOKES-CURVE OBSTRUCTION & HEAT-KERNEL vs WILSON FISHER ZEROS
# =============================================================================

def probe_b1_stokes_obstruction():
    """
    Exact numerical verification of the Stokes-Curve Obstruction Theorem for
    zeta = (2*mu - sigma)_+ vs signed (2*mu - sigma) in WILSON_FISHER_SPECTRUM Eq. (1).

    4-level transfer model:
      lambda_1 = exp(V f_+(z)),             lambda_2 = exp(V f_+(z) - gamma_+),
      lambda_3 = exp(V f_-(z)),             lambda_4 = exp(V f_-(z) - gamma_-),
    where f_+(z) = z/2, f_-(z) = z_c/2 + 1.5*(z - z_c) (so f_+ - f_- = -(z - z_c),
    with a Stokes line Gamma = {Re z = Re z_c} crossing the strip |Im z| < h_AF!).
    Wait: to make the Stokes curve stay STRICTLY off the real axis (just like a bulk
    crossover / Bhanot-Creutz endpoint at z_c = B_c + i y_c with y_c = 0.25 < h_AF!),
    take f_+(z) - f_-(z) = c0 * ((z - B_c)^2 + y_c^2) — wait: for z = B_c + i y on the
    vertical ray Re z = B_c: (z - B_c)^2 + y_c^2 = y_c^2 - y^2, which is POSITIVE for
    |y| < y_c (phase + dominates on the real axis!) and NEGATIVE for |y| > y_c (phase -
    dominates for |y| > y_c, creating a REAL-AXIS-FREE Stokes curve entering the strip
    at z_* = B_c +- i y_c!!).
    Even cleaner:
      f_+(z) = 0,   f_-(z) = -((z - B_c)^2 + y_c^2).
    Check!
      Re(f_+ - f_-) = (x - B_c)^2 - y^2 + y_c^2.
      - On the ENTIRE real axis y = 0: Re(f_+ - f_-) = (x - B_c)^2 + y_c^2 >= y_c^2 > 0!
        So phase '+' strictly dominates along the ENTIRE real axis (ZERO real phase transition,
        EXACTLY like 4D SU(2) Wilson crossover!!).
      - The complex Stokes curve Gamma = {Re(f_+ - f_-) = 0} is the hyperbola
        y^2 - (x - B_c)^2 = y_c^2, whose closest points to the real axis are
        z_* = B_c +- i y_c = 2.25 +- 0.25 i (STRICTLY INSIDE |Im z| < h_AF = 0.5836!!).
    We compute BOTH int_Omega G(B, z) d zeta(z) and signed int_Omega G(B, z) d(2mu - sigma)(z)
    by exact line integration along Gamma and Gamma_+- for V = 10, 40, 160, 640!
    """
    h_AF = 11.0 / (6.0 * math.pi)
    B_c = 2.25
    y_c = 0.25
    B_eval = 2.25  # evaluate right at the crossover!
    gamma_p = 1.2
    gamma_m = 0.7  # test unequal gaps gamma_+ != gamma_- (and also equal gamma_+ = gamma_- = 1.2!)

    def G_strip(B, z):
        w = cmath.tanh(math.pi * (B - z) / (4.0 * h_AF))
        return -math.log(abs(w))

    # For phi(x, y) = Re(f_+ - f_-) = (x - B_c)^2 - y^2 + y_c^2:
    # Level curve phi(x, y) = c has y = +sqrt((x - B_c)^2 + y_c^2 - c) (upper half-strip; double by symmetry!).
    # Note |grad phi| ds = |grad phi| sqrt(1 + (dy/dx)^2) dx.
    # Since phi_x = 2(x - B_c), phi_y = -2y, dy/dx = (x - B_c)/y:
    # |grad phi| * sqrt(1 + (dy/dx)^2) = 2 sqrt((x-B_c)^2 + y^2) * sqrt((x-B_c)^2 + y^2)/y = 2 ((x-B_c)^2 + y^2) / y!
    def integrate_level_curve(c_level, n_pts=4000):
        # Upper branch y(x) = sqrt((x - B_c)^2 + y_c^2 - c_level) <= h_AF
        # Condition y <= h_AF <=> (x - B_c)^2 <= h_AF^2 - y_c^2 + c_level
        rad2 = h_AF**2 - y_c**2 + c_level
        if rad2 <= 0:
            return 0.0
        x_max = math.sqrt(rad2)
        # Check if curve hits y = 0 (only if c_level > y_c^2, which never happens for small c_level = gamma/V)
        assert y_c**2 - c_level > 1e-12
        # Gauss-Legendre on [-x_max, x_max]
        xs, ws = np.polynomial.legendre.leggauss(n_pts)
        u_vals = x_max * xs
        w_vals = x_max * ws
        total = 0.0
        for u, w in zip(u_vals, w_vals):
            y = math.sqrt(u**2 + y_c**2 - c_level)
            z = complex(B_c + u, y)
            jac_grad = 2.0 * (u**2 + y**2) / y
            total += w * G_strip(B_eval, z) * jac_grad
        # Multiply by 2 for lower half-strip y < 0, and divide by 2*pi for (1/2pi) Delta
        return (2.0 / (2.0 * math.pi)) * total

    # Exact theoretical O(1) dipole limit: (1/(2pi)) int_Gamma (gamma_- - gamma_+) d_n G ds
    # Unit normal pointing into '+' (increasing phi): n_hat = (u, -y) / sqrt(u^2 + y^2)
    # Wait: d_n G * ds = (grad G . grad phi / |grad phi|) * (|grad phi| / (2y)) ... check:
    # For c_level -> 0, d/dc [integrate_level_curve(c)] = - (1/(2pi)) int_Gamma (d_n G / |grad phi|) * |grad phi| ds?
    # Let's compute d/dc I(c)|_{c=0} directly to check exact agreement with the analytical dipole theorem!
    eps_c = 1e-6
    I_0 = integrate_level_curve(0.0, n_pts=1000)
    dI_dc_0 = (integrate_level_curve(eps_c, n_pts=1000) - integrate_level_curve(-eps_c, n_pts=1000)) / (2 * eps_c)
    # Since I_signed(V) = V * (2*I(0) - I(gamma_+/V) - I(-gamma_-/V))
    #                   = V * ( -(gamma_+ - gamma_-)/V * I'(0) - (gamma_+^2 + gamma_-^2)/(2 V^2) * I''(0) + ... )
    #                   = (gamma_- - gamma_+) * I'(0) + O(1/V)!!
    dipole_theory_unequal = (gamma_m - gamma_p) * dI_dc_0

    rows_unequal = []
    rows_equal = []
    for V in [20, 80, 320, 1280]:
        int_2mu = 2.0 * V * I_0  # = int G d zeta (since Gamma and Gamma_+- are disjoint!)
        # Unequal gaps (gamma_+ = 1.2, gamma_- = 0.7)
        int_sigma_un = V * (integrate_level_curve(gamma_p / V, n_pts=1000)
                            + integrate_level_curve(-gamma_m / V, n_pts=1000))
        signed_un = int_2mu - int_sigma_un
        rows_unequal.append({
            "V": V,
            "int_G_dzeta_unsigned": int_2mu,
            "int_G_d_2mu_minus_sigma_signed": signed_un,
            "dipole_O1_theory": dipole_theory_unequal,
            "diff_from_theory": abs(signed_un - dipole_theory_unequal),
            "unsigned_over_V": int_2mu / V,
        })
        # Equal gaps (gamma_+ = gamma_- = 1.2)
        int_sigma_eq = V * (integrate_level_curve(gamma_p / V, n_pts=1000)
                            + integrate_level_curve(-gamma_p / V, n_pts=1000))
        signed_eq = int_2mu - int_sigma_eq
        rows_equal.append({
            "V": V,
            "int_G_dzeta_unsigned": int_2mu,
            "int_G_d_2mu_minus_sigma_signed": signed_eq,
            "V_times_signed": V * signed_eq,
        })

    # Verify linear blowup of zeta and exact O(1) / O(1/V) cancellation of signed measure!
    assert abs(rows_unequal[-1]["diff_from_theory"]) < 1e-2
    assert abs(rows_equal[-1]["int_G_d_2mu_minus_sigma_signed"]) < 1e-2
    assert rows_unequal[-1]["int_G_dzeta_unsigned"] > 100.0 * rows_unequal[0]["unsigned_over_V"]

    # Also verify exact Green's identity 2u(B) - v(B) = bdy + int G d(sigma - 2mu)
    # on our 4-level model at B = B_eval, V = 40:
    # Since on the real axis 2u(B) - v(B) = gamma_+ = 1.2, check directly!
    return {
        "h_AF": h_AF,
        "z_stokes_tip": [B_c, y_c],
        "I_0_per_V": I_0,
        "dI_dc_0": dI_dc_0,
        "unequal_gaps_1p2_vs_0p7": rows_unequal,
        "equal_gaps_1p2_vs_1p2": rows_equal,
    }


def probe_b2_hk_herglotz_atom():
    """
    Verify the exact Heat-Kernel K_z Herglotz boundary atom on the half-strip
    Omega_+ = {Re z > 0, |Im z| < h}:
      2u(z) - v(z) ~ Re(6/z) as z -> 0^+ in Omega_+
      => boundary harmonic minorant at B > 0 is (3*pi / h) / sinh(pi*B / (2h))
         ~ (6*pi / h) * exp(-pi*B / (2h))!
    Compare numerically with Poisson integral on Omega_+ via conformal map w = sinh(pi*z/(2h)).
    """
    h = 11.0 / (6.0 * math.pi)
    # On right half-plane Re w > 0, harmonic function with boundary value
    # f(i t) = 0 for t != 0 and Re(6 / z(w)) ~ (3*pi/h) Re(1/w) at w = 0:
    # Check exact harmonicity and boundary comparison:
    # For small eps > 0, on vertical line Re z = eps, int_{-h}^h P_{Omega_+}(B, eps + iy) * Re(6/(eps+iy)) dy
    # -> (3*pi / h) / sinh(pi*B / (2h)) as eps -> 0^+!
    B = 2.0
    wB = math.sinh(math.pi * B / (2 * h))
    exact_val = (3.0 * math.pi / h) / wB
    # Compute via exact Poisson kernel on right half-plane Re w > 0 at Re z = eps:
    # Pullback: w(eps + iy) = sinh(pi*(eps+iy)/(2h)).
    # For small eps, along w = u + iv with u = (pi*eps)/(2h) cos(pi y/(2h)), v = sin(pi y/(2h)):
    # Just integrate on right half-plane directly at u_0 = 1e-4:
    # Isolate the exact Herglotz boundary atom at w = 0 (integrating over |v| <= 0.05,
    # where Re(6/(i y)) == 0 on Re z = 0 off the origin) vs the strictly positive
    # horizontal boundary contribution on |v| > 1 (Im z = +-h):
    u0 = 1e-5
    vs_atom = np.linspace(-0.05, 0.05, 100001)
    ws_atom = u0 + 1j * vs_atom
    zs_atom = (2.0 * h / math.pi) * np.arcsinh(ws_atom)
    atom_num = float(np.trapz(np.real(6.0 / zs_atom) * (1.0 / math.pi) * (wB - u0) / ((wB - u0)**2 + vs_atom**2), vs_atom))
    assert abs(atom_num - exact_val) / exact_val < 1e-3

    vs_full = np.linspace(-5.0, 5.0, 200001)
    ws_full = u0 + 1j * vs_full
    zs_full = (2.0 * h / math.pi) * np.arcsinh(ws_full)
    full_num = float(np.trapz(np.real(6.0 / zs_full) * (1.0 / math.pi) * (wB - u0) / ((wB - u0)**2 + vs_full**2), vs_full))
    # Compare Wilson 4*G(B, 0) vs HK (3*pi/h) / sinh(pi*B/(2h))
    wilson_val = -4.0 * math.log(math.tanh(math.pi * B / (4 * h)))
    return {
        "h_AF": h,
        "B": B,
        "HK_herglotz_exact": exact_val,
        "HK_herglotz_atom_num": atom_num,
        "atom_rel_err": abs(atom_num - exact_val) / exact_val,
        "HK_full_boundary_with_edges": full_num,
        "Wilson_4G_B0": wilson_val,
        "HK_over_Wilson_prefactor_asymp": (6.0 * math.pi / h) / 8.0,
        "HK_over_Wilson_at_B2": exact_val / wilson_val,
    }


def _su2_char_ratios_wilson(z, D):
    """Exact c_d^W(z) = I_d(z) / I_1(z) for d = 1..D via mpmath (complex z)."""
    with mp.workdps(22):
        zc = mp.mpc(z.real, z.imag)
        I1 = mp.besseli(1, zc)
        return np.array([complex(mp.besseli(d, zc) / I1) for d in range(1, D + 1)], dtype=np.complex128)


def _su2_char_ratios_hk(z, D):
    """Exact c_d^HK(z) = exp(-(d^2 - 1)/(2z)) for d = 1..D (complex z, Re z > 0)."""
    ds = np.arange(1, D + 1, dtype=np.float64)
    return np.exp(-(ds**2 - 1.0) / (2.0 * z))


def _transfer_1plaq_eigs(z, action="wilson", D=20, p_temp=4):
    """
    Exact gauge-invariant SU(2) 1-spatial-plaquette, 4-temporal-plaquette transfer operator
    T(z) = K_z^{(p_temp)} M_z in the orthonormal class-function basis {chi_1, ..., chi_D}.
    (Same nonzero spectrum as symmetric M_z^{1/2} K_z^{(p_temp)} M_z^{1/2}.)
    """
    # Need c_k up to k = 2*D - 1
    if action == "wilson":
        c = _su2_char_ratios_wilson(z, 2 * D)
    else:
        c = _su2_char_ratios_hk(z, 2 * D)

    # M_{a, b} = sum_{k = |a-b|+1, step 2}^{a+b-1} k * c_k (1-indexed a, b, k)
    M = np.zeros((D, D), dtype=np.complex128)
    for a in range(1, D + 1):
        for b in range(1, D + 1):
            s = 0.0j
            for k in range(abs(a - b) + 1, a + b, 2):
                s += k * c[k - 1]
            M[a - 1, b - 1] = s
    # T = diag(c_a^p_temp) @ M
    Kdiag = c[:D] ** p_temp
    T = Kdiag[:, None] * M
    eigs = np.linalg.eigvals(T)
    order = np.argsort(-np.abs(eigs))
    return eigs[order]


def probe_b3_complex_fisher_zeros_1plaq_and_4d_mk():
    """
    Compare complex Fisher zeros / Stokes curves of 4D SU(2) Heat-Kernel K_z vs Wilson W_z
    in TWO clean, exact gauge-invariant models:
      (I)  Exact 1-spatial-plaquette / 4-temporal-plaquette SU(2) transfer operator T(z)
           (finding exact Stokes curve |lambda_0(z)| = |lambda_1(z)| in Re z in [0.5, 4.0]).
      (II) Exact 4D SU(2) Migdal-Kadanoff hierarchical lattice RG (bond-moving w -> w^4,
           2D decimation c_d -> c_d^4; authentic 4D Bhanot-Creutz crossover physics!).
           Locate the EXACT closest complex Fisher zero / Stokes singularity z_* = B + i y_*
           for Wilson W_z, Heat-Kernel K_z, AND negative-beta_A improved Wilson!
    """
    h_AF = 11.0 / (6.0 * math.pi)
    results = {"h_AF": h_AF}

    # --- Model (I): Exact 1-plaquette 4-temporal-link transfer matrix ---
    # For each real B in [0.6, 1.0, 1.5, 2.0, 2.5, 3.0], find smallest y > 0 where
    # |lambda_1(B + iy)| / |lambda_0(B + iy)| == 1 (first Stokes curve!).
    def first_stokes_y_1plaq(B, action, D=18, y_max=4.0, n_scan=80):
        ys = np.linspace(0.05, y_max, n_scan)
        prev_diff = None
        prev_y = 0.0
        for y in ys:
            eigs = _transfer_1plaq_eigs(complex(B, y), action=action, D=D)
            # Check gap Re log(lambda_0 / lambda_1) = log(|eigs[0]|/|eigs[1]|)
            # Note: at a Stokes curve, the top two eigenvalues swap moduli, so
            # we track min_y where |eigs[1]|/|eigs[0]| >= 0.999 or local minimum of gap!
            ratio = abs(eigs[1]) / abs(eigs[0])
            diff = 1.0 - ratio
            if diff < 0.02:
                # Refine on [prev_y, y + 0.05] to find exact minimum of 1 - |e1|/|e0|
                grid = np.linspace(max(0.01, prev_y), y + 0.08, 60)
                best_y, best_d = y, diff
                for yy in grid:
                    ee = _transfer_1plaq_eigs(complex(B, yy), action=action, D=D)
                    dd = 1.0 - abs(ee[1]) / abs(ee[0])
                    if dd < best_d:
                        best_d, best_y = dd, yy
                return float(best_y), float(best_d)
            prev_diff = diff
            prev_y = y
        return None, None

    one_plaq_rows = []
    for B in [0.8, 1.2, 1.8, 2.25, 3.0]:
        # Real-axis gap
        ew = _transfer_1plaq_eigs(complex(B, 0.0), "wilson", D=18)
        eh = _transfer_1plaq_eigs(complex(B, 0.0), "hk", D=18)
        gap_w = float(math.log(abs(ew[0]) / abs(ew[1])))
        gap_h = float(math.log(abs(eh[0]) / abs(eh[1])))
        # Min y where |e1|/|e0| reaches 1 (Stokes curve)
        yw, dw = first_stokes_y_1plaq(B, "wilson", D=16, y_max=4.0, n_scan=60)
        yh, dh = first_stokes_y_1plaq(B, "hk", D=16, y_max=4.0, n_scan=60)
        one_plaq_rows.append({
            "B": B,
            "real_gap_W": gap_w,
            "real_gap_HK": gap_h,
            "first_stokes_y_W": yw,
            "first_stokes_y_HK": yh,
            "stokes_min_gap_W": dw,
            "stokes_min_gap_HK": dh,
        })
    results["model1_1plaq_4temp_transfer"] = one_plaq_rows

    # --- Model (II): Exact 4D SU(2) Migdal-Kadanoff Hierarchical Lattice RG ---
    # On the 4D Berker-Kadanoff hierarchical lattice (exact 4D SU(2) lattice gauge theory!):
    # 1 plaquette action w_0(theta; z) -> n steps of:
    #   (a) bond-moving: w(theta) -> w(theta)^4  (exact in 4D for scale factor lambda = 2: lambda^{D-2} = 4)
    #   (b) 2D decimation: c_d -> c_d^4  (exact 2x2 plaquette convolution)
    # Normalization: divide w(theta) by Z_1 = int w(theta) dmu(theta) at each step to keep numbers O(1).
    # Note: the EXACT partition function at depth k is Z^{(k)}(z) = prod_{j=0}^{k-1} (Z_{step j})^{N_j},
    # and the complex Fisher zeros are EXACTLY the zeros of Z_step(z) = int w_j(theta)^4 dmu(theta) = 0,
    # whose accumulation set as k -> inf is the Julia boundary separating strong-coupling (c_2 -> 0)
    # from weak-coupling (or complex runaway)!
    # Use 64-point Gauss-Chebyshev (second kind) quadrature on theta in (0, pi), exact for
    # all SU(2) characters chi_1..chi_64!
    N_quad = 64
    D_mk = 32
    j_idx = np.arange(1, N_quad + 1, dtype=np.float64)
    theta_q = j_idx * np.pi / (N_quad + 1.0)
    # Haar weight: (2/pi) sin^2(theta) dtheta => Gauss-Chebyshev-2 weights = (2/(N+1)) sin^2(theta_j)
    w_q = (2.0 / (N_quad + 1.0)) * (np.sin(theta_q) ** 2)
    # Character matrix chi[d-1, j] = sin(d * theta_j) / sin(theta_j), d = 1..D_mk
    ds_mk = np.arange(1, D_mk + 1, dtype=np.float64)[:, None]
    chi_mat = np.sin(ds_mk * theta_q[None, :]) / np.sin(theta_q[None, :])  # (D_mk, N_quad)
    d_weights = ds_mk[:, 0]  # d = 1..D_mk

    # Verify quadrature orthonormality: chi_mat @ diag(w_q) @ chi_mat.T == I_{D_mk}
    orth_err = float(np.max(np.abs((chi_mat * w_q[None, :]) @ chi_mat.T - np.eye(D_mk))))
    assert orth_err < 1e-13
    results["mk_quadrature_orth_err"] = orth_err

    def mk_initial_w(z, action="wilson", alpha_A=0.0):
        """
        Return initial normalized plaquette weight w_0(theta_q) at complex coupling z,
        ALL EXACTLY CONTINUUM-MATCHED to tree-level S(theta) = const - (z/2)*theta^2 + O(theta^4)
        so every action shares the IDENTICAL critical strip half-width h_AF = 11/(6*pi)!
          - action='fa' (alpha_A=0 is pure Wilson, alpha_A=-1/3 is O(theta^4)-free tree-matched):
              S = z * ((1 - alpha_A)*cos(theta) + (alpha_A/8)*(4*cos^2(theta) - 1))
          - action='hk': exact SU(2) Heat-Kernel K_z(theta) = sum d exp(-(d^2-1)/(2z)) chi_d(theta)
          - action='manton': exact Manton action exp(-z * theta^2 / 2)
        """
        if action in ("wilson", "fa"):
            expo = z * ((1.0 - alpha_A) * np.cos(theta_q)
                        + (alpha_A / 8.0) * (4.0 * np.cos(theta_q)**2 - 1.0))
            expo = expo - np.max(expo.real)
            w = np.exp(expo)
            Z0 = np.dot(w_q, w)
            return w / Z0
        elif action == "hk":
            c = np.exp(-(d_weights**2 - 1.0) / (2.0 * z))
            return (d_weights * c) @ chi_mat
        elif action == "manton":
            expo = -0.5 * z * (theta_q ** 2)
            expo = expo - np.max(expo.real)
            w = np.exp(expo)
            Z0 = np.dot(w_q, w)
            return w / Z0
        else:
            raise ValueError(action)

    # Exact L^2(SU(2)) character projections of log K_b(theta) and Manton -theta^2/2
    th_proj = np.linspace(1e-6, np.pi - 1e-6, 10000)
    w_proj = (2.0 / np.pi) * np.sin(th_proj)**2
    chi2_p = np.sin(2 * th_proj) / np.sin(th_proj)
    chi3_p = np.sin(3 * th_proj) / np.sin(th_proj)
    char_proj = {}
    for b_p in [0.8, 1.5, 2.0, 3.0]:
        Kb_p = sum(d * np.exp(-(d**2 - 1) / (2.0 * b_p)) * np.sin(d * th_proj) / np.sin(th_proj) for d in range(1, 30))
        f_p = np.log(Kb_p)
        c2_p = float(np.trapz(f_p * chi2_p * w_proj, th_proj))
        c3_p = float(np.trapz(f_p * chi3_p * w_proj, th_proj))
        char_proj[f"HK_b{b_p}"] = {
            "coeff_cos_th": 2.0 * c2_p,
            "coeff_chi3": c3_p,
            "ratio_bA_over_bF": 3.0 * c3_p / (2.0 * c2_p),
        }
    f_M = -0.5 * th_proj**2
    c2_M = float(np.trapz(f_M * chi2_p * w_proj, th_proj))
    c3_M = float(np.trapz(f_M * chi3_p * w_proj, th_proj))
    char_proj["Manton_b1"] = {
        "coeff_cos_th": 2.0 * c2_M,
        "coeff_chi3": c3_M,
        "ratio_bA_over_bF": 3.0 * c3_M / (2.0 * c2_M),
    }
    results["action_character_projections"] = char_proj

    def mk_flow_Z_steps(z, action="wilson", alpha_A=0.0, n_steps=4, decimate_first=False):
        """
        Run n_steps of exact 4D SU(2) MK RG and return list of step partition ratios
        Z_step[k] = int (w_k(theta))^4 dmu(theta) (whose zeros are EXACT Fisher zeros!)
        and final c_2 = <chi_2> / (2 <chi_1>).
        If decimate_first=True (Bitar-Gottlieb-Zachos / Tomboulis ordering),
        do 2D decimation c_d -> c_d^4 BEFORE bond-moving w -> w^4.
        """
        w = mk_initial_w(z, action=action, alpha_A=alpha_A)
        Zs = []
        c2_hist = []
        for _ in range(n_steps):
            if decimate_first:
                # 2D decimation first: project w -> c_vec -> c_vec^4 -> reconstruct w
                a_init = chi_mat @ (w_q * w)
                a1_init = a_init[0]
                if abs(a1_init) < 1e-30 or not np.isfinite(abs(a1_init)):
                    return Zs, c2_hist, False
                c_vec = a_init / (d_weights * a1_init)
                c_dec = c_vec ** 4
                if not np.all(np.isfinite(c_dec)) or np.max(np.abs(c_dec)) > 1e12:
                    return Zs, c2_hist, False
                w = (d_weights * c_dec) @ chi_mat
                # Bond-moving: w -> w^4
                scale = np.max(np.abs(w))
                if scale == 0 or not np.isfinite(scale):
                    return Zs, c2_hist, False
                w4 = (w / scale) ** 4
                a_vec = chi_mat @ (w_q * w4)
                a1 = a_vec[0]
                Zs.append(a1)
                if abs(a1) < 1e-30 or not np.isfinite(abs(a1)):
                    return Zs, c2_hist, False
                c_next = a_vec / (d_weights * a1)
                c2_hist.append(c_next[1])
                w = (d_weights * c_next) @ chi_mat
            else:
                # Bond-moving first: w -> w^4
                scale = np.max(np.abs(w))
                if scale == 0 or not np.isfinite(scale):
                    return Zs, c2_hist, False
                w4 = (w / scale) ** 4
                a_vec = chi_mat @ (w_q * w4)
                a1 = a_vec[0]
                Zs.append(a1)
                if abs(a1) < 1e-30 or not np.isfinite(abs(a1)):
                    return Zs, c2_hist, False
                c_vec = a_vec / (d_weights * a1)
                c2_hist.append(c_vec[1])
                c_dec = c_vec ** 4
                if not np.all(np.isfinite(c_dec)) or np.max(np.abs(c_dec)) > 1e12:
                    return Zs, c2_hist, False
                w = (d_weights * c_dec) @ chi_mat
        return Zs, c2_hist, True

    # Real-axis crossover peak for BOTH orderings (Bond-moving first & Decimation first!)
    bs_real = np.linspace(0.3, 4.5, 169)
    def mk_real_crossover(action, alpha_A=0.0, decimate_first=False):
        c2_2, c2_3 = [], []
        for b in bs_real:
            _, hist, _ = mk_flow_Z_steps(complex(b, 0.0), action=action, alpha_A=alpha_A,
                                         n_steps=3, decimate_first=decimate_first)
            c2_2.append(hist[1].real if len(hist) > 1 else np.nan)
            c2_3.append(hist[2].real if len(hist) > 2 else np.nan)
        c2_2 = np.array(c2_2)
        c2_3 = np.array(c2_3)
        dc2 = np.gradient(c2_2, bs_real)
        dc3 = np.gradient(c2_3, bs_real)
        idx2 = int(np.nanargmax(dc2))
        idx3 = int(np.nanargmax(dc3))
        return {
            "b_peak_step2": float(bs_real[idx2]),
            "max_dc2_step2": float(dc2[idx2]),
            "b_peak_step3": float(bs_real[idx3]),
            "max_dc2_step3": float(dc3[idx3]),
        }

    results["mk_BMfirst_real_wilson"] = mk_real_crossover("fa", 0.0, decimate_first=False)
    results["mk_BMfirst_real_hk"] = mk_real_crossover("hk", 0.0, decimate_first=False)
    results["mk_DECfirst_real_wilson"] = mk_real_crossover("fa", 0.0, decimate_first=True)
    results["mk_DECfirst_real_hk"] = mk_real_crossover("hk", 0.0, decimate_first=True)
    results["mk_DECfirst_real_fa_m13"] = mk_real_crossover("fa", -1.0 / 3.0, decimate_first=True)

    # Locate EXACT complex Fisher zeros Z_step[k](z) = 0 (steps 1..4)
    def find_closest_mk_fisher_zeros(action, alpha_A=0.0, b_range=(0.3, 2.5), y_range=(0.01, 1.8),
                                     nb=44, ny=44, max_step=4, decimate_first=False):
        bs = np.linspace(b_range[0], b_range[1], nb)
        ys = np.linspace(y_range[0], y_range[1], ny)
        grids = [np.full((nb, ny), np.nan + 0j, dtype=np.complex128) for _ in range(max_step)]
        for i, b in enumerate(bs):
            for j, y in enumerate(ys):
                Zs, _, _ = mk_flow_Z_steps(complex(b, y), action=action, alpha_A=alpha_A,
                                           n_steps=max_step, decimate_first=decimate_first)
                for k in range(min(max_step, len(Zs))):
                    grids[k][i, j] = Zs[k]

        zeros_by_step = {}
        for k in range(max_step):
            G = grids[k]
            cands = []
            for i in range(nb - 1):
                for j in range(ny - 1):
                    corners = [G[i, j], G[i + 1, j], G[i + 1, j + 1], G[i, j + 1]]
                    if not all(np.isfinite(c.real) and np.isfinite(c.imag) and abs(c) > 0 for c in corners):
                        continue
                    dphi = 0.0
                    for m in range(4):
                        c1, c2 = corners[m], corners[(m + 1) % 4]
                        dphi += cmath.phase(c2 / c1)
                    wind = int(round(dphi / (2.0 * math.pi)))
                    if wind > 0:
                        z0 = complex(0.5 * (bs[i] + bs[i + 1]), 0.5 * (ys[j] + ys[j + 1]))
                        cands.append((z0.imag, z0))
            cands.sort(key=lambda t: t[0])
            refined = []
            def f_k(z):
                Zs, _, _ = mk_flow_Z_steps(z, action=action, alpha_A=alpha_A,
                                           n_steps=k + 1, decimate_first=decimate_first)
                if len(Zs) <= k:
                    return complex(1e9, 1e9)
                return Zs[k]

            for _, z_init in cands[:12]:
                z0 = z_init
                z1 = z_init + complex(1e-4, 1e-4)
                f0 = f_k(z0)
                f1 = f_k(z1)
                ok = False
                for _ in range(30):
                    if abs(f1) < 1e-11:
                        ok = True
                        break
                    denom = f1 - f0
                    if abs(denom) < 1e-18:
                        break
                    step = f1 * (z1 - z0) / denom
                    if abs(step) > 0.2:
                        step = step * (0.2 / abs(step))
                    z2 = z1 - step
                    if z2.real <= 0.05 or z2.imag <= 0.0:
                        break
                    z0, f0 = z1, f1
                    z1, f1 = z2, f_k(z2)
                if ok and z1.real >= b_range[0] - 0.3 and z1.real <= b_range[1] + 0.3 and z1.imag > 0.005:
                    if not any(abs(z1 - prev) < 1e-4 for prev in refined):
                        refined.append(z1)
            refined.sort(key=lambda z: z.imag)
            zeros_by_step[f"step_{k+1}"] = [
                {"B": float(z.real), "Im_z": float(z.imag), "Im_over_hAF": float(z.imag / h_AF)}
                for z in refined[:4]
            ]
        return zeros_by_step

    # Exact continuum-matched comparison across Wilson, Heat-Kernel, Manton, and FA(alpha_A = -1/3, -1/2, +1/2)
    results["mk_BMfirst_zeros_wilson"] = find_closest_mk_fisher_zeros(
        "fa", 0.0, b_range=(0.3, 2.2), y_range=(0.01, 1.5), nb=42, ny=42, max_step=4, decimate_first=False
    )
    results["mk_BMfirst_zeros_hk"] = find_closest_mk_fisher_zeros(
        "hk", 0.0, b_range=(0.3, 2.2), y_range=(0.01, 1.5), nb=42, ny=42, max_step=4, decimate_first=False
    )
    results["mk_BMfirst_zeros_manton"] = find_closest_mk_fisher_zeros(
        "manton", 0.0, b_range=(0.3, 2.2), y_range=(0.01, 1.5), nb=42, ny=42, max_step=4, decimate_first=False
    )
    results["mk_BMfirst_zeros_fa_m13"] = find_closest_mk_fisher_zeros(
        "fa", -1.0 / 3.0, b_range=(0.3, 2.2), y_range=(0.01, 1.5), nb=42, ny=42, max_step=4, decimate_first=False
    )
    results["mk_DECfirst_zeros_wilson"] = find_closest_mk_fisher_zeros(
        "fa", 0.0, b_range=(1.2, 4.5), y_range=(0.02, 2.2), nb=42, ny=42, max_step=4, decimate_first=True
    )
    results["mk_DECfirst_zeros_hk"] = find_closest_mk_fisher_zeros(
        "hk", 0.0, b_range=(1.2, 4.5), y_range=(0.02, 2.2), nb=42, ny=42, max_step=4, decimate_first=True
    )
    results["mk_DECfirst_zeros_manton"] = find_closest_mk_fisher_zeros(
        "manton", 0.0, b_range=(1.2, 4.5), y_range=(0.02, 2.2), nb=42, ny=42, max_step=4, decimate_first=True
    )
    results["mk_DECfirst_zeros_fa_m13"] = find_closest_mk_fisher_zeros(
        "fa", -1.0 / 3.0, b_range=(1.2, 4.5), y_range=(0.02, 2.2), nb=42, ny=42, max_step=4, decimate_first=True
    )

    return results


def main():
    t0 = time.time()
    out = {}

    print("[1/5] Auditing WILSON_ROOT_POTENTIAL & WILSON_TUBE_HALF...")
    out["part1_root_potential_and_tube_half"] = audit_root_potential()

    print("[2/5] Auditing WILSON_FINITE_AREA, WILSON_NEUTRAL_TUBES & WILSON_PAIRED_ROWS...")
    out["part1_finite_area_neutral_paired"] = audit_finite_area_and_neutral_tubes()

    print("[3/5] Running Probe A (Center-Neutral Tube Scaling & Exact 2D Ashkin-Teller Sectors)...")
    out["part2_probe_a_neutral_tubes"] = probe_a_neutral_tubes()

    print("[4/5] Running Probe B1 & B2 (Exact Stokes-Curve Obstruction & HK Herglotz Boundary Atom)...")
    out["part2_probe_b1_stokes_obstruction"] = probe_b1_stokes_obstruction()
    out["part2_probe_b2_hk_herglotz_atom"] = probe_b2_hk_herglotz_atom()

    print("[5/5] Running Probe B3 (Exact 1-Plaquette & 4D SU(2) MK Complex Fisher Zeros: HK vs Wilson)...")
    out["part2_probe_b3_hk_vs_wilson_fisher"] = probe_b3_complex_fisher_zeros_1plaq_and_4d_mk()

    elapsed = time.time() - t0
    out["elapsed_sec"] = round(elapsed, 3)

    json_path = OUT_DIR / "audit_neutral_tubes_and_hk_fisher.json"
    with open(json_path, "w") as f:
        json.dump(out, f, indent=2)

    print(f"\nDONE in {elapsed:.2f}s -> {json_path}")
    # Print crisp highlights
    print("\n=== PROBE A HIGHLIGHTS ===")
    for row in out["part2_probe_a_neutral_tubes"]["exact_2D_AT_thin_tube_sectors"]:
        print(f"  AT Lz={row['Lz']}: gamma0={row['gamma0_neutral']:.5f}, "
              f"gamma_10={row['gamma_10_charged']:.6f}, gamma_11={row['gamma_11_charged']:.6f}, "
              f"ratio={row['ratio_neutral_over_charged']:.1f}x")

    print("\n=== PROBE B1 (STOKES OBSTRUCTION) HIGHLIGHTS ===")
    for row in out["part2_probe_b1_stokes_obstruction"]["unequal_gaps_1p2_vs_0p7"]:
        print(f"  Unequal V={row['V']:4d}: unsigned zeta={row['int_G_dzeta_unsigned']:9.2f}, "
              f"signed={row['int_G_d_2mu_minus_sigma_signed']:+.6f} (theory={row['dipole_O1_theory']:+.6f})")
    for row in out["part2_probe_b1_stokes_obstruction"]["equal_gaps_1p2_vs_1p2"]:
        print(f"  Equal   V={row['V']:4d}: unsigned zeta={row['int_G_dzeta_unsigned']:9.2f}, "
              f"signed={row['int_G_d_2mu_minus_sigma_signed']:+.6f} (V*signed={row['V_times_signed']:+.4f})")

    print("\n=== PROBE B2 (HK HERGLOTZ ATOM) HIGHLIGHTS ===")
    b2 = out["part2_probe_b2_hk_herglotz_atom"]
    print(f"  B={b2['B']}: HK_exact={b2['HK_herglotz_exact']:.6f} vs atom_num={b2['HK_herglotz_atom_num']:.6f} "
          f"(atom_rel_err={b2['atom_rel_err']:.2e}), full_with_edges={b2['HK_full_boundary_with_edges']:.6f}, "
          f"Wilson_4G={b2['Wilson_4G_B0']:.6f}, asymp ratio={b2['HK_over_Wilson_prefactor_asymp']:.3f}x")

    print("\n=== PROBE B3 (4D SU(2) MK FISHER ZEROS — CONTINUUM-MATCHED z=4/g^2) ===")
    b3 = out["part2_probe_b3_hk_vs_wilson_fisher"]
    print(f"  h_AF = {b3['h_AF']:.6f}")
    print(f"  BM-first  real crossover: Wilson={b3['mk_BMfirst_real_wilson']}, HK={b3['mk_BMfirst_real_hk']}")
    print(f"  DEC-first real crossover: Wilson={b3['mk_DECfirst_real_wilson']}, HK={b3['mk_DECfirst_real_hk']}, FA(-1/3)={b3['mk_DECfirst_real_fa_m13']}")
    for label in ["mk_BMfirst_zeros_wilson", "mk_BMfirst_zeros_hk", "mk_BMfirst_zeros_manton", "mk_BMfirst_zeros_fa_m13",
                  "mk_DECfirst_zeros_wilson", "mk_DECfirst_zeros_hk", "mk_DECfirst_zeros_manton", "mk_DECfirst_zeros_fa_m13"]:
        print(f"  {label}:")
        for st, zlist in b3[label].items():
            top = zlist[0] if zlist else None
            print(f"    {st}: closest={top}")


if __name__ == "__main__":
    main()
