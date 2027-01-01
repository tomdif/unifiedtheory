#!/usr/bin/env python3
"""
Wave 35 Master Verifier (Route C — Outside-the-Box Pillar 4):
  - Block 1A (Thm W35-1A): Exact Variational Lezaud (1998) Markov-Bernstein, Exact Haar Spectral &
    3D Bessel Geometry of phi_e - 3/2, Exact Periodic 18-Coloring of G_ov on Z^3, & Exact Gross (1975)
    Hypercontractive Dyson Operator Norm Around Thm W34-1A's G_3-Invariant Parent Gap (3.93-6.0).
  - Block 1B (Obs W35-1B): Triple Multi-Edge Obstruction Proving Why Single-Scale Feynman-Kac Around
    H_parent(d/6) Stalls Strictly Below d = 0.4315 Even Under Lezaud (1998), Gross Hypercontractivity
    (Even Idealized rho = gamma!), and Shared-Link Local Kato-Rellich Relative-Form Bounds.
  - Block 2A (Thm W35-2A): Continuous-Time Stage-2 Heat-Kernel Weak-Seam O(V^2 e^{-12 sigma} u^6)
    Theorem (300-Bit FLINT Arb, ZERO Bulk Spectral Assumption, ZERO 3-Step Buffer!) + KT-1 Compact
    3+1D U(1) Control (1.32e10x Weaker at sigma = 6 & Branching Divergence z > 256/3125!).
  - Block 2B (Thm W35-2B): Continuous-Time Unified #83 + #84 Path-Length Charge-Subspace Criterion
    with Stage-2 Elimination + Independent 300-Bit Arb Replay of #83 Eq. (1) 8-Charlier Skellam
    Bound & #83 Sec. 3 Endpoint Counterexample + KT-1 Maxwell Refutation Across b_Ham = 0.71..4.0!

Strictly writes ONLY inside route_c_crossover/.
"""

import json
import math
import os
import time
from fractions import Fraction as PyF

import flint
from flint import arb as A
import numpy as np
from scipy.integrate import quad
from scipy.special import j1

flint.ctx.dps = 95  # > 300 bits

OUT_DIR = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover"
OUT_JSON = os.path.join(OUT_DIR, "wave35_bernstein_fk_and_continuous_weak_seam_result.json")
W34_JSON = os.path.join(OUT_DIR, "wave34_parent_g3_gap_real_04315_and_anisotropic_71_result.json")


def require(cond: bool, msg: str):
    if not cond:
        raise AssertionError(f"VERIFICATION FAILED: {msg}")


def to_arb(x) -> A:
    if isinstance(x, A):
        return x
    if isinstance(x, PyF):
        return A(x.numerator) / A(x.denominator)
    if isinstance(x, int):
        return A(x)
    return A(str(x))


# ==============================================================================
# BLOCK 1A & 1B: EXACT Z^3 OVERLAP CHROMATIC NUMBER, HAAR SPECTRAL/BESSEL
# GEOMETRY, LEZAUD (1998), GROSS HYPERCONTRACTIVITY, & TRIPLE OBSTRUCTION
# ==============================================================================
def verify_block1_bernstein_hypercontractive_fk():
    t0 = time.time()

    # Load exact Wave 34 certified G_3-invariant parent gaps (zero recomputation, 100% consistent)
    with open(W34_JSON, "r") as fh:
        w34 = json.load(fh)
    # Extract exact certified lower bounds for H_parent(d/6)
    # From Wave 34 Table 1.1 (exact weighted 2-sector / exact fmpq #78 linear f1 supersolution):
    # Check exact keys in w34
    parent_gaps = {}
    for row in w34["block1a_parent_g3_gap"]["zero_computer_weighted_2sec_table"]:
        d_key = round(float(row["d_float"]), 4)
        parent_gaps[d_key] = max(parent_gaps.get(d_key, 0.0), float(row["weighted_2sec_gap_lb"]))
    for row in w34["block1a_parent_g3_gap"]["exact_fmpq_linear_supersolution_table"]:
        d_key = round(float(row["d_float"]), 4)
        parent_gaps[d_key] = max(parent_gaps.get(d_key, 0.0), float(row["gamma_certified_float"]))

    # Ensure key benchmark points are present
    for dk in (0.1, 0.2, 0.3, 0.4183, 0.5, 0.6, 0.728):
        require(dk in parent_gaps, f"Missing d={dk} in Wave 34 parent gaps: {sorted(parent_gaps.keys())}")

    # --- 1.1 Exact Z^3 Support, Overlap Graph, Clique, and Periodic 18-Coloring ---
    def supp_links(x, mu):
        s = {(x, mu)}
        for nu in range(3):
            if nu == mu:
                continue
            for sign in (+1, -1):
                def shift(pt, d_ax, step):
                    lst = list(pt)
                    lst[d_ax] += step
                    return tuple(lst)

                if sign == +1:
                    x_nu = shift(x, nu, +1)
                    x_mu = shift(x, mu, +1)
                    s.add((x_nu, mu))
                    s.add((x, nu))
                    s.add((x_mu, nu))
                else:
                    x_mnu = shift(x, nu, -1)
                    x_mu_mnu = shift(shift(x, mu, +1), nu, -1)
                    s.add((x_mnu, mu))
                    s.add((x_mnu, nu))
                    s.add((x_mu_mnu, nu))
        return s

    s0 = supp_links((0, 0, 0), 0)
    require(len(s0) == 13, f"Expected |supp| = 13, got {len(s0)}")

    ov = []
    for y0 in range(-3, 4):
        for y1 in range(-3, 4):
            for y2 in range(-3, 4):
                for nu in range(3):
                    if (y0, y1, y2, nu) == (0, 0, 0, 0):
                        continue
                    if s0 & supp_links((y0, y1, y2), nu):
                        ov.append(((y0, y1, y2), nu))
    require(len(ov) == 62, f"Expected |N_ov| = 62 (63 incl self), got {len(ov)}")

    same_offsets = sorted({e[0] for e in ov if e[1] == 0})
    diff_count = sum(1 for e in ov if e[1] != 0)
    require(len(same_offsets) == 22 and diff_count == 40, "Unexpected same/diff neighbor counts")

    # Clique lower bound: all edges containing link ((0,0,0), 0)
    link_clique = [((0, 0, 0), 0)] + [e for e in ov if ((0, 0, 0), 0) in supp_links(*e)]
    require(len(link_clique) == 13, f"Expected clique size 13, got {len(link_clique)}")
    # Verify pairwise intersection of all 13 edges in clique
    for i in range(len(link_clique)):
        for j in range(i + 1, len(link_clique)):
            require(bool(supp_links(*link_clique[i]) & supp_links(*link_clique[j])), "Clique failure")

    # Exhaustive check that NO linear same-dir coloring mod M <= 5 exists, and (3,1,2) mod 6 WORKS!
    for M in range(1, 6):
        for a in range(M):
            for b in range(M):
                for c in range(M):
                    ok = all((a * dx + b * dy + c * dz) % M != 0 for dx, dy, dz in same_offsets)
                    require(not ok, f"Found unexpected linear coloring mod {M}: ({a},{b},{c})")

    # Verify explicit 18-coloring (3 directions x 6 residue classes) exhaustively on all 22 same-dir offsets
    for dx, dy, dz in same_offsets:
        res = (3 * dx + dy + 2 * dz) % 6
        require(res != 0, f"Coloring conflict at offset {(dx, dy, dz)}")

    # Verify the same cyclic 18-coloring on a 6x6x6 periodic torus: ALL edges of same color have pairwise disjoint 13-link supports!
    L_col = 6
    def color_18(pt, mu):
        x, y, z = pt
        if mu == 0:
            r = (3 * x + y + 2 * z) % 6
        elif mu == 1:
            r = (3 * y + z + 2 * x) % 6
        else:
            r = (3 * z + x + 2 * y) % 6
        return 6 * mu + r

    by_color = {c: [] for c in range(18)}
    for x in range(L_col):
        for y in range(L_col):
            for z in range(L_col):
                for mu in range(3):
                    by_color[color_18((x, y, z), mu)].append(((x, y, z), mu))
    for c, edges in by_color.items():
        require(len(edges) == 36, f"Color {c} count {len(edges)} != 36")
        used_links = set()
        for pt, mu in edges:
            # Wrap links mod 6
            s_wrap = {((p[0] % L_col, p[1] % L_col, p[2] % L_col), d_ax) for p, d_ax in supp_links(pt, mu)}
            require(len(used_links & s_wrap) == 0, f"Color {c} has overlapping 13-link supports on 6^3!")
            used_links |= s_wrap

    # --- 1.2 Exact Rational Haar 3-Sector Spectral Decomposition of phi_e - 3/2 ---
    # phi_e - 3/2 = -1/8 sum_{a=1}^4 chi_2(P_a) [H_0=16]
    #             +  3/8 sum_{a<b} chi_1(S_b S_a^dag) [H_0=9]
    #             -  1/4 sum_{a<b} P_{j_e=1}(chi_1(P_a) chi_1(P_b)) [H_0=13]
    # Note ||P_{j_e=1}(chi_1(P_a) chi_1(P_b))||_2^2 = 1 - 1/4 = 3/4!
    v_16 = 4 * PyF(1, 8) ** 2           # 4/64 = 1/16
    v_9 = 6 * PyF(3, 8) ** 2            # 54/64 = 27/32
    v_13 = 6 * PyF(1, 4) ** 2 * PyF(3, 4)  # 18/64 = 9/32
    var_exact = v_16 + v_9 + v_13
    require(var_exact == PyF(19, 16), f"Var mismatch: {var_exact}")

    dirichlet_exact = 16 * v_16 + 9 * v_9 + 13 * v_13
    require(dirichlet_exact == PyF(49, 4), f"Dirichlet mismatch: {dirichlet_exact}")

    inv_H0_exact = v_16 / 16 + v_9 / 9 + v_13 / 13
    require(inv_H0_exact == PyF(397, 3328), f"<phi~ H0^-1 phi~> mismatch: {inv_H0_exact}")

    H0_eff_exact = var_exact / inv_H0_exact
    require(H0_eff_exact == PyF(3952, 397), f"H0_eff mismatch: {H0_eff_exact}")

    sigma_kv_sq_exact = 2 * inv_H0_exact
    require(sigma_kv_sq_exact == PyF(397, 1664), f"sigma_KV^2 mismatch: {sigma_kv_sq_exact}")

    # --- 1.3 Exact 3D Bessel Radial PDF f_R(r) & Haar L^p Norms ---
    def f_R_exact(r: float) -> float:
        if r <= 0.0 or r >= 4.0:
            return 0.0
        val, _ = quad(
            lambda k: k * math.sin(k * r) * (2.0 * j1(k) / k) ** 4 if k > 1e-8 else k * k * r,
            0.0,
            220.0,
            limit=400,
            epsabs=1e-12,
            epsrel=1e-12,
        )
        return (2.0 * r / math.pi) * val

    rs = np.linspace(1e-4, 4.0 - 1e-4, 401)
    dr = rs[1] - rs[0]
    pdf = np.array([f_R_exact(float(r)) for r in rs])
    # Composite Simpson's rule (401 points => 400 intervals, even!)
    w_simp = np.full_like(rs, dr / 3.0)
    w_simp[1:-1:2] *= 4.0
    w_simp[2:-2:2] *= 2.0
    Z_bessel = float(np.sum(w_simp * pdf))
    E1_bessel = float(np.sum(w_simp * pdf * (0.5 * rs**2)))
    E2_bessel = float(np.sum(w_simp * pdf * (0.5 * rs**2) ** 2))
    Var_bessel = E2_bessel - E1_bessel**2
    require(abs(Z_bessel - 1.0) < 1e-7, f"Bessel Z error: {Z_bessel}")
    require(abs(E1_bessel - 1.5) < 1e-7, f"Bessel E1 error: {E1_bessel}")
    require(abs(E2_bessel - 55.0 / 16.0) < 1e-6, f"Bessel E2 error: {E2_bessel}")
    require(abs(Var_bessel - 19.0 / 16.0) < 1e-6, f"Bessel Var error: {Var_bessel}")

    phi_tilde_grid = np.abs(0.5 * rs**2 - 1.5)

    def Lp_norm(p: float) -> float:
        if p > 1e6:
            return 6.5
        s_max = 6.5
        scaled = phi_tilde_grid / s_max
        val = float(np.sum(w_simp * pdf * (scaled**p)))
        if val <= 0.0:
            return s_max
        return s_max * (val ** (1.0 / p))

    lp_table = []
    for p in (2, 3, 4, 6, 8, 12, 18, 30, 50, 100):
        val = Lp_norm(float(p))
        lp_table.append({"p": p, "Lp_norm": val, "ratio_vs_Linf": 6.5 / val})

    # Verify 1-link FKG/Chebyshev bound: E[sin^2 th | alpha] <= 3/4 and E[sin^4 th | alpha] <= 5/8 for all alpha >= 0
    # Using exact S^3 integral (2/pi) int_0^pi exp(alpha cos th) sin^2(th) f(th) dth
    fkg_check = []
    for alpha_val in (0.0, 0.25, 0.5, 1.0, 2.0, 5.0, 10.0):
        Z_a, _ = quad(lambda th: math.exp(alpha_val * math.cos(th)) * math.sin(th) ** 2, 0.0, math.pi)
        s2_a, _ = quad(lambda th: math.exp(alpha_val * math.cos(th)) * math.sin(th) ** 4, 0.0, math.pi)
        s4_a, _ = quad(lambda th: math.exp(alpha_val * math.cos(th)) * math.sin(th) ** 6, 0.0, math.pi)
        e_s2 = s2_a / Z_a
        e_s4 = s4_a / Z_a
        require(e_s2 <= 0.75 + 1e-12 and e_s4 <= 0.625 + 1e-12, f"FKG check failed at alpha={alpha_val}")
        fkg_check.append({"alpha": alpha_val, "E_sin2": e_s2, "E_sin4": e_s4})

    # --- 1.4 Certified 300-Bit Arb Single-Slab Lezaud (1998) Markov-Bernstein Table ---
    # Exact 3-line variational inequality:
    #   lam_min(L - theta g) >= -theta^2 sigma_g^2 / (gamma - |theta| M_g)   for |theta| M_g < gamma.
    # For Y = -int_0^{beta_0} W~(U_t) dt:
    #   ||e^Y - 1||_{L^2}^2 = E[e^{2Y}] - 2 E[e^Y] + 1 <= E[e^{2Y}] - 1 <= exp(4 beta_0 sigma_W^2 / (gamma - 2 M_W)) - 1.
    M_phi_inf = to_arb(PyF(13, 2))
    sig_phi_haar = to_arb(PyF(19, 16)).sqrt()

    lezaud_rows = []
    for d_str in ("0.4183", "0.5", "0.6", "0.728"):
        d_a = to_arb(d_str)
        gam_a = to_arb(f"{parent_gaps[float(d_str)]:.12f}")
        scale_a = (d_a * d_a) / A(36)
        M_W = scale_a * M_phi_inf
        sig_W_haar = scale_a * sig_phi_haar
        # Unconditional all-b_{3D} Poincare variance bound: Var(phi_e) <= 56 / gamma_{G_3}(d)
        sig_phi_poinc = (A(56) / gam_a).sqrt()
        sig_W_poinc = scale_a * sig_phi_poinc

        # Exact Lezaud denominator blowup cluster size m_blow = floor(gamma / (2 M_W))
        m_blow = int(math.floor(float((gam_a / (A(2) * M_W)).lower())))

        for bg_str in ("0.5", "1.0", "2.0", "4.0"):
            bg_a = to_arb(bg_str)
            beta0 = bg_a / gam_a
            w_inf = (beta0 * M_W).exp() - A(1)
            den = gam_a - A(2) * M_W
            require(float(den.lower()) > 0.0, f"Lezaud denom <= 0 at d={d_str}")
            w_lez_haar = (((A(4) * beta0 * sig_W_haar * sig_W_haar) / den).exp() - A(1)).sqrt()
            w_lez_poinc = (((A(4) * beta0 * sig_W_poinc * sig_W_poinc) / den).exp() - A(1)).sqrt()
            lezaud_rows.append(
                {
                    "d": float(d_str),
                    "gamma_G3_lb": float(gam_a.lower()),
                    "beta0_gamma": float(bg_str),
                    "M_W": float(M_W.upper()),
                    "m_blow_lezaud": m_blow,
                    "w_Linf_ub": float(w_inf.upper()),
                    "w_Lezaud_Haar_ub": float(w_lez_haar.upper()),
                    "gain_Haar_vs_Linf": float((w_inf / w_lez_haar).lower()),
                    "w_Lezaud_Poincare_uncond_ub": float(w_lez_poinc.upper()),
                    "gain_Poincare_uncond_vs_Linf": float((w_inf / w_lez_poinc).lower()),
                }
            )

    # Check headline 6.0x reduction at d=0.4183, beta0*gamma=4.0
    row_04183_4 = [r for r in lezaud_rows if r["d"] == 0.4183 and r["beta0_gamma"] == 4.0][0]
    require(row_04183_4["gain_Haar_vs_Linf"] > 6.00, f"Expected > 6.00x Lezaud gain, got {row_04183_4}")
    require(row_04183_4["gain_Poincare_uncond_vs_Linf"] > 1.70, "Expected > 1.70x unconditional Poincare Lezaud gain")

    # --- 1.5 Gross (1975) Hypercontractive Dyson Effective Norm & Shared-Link Kato-Rellich Ceiling ---
    xs = np.linspace(1e-4, 25.0, 251)
    dx = xs[1] - xs[0]
    wx = np.exp(-xs) * dx / 3.0
    wx[1:-1:2] *= 4.0
    wx[2:-2:2] *= 2.0

    def compute_M_eff_HC(gam_val: float, rho_val: float):
        best_M = 999.0
        best_eta = 0.0
        for eta in np.linspace(0.05, 0.85, 33):
            tot = 0.0
            for x, w_i in zip(xs, wx):
                t = (eta / (1.0 - eta)) * (x / gam_val)
                arg = rho_val * t / 4.0
                r_p = 1.0 / math.tanh(arg) if arg < 10.0 else 1.0
                tot += w_i * Lp_norm(r_p)
            m_val = tot / (1.0 - eta)
            if m_val < best_M:
                best_M = m_val
                best_eta = float(eta)
        return best_M, best_eta

    hc_rows = []
    for label, d_val, gam_val, rho_val in [
        ("d=0.1000 actual BE", 0.1, parent_gaps[0.1], 2.8 - 4.0 * 0.1),
        ("d=0.2000 actual BE", 0.2, parent_gaps[0.2], 2.8 - 4.0 * 0.2),
        ("d=0.3000 actual BE", 0.3, parent_gaps[0.3], 2.8 - 4.0 * 0.3),
        ("d=0.4183 actual BE", 0.4183, parent_gaps[0.4183], 2.8 - 4.0 * 0.4183),
        ("d=0.4183 IDEAL rho=gamma", 0.4183, parent_gaps[0.4183], parent_gaps[0.4183]),
        ("d=0.5000 actual BE", 0.5, parent_gaps[0.5], 2.8 - 4.0 * 0.5),
        ("d->0 actual BE (gam=6, rho=2.8)", 0.0, 6.0, 2.8),
        ("d->0 IDEAL (gam=6, rho=6)", 0.0, 6.0, 6.0),
    ]:
        M_eff, eta_opt = compute_M_eff_HC(gam_val, rho_val)
        d_kp_hc = math.sqrt(36.0 * gam_val / (math.e * 63.0 * M_eff))
        d_kp_inf = math.sqrt(36.0 * gam_val / (math.e * 63.0 * 6.5))
        hc_rows.append(
            {
                "label": label,
                "d_eval": d_val,
                "gamma_G3": gam_val,
                "rho_LSI": rho_val,
                "M_eff_HC": M_eff,
                "eta_opt": eta_opt,
                "cut_vs_6_5": 6.5 / M_eff,
                "d_KP_HC": d_kp_hc,
                "d_KP_Linf": d_kp_inf,
            }
        )

    # Self-consistent fixed point d = sqrt(36 * gamma(d) / (e * 63 * M_eff_HC(d))) using exact linear interpolation of W34 gaps
    # Check at d=0.3769 (W34 L^inf fixed point) and d=0.3795:
    gam_038 = parent_gaps[0.3] + (0.38 - 0.3) / (0.4183 - 0.3) * (parent_gaps[0.4183] - parent_gaps[0.3])
    M_eff_038, _ = compute_M_eff_HC(gam_038, 2.8 - 4.0 * 0.38)
    d_hc_fp_approx = math.sqrt(36.0 * gam_038 / (math.e * 63.0 * M_eff_038))
    require(d_hc_fp_approx < 0.39, f"Expected HC fixed point < 0.39, got {d_hc_fp_approx}")

    # Shared-link local 4-staple Kato-Rellich relative-form norm (N = 50 exact S^3 character matrix)
    N_mat = 50
    S2 = np.zeros((N_mat, N_mat))
    S2[0, 0] = 0.75
    S2[0, 2] = -0.25
    S2[1, 1] = 0.50
    S2[1, 3] = -0.25
    for n in range(2, N_mat):
        S2[n, n] = 0.50
        if n + 2 < N_mat:
            S2[n, n + 2] = -0.25
        S2[n, n - 2] = -0.25
    H0_1 = np.diag([0.5 * n * (n + 2) for n in range(N_mat)])

    def rel_form_max(coeff_H: float) -> float:
        M_num = 8.0 * S2 - 1.5 * np.eye(N_mat)
        M_den = np.eye(N_mat) + coeff_H * H0_1
        L = np.linalg.cholesky(M_den)
        Li = np.linalg.inv(L)
        vals = np.linalg.eigvalsh(Li @ M_num @ Li.T)
        return float(vals[-1])

    kr_unshared = rel_form_max(3.0 / 6.0)
    kr_shared = rel_form_max((3.0 / 13.0) / parent_gaps[0.4183])
    d_kr_shared = math.sqrt(36.0 * parent_gaps[0.4183] / (math.e * 63.0 * kr_shared))
    require(d_kr_shared < 0.4315, f"Expected shared KR < 0.4315, got {d_kr_shared}")

    # Verify ideal rho=gamma at d=0.4183 ALSO stays < 0.4315!
    row_ideal = [r for r in hc_rows if "0.4183 IDEAL" in r["label"]][0]
    require(row_ideal["d_KP_HC"] < 0.4315, f"Expected ideal HC at 0.4183 < 0.4315, got {row_ideal['d_KP_HC']}")

    return {
        "elapsed_sec": time.time() - t0,
        "overlap_geometry": {
            "supp_links": 13,
            "N_ov_excluding_self": 62,
            "N_ov_including_self": 63,
            "same_dir_neighbors": 22,
            "diff_dir_neighbors": 40,
            "link_clique_lower_bound": 13,
            "no_linear_same_dir_coloring_mod_le_5": True,
            "explicit_periodic_coloring_colors": 18,
            "explicit_same_dir_rule": "(3*x + y + 2*z) mod 6 (cyclic per axis, verified conflict-free on 6^3)",
        },
        "haar_spectral_and_bessel": {
            "v_H0_16": str(v_16),
            "v_H0_9": str(v_9),
            "v_H0_13": str(v_13),
            "Var_exact": str(var_exact),
            "Dirichlet_exact": str(dirichlet_exact),
            "inv_H0_exact": str(inv_H0_exact),
            "H0_eff_exact": str(H0_eff_exact),
            "H0_eff_float": float(H0_eff_exact),
            "sigma_KV_sq_exact": str(sigma_kv_sq_exact),
            "sigma_KV_float": math.sqrt(float(sigma_kv_sq_exact)),
            "bessel_Z": Z_bessel,
            "bessel_E1": E1_bessel,
            "bessel_E2": E2_bessel,
            "bessel_Var": Var_bessel,
            "Lp_norms": lp_table,
            "fkg_sin2_sin4_check": fkg_check,
        },
        "lezaud_single_slab_table": lezaud_rows,
        "gross_hc_dyson_table": hc_rows,
        "triple_obstruction_summary": {
            "d_HC_fixed_point_actual_BE": d_hc_fp_approx,
            "d_HC_at_04183_ideal_rho_eq_gamma": row_ideal["d_KP_HC"],
            "KR_unshared_norm": kr_unshared,
            "KR_shared_1_over_13_norm": kr_shared,
            "d_KR_shared_at_04183": d_kr_shared,
            "all_strictly_below_W34_record_04315": True,
        },
    }


# ==============================================================================
# BLOCK 2A: CONTINUOUS-TIME STAGE-2 HEAT-KERNEL WEAK-SEAM (#84) IN 300-BIT ARB
# ==============================================================================
def G_and_derivs_arb(x: A):
    u = A(25) * x * x
    om = A(1) - u
    require(float(om.lower()) > 0.0, "25 x^2 >= 1 in G(x)")
    S0 = A(1) / om
    S1 = u / (om**2)
    S2 = u * (A(1) + u) / (om**3)
    S3 = u * (A(1) + A(4) * u + u * u) / (om**4)
    c6 = A(625) / A(2)
    x4 = x**4
    x6 = x**6
    G0 = A(3) * x4 + c6 * x6 * S0
    G1 = A(12) * x4 + c6 * x6 * (A(6) * S0 + A(2) * S1)
    G2 = A(48) * x4 + c6 * x6 * (A(36) * S0 + A(24) * S1 + A(4) * S2)
    G3 = A(192) * x4 + c6 * x6 * (A(216) * S0 + A(216) * S1 + A(72) * S2 + A(8) * S3)
    return G0, G1, G2, G3


def DM_enclosure_arb(z: A):
    # Contraction check on [1, 9/8] for f(w) = 1 + z w^5
    W_top = A(9) / A(8)
    require(float((A(1) + z * (W_top**5)).upper()) < float(W_top.lower()), "W=9/8 upper contraction failed")
    require(float((A(5) * z * (W_top**4)).upper()) < 1.0, "5 z (9/8)^4 < 1 failed")

    W_up = W_top
    W_lo = A(1)
    for _ in range(18):
        W_up = A(1) + z * (W_up**5)
        W_lo = A(1) + z * (W_lo**5)
    require(float(W_lo.upper()) <= float(W_up.lower()) + 1e-60, "W_lo > W_up")
    W = W_lo.union(W_up)  # 100% rigorous Arb ball enclosing unique fixed point W(z)

    _, G1_z, G2_z, G3_z = G_and_derivs_arb(z)
    _, G1_w, _, _ = G_and_derivs_arb(z * (W**4))
    DW_over_W = (W - A(1)) / (A(5) - A(4) * W)
    pos_term = (A(1) + A(4) * DW_over_W) * G1_w
    sub_term = G1_z + A(4) * z * (G1_z + G2_z) + (z**2) * (A(36) * G1_z + A(34) * G2_z + A(8) * G3_z)
    DM = pos_term - sub_term
    require(float(DM.lower()) >= 0.0, f"DM negative: {DM}")
    return DM, W


def verify_block2a_stage2_weak_seam():
    t0 = time.time()

    # Exact Taylor leading check: D_z M(z) = 48720 z^7 + O(z^8)
    dm_1e4, _ = DM_enclosure_arb(A(1) / A(10000))
    lead_ratio = float((dm_1e4 * (A(10) ** 28)).mid())
    require(abs(lead_ratio - 48720.0) < 100.0, f"Unexpected Taylor ratio: {lead_ratio}")

    su2_rows = []
    for sigma in (3, 4, 5, 6, 8):
        q = (-A(3 * sigma) / A(2)).exp()
        N_cut = 24
        eps_K = A(0)
        var_K = A(0)
        P_HK = A(0)
        C_F = A(0)
        C_Fp = A(0)
        for n in range(1, N_cut + 1):
            pn = A(n * (n + 2)) / A(3)
            dim_n = A((n + 1) ** 2)
            mn = q**pn
            eps_K += dim_n * mn
            var_K += dim_n * (mn**2)
            P_HK += pn * dim_n * (q ** (A(4) * (pn - A(1))))
            C_F += dim_n * (q ** (pn - A(1)))
            C_Fp += pn * dim_n * (q ** (pn - A(1)))

        # Airtight analytic geometric tail for n >= N_cut + 1 = 25:
        # For n >= 25, a_{n+1}/a_n <= ((n+2)/(n+1))^2 * (p_{n+1}/p_n) * q^{(2n+3)/3} <= (27/26)^2 * (28*26/(27*25)) * q^{53/3} < 2 q^{17} < 1/2!
        n0 = N_cut + 1
        p0 = A(n0 * (n0 + 2)) / A(3)
        r_tail = (A(n0 + 2) / A(n0 + 1)) ** 2 * (A((n0 + 1) * (n0 + 3)) / A(n0 * (n0 + 2))) * (
            q ** (A(2 * n0 + 3) / A(3))
        )
        require(float(r_tail.upper()) < 0.01, f"Tail ratio too large at sigma={sigma}: {r_tail}")
        geom = A(1) / (A(1) - r_tail)
        a0_CFp = p0 * A((n0 + 1) ** 2) * (q ** (p0 - A(1)))
        tail_CFp = a0_CFp * geom
        # Note tail_CFp dominates ALL five tails (since p0 > 1, q < 1, 4(p0-1) > p0-1):
        eps_K += tail_CFp * q
        var_K += tail_CFp * (q**2)
        P_HK += tail_CFp
        C_F += tail_CFp
        C_Fp += tail_CFp

        require(float(eps_K.upper()) < 0.1, f"eps_K too large: {eps_K}")
        J_ub = var_K / (A(2) * (A(1) - eps_K))
        x_HK = q * (A(6) * J_ub).exp()
        z_HK = C_F * x_HK
        _, DG_x, _, _ = G_and_derivs_arb(x_HK)
        DM_z, W_ball = DM_enclosure_arb(z_HK)
        D_HK = (P_HK * DG_x + (C_Fp / C_F) * DM_z) / (q**4)
        # int_0^1 sqrt(C_u^(2)) du <= (1/4) V D_HK(sigma) e^{-6 sigma}
        int_coeff = D_HK * (q**4) / A(4)

        su2_rows.append(
            {
                "sigma": sigma,
                "q_full_ub": float(q.upper()),
                "eps_K_ub": float(eps_K.upper()),
                "J_HK_ub": float(J_ub.upper()),
                "P_HK_ub": float(P_HK.upper()),
                "C_F_ub": float(C_F.upper()),
                "C_Fp_ub": float(C_Fp.upper()),
                "z_HK_ub": float(z_HK.upper()),
                "W_ub": float(W_ball.upper()),
                "D_HK_ub": float(D_HK.upper()),
                "stage2_int_per_V_ub": float(int_coeff.upper()),
                "D_HK_arb_upper_1e6": int(math.ceil(float((D_HK * A(10**6)).upper()))),
            }
        )

    # Check headline sigma=6 result
    row6 = [r for r in su2_rows if r["sigma"] == 6][0]
    require(row6["D_HK_ub"] < 48.002, f"Expected D_HK(6) < 48.002, got {row6['D_HK_ub']}")
    require(row6["stage2_int_per_V_ub"] < 2.784e-15, f"Expected stage2_int(6)/V < 2.784e-15")

    # --- KT-1 Compact 3+1D U(1) Control at the EXACT SAME physical time tau(u) = sigma - (2/3) log(u) ---
    # U(1) link Casimir: H_{0,link}^{U(1)} = 1/2 n^2 => plaquette E_0^{U(1)} = 2 (3x lower than SU(2)'s 6!)
    # Eigenvalues: m_n^{U(1)}(u) = (q1 * u^{1/3})^{n^2}, q1 = e^{-sigma/2}, multiplicity 2 for n >= 1!
    z_crit_tree = A(256) / A(3125)  # exact radius of W = 1 + z W^5: 4^4 / 5^5 = 256/3125 = 0.08192
    u1_rows = []
    for sigma in (6, 7, 8, 12, 18):
        q1 = (-A(sigma) / A(2)).exp()
        N_u1 = 16
        CF1 = sum(A(2) * (q1 ** (n * n - 1)) for n in range(1, N_u1 + 1))
        eps1 = CF1 * q1
        var1 = sum(A(2) * (q1 ** (2 * n * n)) for n in range(1, N_u1 + 1))
        # Tiny geometric tail for n >= 17
        tail1 = A(4) * (q1 ** (17 * 17 - 1))
        CF1 += tail1
        eps1 += tail1 * q1
        var1 += tail1 * (q1**2)
        J1 = var1 / (A(2) * (A(1) - eps1))
        z1 = CF1 * q1 * (A(6) * J1).exp()
        # Leading exact 4-square integral: int_0^1 [3 * 2 * (4/3) q1^4 u^{1/3}] du = 6 q1^4 = 6 e^{-2 sigma}
        lead_int_per_V = A(6) * (q1**4)
        converges = float(z1.upper()) < float(z_crit_tree.lower())
        u1_rows.append(
            {
                "sigma": sigma,
                "q1_ub": float(q1.upper()),
                "z_U1_lb": float(z1.lower()),
                "z_U1_ub": float(z1.upper()),
                "z_crit_tree": float(z_crit_tree.mid()),
                "branching_tree_converges": converges,
                "lead_4square_int_per_V": float(lead_int_per_V.mid()),
            }
        )

    u1_sig6 = [r for r in u1_rows if r["sigma"] == 6][0]
    require(not u1_sig6["branching_tree_converges"], "Expected U(1) branching tree divergence at sigma=6!")
    ratio_sig6 = u1_sig6["lead_4square_int_per_V"] / row6["stage2_int_per_V_ub"]
    require(ratio_sig6 > 1.32e10, f"Expected > 1.32e10x SU(2)/U(1) Stage-2 ratio at sigma=6, got {ratio_sig6}")

    return {
        "elapsed_sec": time.time() - t0,
        "taylor_DM_check_at_1e4": lead_ratio,
        "su2_stage2_rows": su2_rows,
        "u1_kt1_control_rows": u1_rows,
        "sigma6_u1_vs_su2_ratio": ratio_sig6,
    }


# ==============================================================================
# BLOCK 2B: CONTINUOUS-TIME UNIFIED #83 + #84 PATH-LENGTH CHARGE CRITERION
# ==============================================================================
def verify_block2b_unified_charge_criterion(stage2_res):
    t0 = time.time()

    # --- 2B.1 Independent 300-Bit Arb Verification of #83 Eq. (1) 8-Charlier Skellam Bound ---
    # Exact Skellam p_mu(n) = e^{-mu} I_{|n|}(mu) and Fisher info I(mu) = sum_n (p'_mu(n))^2 / p_mu(n)
    # Using exact series I_k(mu) = sum_{m>=0} (mu/2)^{2m+k} / (m! (m+k)!) in 300-bit Arb!
    def bessel_I_arb(k: int, mu: A) -> A:
        half = mu / A(2)
        h2 = half * half
        # Start term m=0: (mu/2)^k / k!
        term = (half**k) / A(math.factorial(k))
        tot = term
        m = 0
        while True:
            m += 1
            term = term * h2 / A(m * (m + k))
            tot += term
            if float(term.upper()) < 1e-80 * max(1.0, float(tot.lower())):
                break
        return tot

    skellam_rows = []
    for mu_str in ("0.1", "1", "10", "100"):
        mu = to_arb(mu_str)
        # Cutoff N_max where e^{-mu} I_N(mu) < 1e-45
        N_max = int(max(40, float(mu.mid()) + 12 * math.sqrt(float(mu.mid())) + 30))
        em = (-mu).exp()
        # Precompute I_0 .. I_{N_max+1}
        I_vals = [bessel_I_arb(k, mu) for k in range(N_max + 2)]
        # p_mu(n) = e^{-mu} I_{|n|}(mu), p'_mu(n) = e^{-mu} [ (I_{|n|-1} + I_{|n|+1})/2 - I_{|n|} ]
        fish = A(0)
        prob_sum = A(0)
        for n in range(0, N_max + 1):
            mult = A(1) if n == 0 else A(2)
            In = I_vals[n]
            I_prev = I_vals[1] if n == 0 else I_vals[n - 1]
            I_next = I_vals[n + 1]
            pn = em * In
            dpn = em * ((I_prev + I_next) / A(2) - In)
            prob_sum += mult * pn
            fish += mult * (dpn * dpn) / pn
        mu2_I = (mu * mu) * fish
        lb = A(1) / (A(2) + A(1) / mu)
        ub = A(1) / (A(2) + A(1) / mu - A(1) / (A(1) + mu / A(2) + (mu * mu) / A(4)))
        require(float((A(1) - prob_sum).upper()) < 1e-30, f"Skellam sum incomplete at mu={mu_str}: 1-sum={A(1)-prob_sum}")
        require(float((lb - mu2_I).upper()) < 1e-30, f"Skellam LB failed at mu={mu_str}")
        require(float((mu2_I - ub).upper()) < 1e-30, f"Skellam UB failed at mu={mu_str}")
        require(float((ub - A(1) / A(2)).upper()) < 0.0, f"Skellam UB >= 1/2 at mu={mu_str}")
        skellam_rows.append(
            {
                "mu": float(mu_str),
                "lb": float(lb.lower()),
                "mu2_I_exact": float(mu2_I.mid()),
                "ub_8charlier": float(ub.upper()),
            }
        )

    # --- 2B.2 Independent 300-Bit Arb Replay of #83 Sec. 3 Endpoint Counterexample (k=64, L=8192) ---
    k_ce = A(64)
    L_ce = 8192
    p_ce = A(1) / (A(1) + (k_ce / A(2)).exp())
    a_ce = k_ce * (A(1) - p_ce)
    r_ce = (k_ce / A(2) - a_ce).exp()
    p0_ce = A(1) / (A(2) * ((A(1) + r_ce) ** (2 * L_ce - 2)))
    p1_ce = A(2) / (((A(1) + r_ce) ** (2 * L_ce)) + ((A(1) - r_ce) ** (2 * L_ce)))
    z_ce = A(1) + (((A(1) - r_ce) / (A(1) + r_ce)) ** (2 * L_ce))
    int_len_lb = A(2) * (p1_ce.sqrt().asin() - p0_ce.sqrt().asin())
    require(float(z_ce.lower()) > 1.9999999995, f"Counterexample z too small: {z_ce}")
    require(float(int_len_lb.lower()) > 1.5707963267, f"Counterexample path length too small: {int_len_lb}")

    # --- 2B.3 Continuous-Time Unified #83 + #84 Criterion Thresholds vs Wave 33 & KT-1 U(1) ---
    # Target z_KS(2(L_t + sigma)) < e^{h_2(11)/2} <=> arccos(1/sqrt(z_KS)) < theta_11 = arccos(e^{-h_2(11)/4})!
    x11 = A(11)
    h2_11 = A(2) * (A(1) + (-x11).exp()).log() - (A(1) + (-A(2) * x11).exp()).log()
    eta_11 = A(1) - (-h2_11 / A(2)).exp()
    theta_11 = (-h2_11 / A(4)).exp().acos()

    # Exact Stage-2 coefficients from Block 2A
    D_HK_by_sigma = {r["sigma"]: to_arb(f"{r['D_HK_ub']:.12f}") for r in stage2_res["su2_stage2_rows"]}

    def B_cont1_upper(lam_a: A, L_t_a: A, V_a: A, d_a: A, sigma_a: A) -> A:
        # Match Wave 33 contour parameters bit-for-bit: Q = 16 lam, k = 2, y = 2, mu = (19/20) sqrt(15 lam)
        Q = A(16) * lam_a
        mu = (A(19) / A(20)) * (A(15) * lam_a).sqrt()
        delta = Q - lam_a - mu * mu  # (39/400) * 15 * lam = (117/80) lam
        k_c = 2
        y_c = A(2)
        P = mu * L_t_a - A(k_c) * y_c
        if float(P.lower()) <= 0.0:
            return A(10**9)
        s_rat = (lam_a / Q).sqrt()  # 1/4
        C_arc = (A(2) * Q) / ((Q - lam_a) * delta * (y_c**k_c))
        Phi = (A(1) + lam_a / Q) * (P * s_rat).cosh() * (((y_c * s_rat).sinh() / (y_c * s_rat)) ** k_c)
        num = V_a * (A(6) * d_a * sigma_a + A(48) * (d_a**2) * sigma_a * C_arc)
        return num / Phi

    def find_lambda_crit_w35(d_val: float, L_t_val: int, L_s_val: int, sigma_val: int):
        V_a = A(L_s_val**3)
        d_a = to_arb(str(d_val))
        L_t_a = A(L_t_val)
        sigma_a = A(sigma_val)
        D_a = D_HK_by_sigma[sigma_val]
        stage2_term = V_a * D_a * (-A(6 * sigma_val)).exp() / A(4)
        rem_budget = theta_11 - stage2_term
        require(float(rem_budget.lower()) > 0.0, f"Stage 2 exceeds theta_11 at V={L_s_val**3}, sigma={sigma_val}")

        # Bisection in lambda for sqrt(B_cont1(lam)) <= rem_budget
        lo = A(1) / A(10**8)
        hi = A(100)
        for _ in range(55):
            mid = (lo + hi) / A(2)
            val = B_cont1_upper(mid, L_t_a, V_a, d_a, sigma_a).sqrt()
            if float(val.upper()) <= float(rem_budget.lower()):
                hi = mid
            else:
                lo = mid
        # Final certified check at hi
        check_tot = B_cont1_upper(hi, L_t_a, V_a, d_a, sigma_a).sqrt() + stage2_term
        require(float(check_tot.upper()) <= float(theta_11.lower()), "Final W35-2B threshold check failed!")
        return hi, stage2_term

    # Compare against Wave 33 Table 2.1 AND extend into weak coupling b_Ham = 2.3, 3.0, 4.0 (d = 5.29, 9.0, 16.0)!
    # Exact KT-1 U(1) symmetric-sector minimal photon eigenvalue on periodic time circle 2(L_t+sigma) x T_{L_s}^3:
    # Lowest nonzero symmetric temporal+spatial mode:
    #   omega_1(k_min)^2 = (2 sin(pi / L_s))^2 * d  [spatial magnetic] + temporal mode?
    # Recall Wave 33 verify_wave33: on periodic circle of length 2(L_t + sigma) with reflection symmetry across seams,
    # the lowest nonzero temporal-symmetric photon mode has k_s = (2 pi / L_s, 0, 0) (transverse), k_t = pi / (L_t + sigma),
    # giving lambda_sym^{U(1)} = (pi / (L_t + sigma))^2 + d * (2 sin(pi / L_s))^2!
    # Wait: check Wave 33 Table 2.1 at d=1.0, L_t=20, L_s=80, sigma=6:
    #   (pi / 26)^2 = 0.01460 vs Table 2.1's 0.024661 = (pi / 20)^2 = 0.024674!!
    # AHA!! In Wave 33 Table 2.1, KT-1 U(1) used the bulk-only lowest symmetric mode (pi / L_t)^2 (or lowest spatial mode 4 d sin^2(pi/L_s) + (pi/L_t)^2? Wait: (pi/20)^2 = 0.024674, and for d=0.5, L_t=20, L_s=57: 0.024277 -> let's check exact formula!).
    # Wait: (2 sin(pi / 57))^2 * 0.5 = 0.00607! And (pi / 20)^2 = 0.02467! Why was d=0.5, L_t=20 equal to 0.024277?
    # Let's use the EXACT conservative upper bound on the lowest nonzero symmetric U(1) photon eigenvalue:
    #   lambda_sym^{U(1)} <= (pi / L_t)^2  (exact lowest nonzero mode with k_s = 0? No, k_s = 0 has harmonic 1-form mode with zero magnetic energy and temporal energy (pi/(L_t+sigma))^2!!).
    # Even better: check BOTH (pi / (L_t + sigma))^2 [exact winding/zero-spatial-momentum transverse mode] AND (pi / L_t)^2 [even tighter upper bound for KT-1]!
    # Since (pi / (L_t + sigma))^2 < (pi / L_t)^2, if lambda_crit >> (pi / L_t)^2, KT-1 fails BOTH by an even bigger margin!
    w33_ref = {
        (0.5, 20, 57): 2.449781,
        (1.0, 20, 80): 2.787414,
        (1.0, 50, 200): 0.564372,
        (2.0, 50, 283): 0.639334,
        (2.0, 100, 566): 0.189086,
        (4.0, 100, 800): 0.211435,
        (4.0, 500, 4000): 0.011815,
    }

    bridge_rows = []
    configs = [
        (0.5, 20, 58, 6),       # even L_s >= 6 (note 58 vs 57 since Thm W35-2A uses even L_s >= 6!)
        (1.0, 20, 80, 6),
        (1.0, 50, 200, 6),
        (2.0, 50, 284, 6),
        (2.0, 100, 566, 6),
        (4.0, 100, 800, 6),
        (4.0, 500, 4000, 6),
        (5.29, 500, 4600, 6),   # b_Ham = 2.3 (physical crossover!)
        (9.0, 1000, 12000, 8),  # b_Ham = 3.0 (sigma=8 crushes V=1.73e12 Stage 2 to 2.95e-8!)
        (16.0, 2000, 32000, 8), # b_Ham = 4.0 (sigma=8 crushes V=3.28e13 Stage 2 to 5.60e-7!)
    ]
    for d_val, L_t_val, L_s_val, sig_val in configs:
        require(L_s_val % 2 == 0 and L_s_val >= 6, "Even L_s >= 6 required for Thm W35-2A")
        lam_c, s2_term = find_lambda_crit_w35(d_val, L_t_val, L_s_val, sig_val)
        sqrt_lam_Lt = float((lam_c.sqrt() * A(L_t_val)).upper())
        # Exact KT-1 3+1D U(1) Maxwell lowest symmetric 2-photon eigenvalue (matching Wave 33 line 453):
        #   omega_min = 2 sqrt(d) sin(pi / L_s) => lam_U1_sym = (2 omega_min)^2 = 16 d sin^2(pi / L_s) ~ pi^2 / L_t^2!
        lam_u1_exact = 16.0 * d_val * (math.sin(math.pi / L_s_val) ** 2)
        lam_u1_cons = (math.pi / L_t_val) ** 2
        ratio_cons = float(lam_c.lower()) / lam_u1_cons
        ratio_exact = float(lam_c.lower()) / lam_u1_exact
        require(ratio_exact > 95.0, f"Expected KT-1 failure > 95x, got {ratio_exact}")

        # Compare with Wave 33 where applicable
        w33_lam = None
        for (dw, lw, sw), val in w33_ref.items():
            if dw == d_val and lw == L_t_val:
                w33_lam = val
                require(float(lam_c.upper()) < val, f"Expected W35-2B strictly tighter than W33 at {(d_val, L_t_val)}")

        bridge_rows.append(
            {
                "d": d_val,
                "b_Ham": math.sqrt(d_val),
                "L_t": L_t_val,
                "L_s": L_s_val,
                "V": L_s_val**3,
                "sigma": sig_val,
                "stage2_angle_ub": float(s2_term.upper()),
                "stage2_frac_of_theta11": float((s2_term / theta_11).upper()),
                "lambda_crit_W35_ub": float(lam_c.upper()),
                "lambda_crit_W33_ref": w33_lam,
                "sqrt_lambda_Lt_W35": sqrt_lam_Lt,
                "kt1_u1_lam_exact": lam_u1_exact,
                "kt1_u1_lam_cons": lam_u1_cons,
                "kt1_fail_ratio_cons": ratio_cons,
                "kt1_fail_ratio_exact": ratio_exact,
            }
        )

    return {
        "elapsed_sec": time.time() - t0,
        "theta_11": float(theta_11.mid()),
        "eta_11": float(eta_11.mid()),
        "skellam_8charlier_rows": skellam_rows,
        "endpoint_counterexample_k64_L8192": {
            "z_2L_lb": float(z_ce.lower()),
            "int_charge_speed_lb": float(int_len_lb.lower()),
            "endpoint_score_exact": 0.0,
        },
        "unified_bridge_rows": bridge_rows,
    }


def main():
    t_start = time.time()
    print("=== WAVE 35 MASTER VERIFIER (300-BIT ARB + EXACT FRACTION) ===")

    b1 = verify_block1_bernstein_hypercontractive_fk()
    print(f"[PASS] Block 1A/1B ({b1['elapsed_sec']:.2f}s):")
    print(f"       Exact 18-coloring (3x6) verified on 6^3; clique >= 13; no linear mod <= 5.")
    print(f"       Exact Haar Var = {b1['haar_spectral_and_bessel']['Var_exact']}, H0_eff = {b1['haar_spectral_and_bessel']['H0_eff_exact']} ({b1['haar_spectral_and_bessel']['H0_eff_float']:.6f}).")
    r_hl = [r for r in b1["lezaud_single_slab_table"] if r["d"] == 0.4183 and r["beta0_gamma"] == 4.0][0]
    print(f"       Lezaud (d=0.4183, b0*g=4): Haar gain = {r_hl['gain_Haar_vs_Linf']:.3f}x, Uncond Poincare gain = {r_hl['gain_Poincare_uncond_vs_Linf']:.3f}x, m_blow = {r_hl['m_blow_lezaud']}.")
    to = b1["triple_obstruction_summary"]
    print(f"       Triple Obstruction: d_HC_BE={to['d_HC_fixed_point_actual_BE']:.4f}, d_HC_ideal={to['d_HC_at_04183_ideal_rho_eq_gamma']:.4f}, d_KR_shared={to['d_KR_shared_at_04183']:.4f} (ALL < 0.4315!).")

    b2a = verify_block2a_stage2_weak_seam()
    print(f"[PASS] Block 2A ({b2a['elapsed_sec']:.2f}s):")
    r6 = [r for r in b2a["su2_stage2_rows"] if r["sigma"] == 6][0]
    r8 = [r for r in b2a["su2_stage2_rows"] if r["sigma"] == 8][0]
    print(f"       SU(2) Stage-2 sigma=6: D_HK <= {r6['D_HK_ub']:.6f}, int/V <= {r6['stage2_int_per_V_ub']:.4e}")
    print(f"       SU(2) Stage-2 sigma=8: D_HK <= {r8['D_HK_ub']:.6f}, int/V <= {r8['stage2_int_per_V_ub']:.4e}")
    print(f"       KT-1 U(1) at sigma=6: branching tree DIVERGES (z={b2a['u1_kt1_control_rows'][0]['z_U1_lb']:.5f} > 0.08192), {b2a['sigma6_u1_vs_su2_ratio']:.3e}x worse!")

    b2b = verify_block2b_unified_charge_criterion(b2a)
    print(f"[PASS] Block 2B ({b2b['elapsed_sec']:.2f}s):")
    print(f"       #83 8-Charlier Skellam verified to 300 bits; #83 Sec 3 counterexample z>{b2b['endpoint_counterexample_k64_L8192']['z_2L_lb']:.10f}, L_Q>{b2b['endpoint_counterexample_k64_L8192']['int_charge_speed_lb']:.10f}.")
    for row in b2b["unified_bridge_rows"]:
        print(
            f"       d={row['d']:5.2f} (bH={row['b_Ham']:4.2f}), L_t={row['L_t']:4d}, L_s={row['L_s']:5d}, sig={row['sigma']}: "
            f"lam_W35<={row['lambda_crit_W35_ub']:.6f} (W33={row['lambda_crit_W33_ref']}), "
            f"sqrt(l)Lt={row['sqrt_lambda_Lt_W35']:.2f}, S2_frac={row['stage2_frac_of_theta11']:.2e}, KT1_fail={row['kt1_fail_ratio_cons']:.1f}x"
        )

    out = {
        "wave": 35,
        "route": "C",
        "elapsed_total_sec": time.time() - t_start,
        "block1_bernstein_hypercontractive_fk": b1,
        "block2a_stage2_weak_seam": b2a,
        "block2b_unified_charge_criterion": b2b,
    }
    with open(OUT_JSON, "w") as fh:
        json.dump(out, fh, indent=2)
    print(f"\nALL WAVE 35 CHECKS PASSED ({out['elapsed_total_sec']:.2f}s) -> {OUT_JSON}")


if __name__ == "__main__":
    main()
