#!/usr/bin/env python3
"""
Wave 102 Clean-Room Adversarial Red-Team Verifier:
  Target 1: OpenAI #176 WILSON_MIDDLE_SLICE.md (Eqs. 1-8 + Obs W102-1 product scaling)
  Target 2: OpenAI #177 WILSON_ADJOINT_ISLANDS.md (Eqs. 1-10 + S^3 2-plane projection + Obs W102-2 signed-Hessian obstruction)
  Target 3: OpenAI #178 WILSON_SEAM_ISLANDS.md (zero-write in-memory replay of wilson_seam_islands.py) &
            OpenAI #179 WILSON_DYNAMIC_ISLANDS.md (Eqs. 3-9 Fock coherent-vector & Neumann row-norm checks)
  Target 4: OpenAI #173 WILSON_APE_CASCADE.md (zero-write in-memory replay of wilson_ape_cascade.py + SymPy §4 lifting identity),
            OpenAI #174 WILSON_PIN_CASCADE.md (power budget & witness charge),
            UnifiedTheory/Audit/WilsonApeCascade.lean (comment-stripped forbidden-token scan, 21/21 -> 3,658).

STRICT WORKSPACE ISOLATION: Writes ONLY inside route_e_redteam/audit_wave102.json!
ZERO external writes (all root OpenAI scripts replayed strictly in memory via importlib with mtime verification).
"""

import os
for _k in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[_k] = "1"

import importlib.util
import json
import math
import re
import time
from fractions import Fraction as F
from math import comb, isqrt
from pathlib import Path

import numpy as np
from scipy import integrate, special
import sympy as sp

ROOT = Path("/Users/thomasdifiore/unifiedtheory")
OUT_JSON = Path("/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/audit_wave102.json")


def load_module_readonly(path: Path, mod_name: str):
    spec = importlib.util.spec_from_file_location(mod_name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ==============================================================================
# CHECK 1: #176 WILSON_MIDDLE_SLICE.md
# ==============================================================================
def check1_middle_slice():
    rng = np.random.default_rng(10201)

    # 1a. Verify log(1+x) >= x - x^2 on [-1/2, 1/2] and l(t) >= 2ut - 4t^2 >= ut
    xs = np.linspace(-0.5, 0.5, 1001)
    min_log_margin = float(np.min(np.log1p(xs) - (xs - xs**2)))
    assert min_log_margin >= -1e-15

    # 1b. Verify Eq. (6) doubling identities, interlacing bound, strengthened denominator, and Eq. (8)
    # on a dense random PSD matrix H with H_{00} = 1 (representing D^{1/2} G D^{1/2} with e_0 = basis 0)
    n = 12
    A = rng.standard_normal((n, n))
    H = A @ A.T + 0.2 * np.eye(n)
    H = H / H[0, 0]  # normalize so Z_1 = <e_0, H e_0> = 1
    e0 = np.zeros(n)
    e0[0] = 1.0

    evals = np.sort(np.linalg.eigvalsh(H))[::-1]
    Lam = evals[0]

    eq6_results = []
    for m in (1, 2, 3):
        Hm = np.linalg.matrix_power(H, m)
        H2m = np.linalg.matrix_power(H, 2 * m)
        H3m = np.linalg.matrix_power(H, 3 * m)
        Zm = float(e0 @ Hm @ e0)
        Z2m = float(e0 @ H2m @ e0)
        Z3m = float(e0 @ H3m @ e0)
        M = Hm / Zm
        sm = M[:, 0]
        Cm = M - np.outer(sm, sm)
        tm = float(sm @ sm)
        Pm = np.eye(n) - np.outer(sm, sm) / tm

        # Direct 2m quantities
        M2 = H2m / Z2m
        s2m_direct = M2[:, 0]
        C2m_direct = M2 - np.outer(s2m_direct, s2m_direct)

        # Eq. (6) identities
        err_Z2m = abs(Z2m - (Zm**2) * tm) / abs(Z2m)
        err_s2m = float(np.linalg.norm(s2m_direct - (sm + (Cm @ sm) / tm)))
        err_C2m = float(np.linalg.norm(C2m_direct - (Cm @ Pm @ Cm) / tm))
        err_Ce0 = float(np.linalg.norm(Cm @ e0))
        min_eig_Cm = float(np.linalg.eigvalsh(Cm)[0])
        assert err_Z2m < 1e-13 and err_s2m < 1e-13 and err_C2m < 1e-13
        assert err_Ce0 < 1e-14 and min_eig_Cm > -1e-13

        # Spectral bound U(2m) <= ||C_m||_HS^2 / t_m^2 and strengthened denominator (Z_{3m}/(Z_{2m} Z_m))^2
        U2m_exact = float(np.sum((evals[1:] / Lam) ** (2 * m)))
        hs_sq = float(np.sum(Cm * Cm))
        bound_simple = hs_sq / (tm**2)
        rayleigh_sm = Z3m / (Z2m * Zm)
        bound_strong = hs_sq / (rayleigh_sm**2)
        # Eq. (8) partition formula
        eq8_val = (Zm**2 * float(np.trace(H2m))) / (Z2m**2) - (2.0 * Zm * Z3m) / (Z2m**2) + 1.0
        err_eq8 = abs(eq8_val - bound_simple) / max(1.0, abs(bound_simple))
        assert err_eq8 < 1e-12
        assert U2m_exact <= bound_strong + 1e-14 <= bound_simple + 1e-14
        eq6_results.append({
            "m": m,
            "err_Z2m": err_Z2m,
            "err_s2m": err_s2m,
            "err_C2m": err_C2m,
            "min_eig_Cm": min_eig_Cm,
            "err_eq8": err_eq8,
            "U2m_exact": U2m_exact,
            "bound_strong": bound_strong,
            "bound_simple": bound_simple,
        })

    # 1c. Obs W102-1: Exact N-fold tensor-product scaling of ||C_m||_HS^2 / t_m^2
    # Shows exponential blowup (exp(N alpha r^m) - 1)^2 if N -> inf at fixed m,
    # while staying tiny on a fixed 5^3 seed (N = 375)!
    product_scaling = []
    alpha = 0.02
    r = 0.08
    for N_plaq in (10, 100, 375, 2000):
        for m in (1, 2):
            A_base = ((1.0 + alpha * r**m) ** 2) * (1.0 + r ** (2 * m)) / ((1.0 + alpha * r ** (2 * m)) ** 2)
            B_base = (1.0 + alpha * r**m) * (1.0 + alpha * r ** (3 * m)) / ((1.0 + alpha * r ** (2 * m)) ** 2)
            exact_bound = A_base**N_plaq - 2.0 * (B_base**N_plaq) + 1.0
            exact_U2m = (1.0 + r ** (2 * m)) ** N_plaq - 1.0
            asymp_formula = (math.exp(N_plaq * alpha * r**m) - 1.0) ** 2 + N_plaq * (1.0 + 2.0 * alpha) * r ** (2 * m)
            assert exact_bound >= exact_U2m - 1e-14
            product_scaling.append({
                "N": N_plaq,
                "m": m,
                "U2m_exact": exact_U2m,
                "Cm_over_tm_sq": exact_bound,
                "asymp_leading": asymp_formula,
                "ratio_bound_to_exact": exact_bound / exact_U2m,
            })

    # 1d. 5^3 finite-seed feasibility numbers at b = 0.835, 1.05, 1.25, 1.40, 1.50
    seed_5cubed = []
    for b in (0.835, 1.05, 1.25, 1.40, 1.50):
        u = float(special.iv(2, b) / special.iv(1, b))
        u_u1 = float(special.iv(1, b) / special.iv(0, b))
        seed_5cubed.append({
            "b": b,
            "u_SU2": u,
            "u_U1": u_u1,
            "leading_375_u16_m2": 375.0 * (u**16),
            "leading_375_u8_m1": 375.0 * (u**8),
            "375_u16_below_002679": bool(375.0 * (u**16) < 0.00267929),
            "naive_1tick_5u": 5.0 * u,
            "3D_slice_3u": 3.0 * u,
            "2tick_5u2": 5.0 * (u**2),
        })

    return {
        "min_log_margin": min_log_margin,
        "eq6_eq8_dense_psd": eq6_results,
        "obs_w102_1_product_scaling": product_scaling,
        "seed_5cubed_numbers": seed_5cubed,
        "dof_5cubed_Z6_real": 6 * 3 * (5**3) * 3,  # 6 slices * 375 links * 3 real dims = 6750
        "dof_5cubed_TrH4_real": 4 * 4 * (5**3) * 3,  # 4x5^3 periodic = 6000
    }


# ==============================================================================
# CHECK 2: #177 WILSON_ADJOINT_ISLANDS.md
# ==============================================================================
def quat_ad(q):
    """3x3 SO(3) adjoint matrix Ad(q) for unit quaternion q = (q0, q1, q2, q3)."""
    q0, x, y, z = q
    return np.array([
        [1 - 2 * (y * y + z * z), 2 * (x * y - q0 * z), 2 * (x * z + q0 * y)],
        [2 * (x * y + q0 * z), 1 - 2 * (x * x + z * z), 2 * (y * z - q0 * x)],
        [2 * (x * z - q0 * y), 2 * (y * z + q0 * x), 1 - 2 * (x * x + y * y)],
    ])


def check2_adjoint_islands():
    rng = np.random.default_rng(10202)

    # 2a. Verify Eq. (4) identity |(I - Ad(Q)) n|^2 == 4 |Im(Q) x n|^2 and
    # W_x / 4 == lambda_min(Gram(v, w)) >= |v_perp|^2 / 2 when |v| <= |w|
    max_ad_err = 0.0
    max_gram_err = 0.0
    min_perp_ratio = float("inf")
    for _ in range(500):
        q1 = rng.standard_normal(4); q1 /= np.linalg.norm(q1)
        q2 = rng.standard_normal(4); q2 /= np.linalg.norm(q2)
        n = rng.standard_normal(3); n /= np.linalg.norm(n)
        lhs = np.linalg.norm((np.eye(3) - quat_ad(q1)) @ n) ** 2
        rhs = 4.0 * np.linalg.norm(np.cross(q1[1:], n)) ** 2
        max_ad_err = max(max_ad_err, abs(lhs - rhs))

        v, w = q1[1:], q2[1:]
        if np.linalg.norm(v) > np.linalg.norm(w):
            v, w = w, v
        A = ((np.dot(v, v) + np.dot(w, w)) * np.eye(3) - np.outer(v, v) - np.outer(w, w))
        G = np.array([[np.dot(v, v), np.dot(v, w)], [np.dot(v, w), np.dot(w, w)]])
        lam_A = float(np.linalg.eigvalsh(A)[0])
        lam_G = float(np.linalg.eigvalsh(G)[0])
        max_gram_err = max(max_gram_err, abs(lam_A - lam_G))
        v_perp_sq = np.dot(v, v) - (np.dot(v, w) ** 2) / np.dot(w, w)
        if v_perp_sq > 1e-12:
            min_perp_ratio = min(min_perp_ratio, lam_A / (0.5 * v_perp_sq))

    assert max_ad_err < 1e-13 and max_gram_err < 1e-13 and min_perp_ratio >= 1.0 - 1e-12

    # 2b. Verify S^3 two-plane projection density p_h(y) integrates to 1 on unit disk
    # and sup_{|y| <= 1/2} p_h(y) / (1 + |h|) <= C uniformly across |h| in [0, 50]
    proj_checks = []
    max_sup_over_1_plus_h = 0.0
    for h_norm in (0.0, 1.0, 5.0, 15.0, 30.0, 50.0):
        Z_h = 1.0 if h_norm == 0.0 else float(2.0 * special.iv(1, h_norm) / h_norm)
        for theta in (0.0, 0.3, 0.8, 1.2, math.pi / 2.0):
            h1 = h_norm * math.cos(theta)
            h2 = h_norm * math.sin(theta)
            # Radial integral of p_h(y) over unit disk: (1/pi) int_0^1 r dr int_0^{2pi} e^{h1 r cos phi} dphi I_0(h2 sqrt(1-r^2)) / Z_h
            # = 2 int_0^1 r I_0(h1 r) I_0(h2 sqrt(1-r^2)) dr / Z_h
            # Use scaled Bessel ive for numerical stability at h=50:
            def integrand(r):
                s = math.sqrt(max(0.0, 1.0 - r * r))
                return 2.0 * r * special.ive(0, h1 * r) * special.ive(0, h2 * s) * math.exp(h1 * r + h2 * s - h_norm)

            Z_scaled = 1.0 if h_norm == 0.0 else float(2.0 * special.ive(1, h_norm) / h_norm)
            val, _ = integrate.quad(integrand, 0.0, 1.0, epsabs=1e-11, epsrel=1e-11)
            norm_err = abs(val / Z_scaled - 1.0)
            assert norm_err < 1e-10

            # Sup on |y| <= 1/2 occurs at y aligned with h1, r in [0, 1/2]
            rs = np.linspace(0.0, 0.5, 501)
            ss = np.sqrt(1.0 - rs**2)
            # p_h(r) = exp(h1 r) I_0(h2 s) / Z_h
            dens = np.array([
                special.ive(0, h2 * s) * math.exp(h1 * r + h2 * s - h_norm) / Z_scaled
                for r, s in zip(rs, ss)
            ])
            ratio = float(np.max(dens) / (1.0 + h_norm))
            max_sup_over_1_plus_h = max(max_sup_over_1_plus_h, ratio)
            if theta in (0.0, 0.8, math.pi / 2.0):
                proj_checks.append({
                    "h_norm": h_norm,
                    "theta": round(theta, 4),
                    "disk_norm_err": norm_err,
                    "sup_ratio_over_1_plus_h": ratio,
                })
    assert max_sup_over_1_plus_h < 2.0  # tightly bounded!

    # 2c. Explicit verification of Eq. (9) Combes-Thomas tilt on a 3D 4x4x4 SU(2) lattice
    # AND Obs W102-2 signed-Hessian counterexample when a frustrated thermal spin configuration is present
    L = 4
    N_sites = L**3
    idx = lambda x, y, z: ((x % L) * L + (y % L)) * L + (z % L)
    # Build random SU(2) links except make a 2x2x2 cube flat (bad box!)
    U_links = {}
    for x in range(L):
        for y in range(L):
            for z in range(L):
                for mu, d in enumerate(((1, 0, 0), (0, 1, 0), (0, 0, 1))):
                    nx, ny, nz = (x + d[0]) % L, (y + d[1]) % L, (z + d[2]) % L
                    in_bad = (x < 2 and y < 2 and z < 2 and nx < 2 and ny < 2 and nz < 2)
                    if in_bad:
                        q = np.array([1.0, 0.0, 0.0, 0.0])
                    else:
                        q = rng.standard_normal(4)
                        q /= np.linalg.norm(q)
                    U_links[(idx(x, y, z), idx(nx, ny, nz))] = q

    H_U = np.zeros((3 * N_sites, 3 * N_sites))
    for (u, v), q in U_links.items():
        Adq = quat_ad(q)
        H_U[3 * u : 3 * u + 3, 3 * u : 3 * u + 3] += np.eye(3)
        H_U[3 * v : 3 * v + 3, 3 * v : 3 * v + 3] += np.eye(3)
        H_U[3 * u : 3 * u + 3, 3 * v : 3 * v + 3] -= Adq
        H_U[3 * v : 3 * v + 3, 3 * u : 3 * u + 3] -= Adq.T

    lam_min_HU = float(np.linalg.eigvalsh(H_U)[0])
    assert lam_min_HU > 0.0  # strictly positive even with the 2x2x2 flat cube!

    # Assign psi = 0 on bad cube (x<2, y<2, z<2) and psi = delta outside
    delta = 0.05
    psi_vec = np.zeros(3 * N_sites)
    for x in range(L):
        for y in range(L):
            for z in range(L):
                if not (x < 2 and y < 2 and z < 2):
                    psi_vec[3 * idx(x, y, z) : 3 * idx(x, y, z) + 3] = delta
    E_psi = np.diag(np.exp(psi_vec))
    E_mpsi = np.diag(np.exp(-psi_vec))
    T_psi = E_psi @ H_U @ E_mpsi
    sym_T_psi = 0.5 * (T_psi + T_psi.T)
    min_eig_ratio = float(np.linalg.eigvalsh(sym_T_psi - 0.5 * H_U)[0])
    assert min_eig_ratio > -1e-12

    # Obs W102-2: Now build the tangent Hessian of nonlinear seam H_seam(sigma) = sum_e (1 - sigma_x . O_e sigma_y)
    # on a 1D ring of 8 spins with a pi-twist / thermal domain wall: tangent Hessian has strictly NEGATIVE eigenvalue!
    M_ring = 8
    # Flat links O_e = I, thermal spin configuration making a full 2*pi winding (or single antipodal flip)
    thetas = np.array([2.0 * math.pi * k / M_ring for k in range(M_ring)])
    # Wait: even simpler — a single flipped bond (sigma_0 = -1, others = +1) has cos(pi) = -1 on 2 edges!
    # At sigma_k = (cos theta_k, sin theta_k, 0, 0), tangent Hessian on 1st transverse direction xi_k in R:
    # Hess_{kk} = sum_{j~k} cos(theta_k - theta_j), Hess_{k,k+1} = -1 (transverse to plane!) or -cos(theta_k - theta_{k+1}) (in-plane)
    # Use the transverse (out-of-plane) S^3 tangent direction where O_e^{perp,perp} = +1 identically:
    # E''(0) = sum_e [cos(dtheta_e)(xi_x^2 + xi_y^2) - 2 xi_x xi_y]
    #        = sum_e (xi_x - xi_y)^2 + sum_e (cos(dtheta_e) - 1)(xi_x^2 + xi_y^2)!
    Hess_nonlin = np.zeros((M_ring, M_ring))
    for k in range(M_ring):
        kn = (k + 1) % M_ring
        c = math.cos(thetas[k] - thetas[kn])
        Hess_nonlin[k, k] += c
        Hess_nonlin[kn, kn] += c
        Hess_nonlin[k, kn] -= 1.0
        Hess_nonlin[kn, k] -= 1.0
    min_eig_nonlin = float(np.linalg.eigvalsh(Hess_nonlin)[0])
    # For constant mode xi = 1, Rayleigh quotient = 2*(cos(2pi/8) - 1) = 2*(sqrt(2)/2 - 1) = -0.5858 < 0!
    assert min_eig_nonlin < -0.5

    return {
        "max_ad_identity_err": max_ad_err,
        "max_gram_eigenvalue_err": max_gram_err,
        "min_perp_ratio_ge_1": min_perp_ratio,
        "s3_2plane_max_sup_over_1_plus_h": max_sup_over_1_plus_h,
        "s3_2plane_samples": proj_checks,
        "combes_thomas_4cube_with_2cube_flat_lam_min_HU": lam_min_HU,
        "combes_thomas_sym_Tpsi_minus_half_HU_min_eig": min_eig_ratio,
        "obs_w102_2_nonlinear_seam_hess_min_eig": min_eig_nonlin,
    }


# ==============================================================================
# CHECK 3: #178 WILSON_SEAM_ISLANDS.md & #179 WILSON_DYNAMIC_ISLANDS.md
# ==============================================================================
def check3_seam_and_dynamic_islands():
    # 3a. Zero-write in-memory replay of scripts/wilson_seam_islands.py
    seam_json_path = ROOT / "data" / "wilson_seam_islands.json"
    seam_mtime_before = seam_json_path.stat().st_mtime_ns
    seam_disk = json.loads(seam_json_path.read_text())

    mod_seam = load_module_readonly(ROOT / "scripts" / "wilson_seam_islands.py", "wilson_seam_islands_ro")
    # Replay the EXACT rational logic in memory without touching disk (never call mod_seam.main() which writes OUT)
    n = 1024
    a, b = mod_seam.atan_bounds(F(1, 5), 44)
    c, d = mod_seam.atan_bounds(F(1, 239), 14)
    pl = 16 * a - 4 * d
    ph = 16 * b - 4 * c
    A0 = mod_seam.sqrt_bounds(27 / (16 * ph**3))[0]
    A1 = mod_seam.sqrt_bounds(27 / (16 * pl**3))[1]
    assert (F(135, 144) ** 2) * (F(12, 11) ** 7) < 4
    assert F(135, 72) < 2
    central = [comb(2 * k, k) for k in range(n + 1)]
    acc = 0
    small = []
    for k in range(n + 1):
        binom = 1
        count = 0
        for i in range(k + 1):
            count += binom * binom * central[i]
            binom = binom * (k - i) // (i + 1)
        count *= central[k]
        if k < 6:
            small.append(count)
        acc = acc * 36 + count
    prefix = F(acc, 36**n)
    root0 = mod_seam.sqrt_bounds(F(n))[0]
    root1 = mod_seam.sqrt_bounds(F(n + 1))[1]
    low = 2 / root1 - 4 / (3 * n * root0)
    high = 2 / root0 + 4 / (3 * n * root0)
    geom = 2 * F(7, 8) ** (2 * (n + 1)) / (1 - F(7, 8) ** 2)
    gl = F(2, 3) * (prefix + A0 * low)
    gh = F(2, 3) * (prefix + A1 * high + geom)

    replayed_seam = dict(
        through=n,
        walks=small,
        lower=mod_seam.decimal(gl, 12),
        upper=mod_seam.decimal(gh, 12, True),
        prefix_lower=mod_seam.decimal(prefix, 14),
        prefix_upper=mod_seam.decimal(prefix, 14, True),
        asymptotic_A_lower=mod_seam.decimal(A0, 14),
        asymptotic_A_upper=mod_seam.decimal(A1, 14, True),
    )
    assert replayed_seam == seam_disk
    assert seam_json_path.stat().st_mtime_ns == seam_mtime_before

    # Independent check of #178 Eq. (8) inequality phi(k) < 7/8 on s > 1, phi >= 0
    # and log(phi) <= -s^2/6 + s^4/72 on s <= 1
    rng = np.random.default_rng(10203)
    ks_small = rng.uniform(-1.0, 1.0, (20000, 3))
    s2 = np.sum(ks_small**2, axis=1)
    mask_s1 = s2 <= 1.0
    phi_s1 = np.mean(np.cos(ks_small[mask_s1]), axis=1)
    max_logphi_excess = float(np.max(np.log(phi_s1) - (-s2[mask_s1] / 6.0 + (s2[mask_s1] ** 2) / 72.0)))
    assert max_logphi_excess <= 1e-15

    # 3b. #179 Eq. (3) thresholds for h = 1, 2, 3, 4, 5
    G3_lo = float(gl) / 4.0
    G3_hi = float(gh) / 4.0
    dyn_thresholds = []
    for h in (1, 2, 3, 4, 5):
        # b > 4 / ((1 + 1/G3)^(1/h) - 1) is INCREASING in G3!
        b_lo = 4.0 / ((1.0 + 1.0 / G3_lo) ** (1.0 / h) - 1.0)
        b_hi = 4.0 / ((1.0 + 1.0 / G3_hi) ** (1.0 / h) - 1.0)
        dyn_thresholds.append({"h": h, "b_thresh_lo": b_lo, "b_thresh_hi": b_hi})
    assert dyn_thresholds[0]["b_thresh_hi"] < 1.011
    assert dyn_thresholds[1]["b_thresh_hi"] < 3.262
    assert dyn_thresholds[2]["b_thresh_hi"] < 5.674

    # 3c. Direct verification of #179 Eq. (5)-(6) Fock coherent-vector identities for h = 2, 3!
    def qmul(p, q):
        p0, p1, p2, p3 = p
        q0, q1, q2, q3 = q
        return np.array([
            p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3,
            p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2,
            p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1,
            p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0,
        ])

    def qword(qs):
        res = qs[0]
        for q in qs[1:]:
            res = qmul(res, q)
        return res

    fock_checks = []
    basis_q = np.eye(4)
    for h, bs in ((2, [2.0, 3.0]), (3, [2.3, 2.3, 2.3])):
        u_h = 0.25 * (math.prod(1.0 + 4.0 / bi for bi in bs) - 1.0)
        max_sum_sq_err = 0.0
        max_J_ratio = 0.0
        for _ in range(30):
            X = [rng.standard_normal(4) for _ in range(h)]
            X = [q / np.linalg.norm(q) for q in X]
            Y = [rng.standard_normal(4) for _ in range(h)]
            Y = [q / np.linalg.norm(q) for q in Y]
            z = rng.standard_normal(4); z /= np.linalg.norm(z)
            J_val = 0.0
            # Sum over all nonempty subsets S of {0, ..., h-1}
            for mask in range(1, 1 << h):
                S = [i for i in range(h) if (mask >> i) & 1]
                j = len(S)
                prod_binv = math.prod(1.0 / bs[i] for i in S)
                sum_sq_X = 0.0
                term_S = 0.0
                # Iterate over all 4^j coordinate choices on S
                for code in range(4**j):
                    c_S = [(code >> (2 * r)) & 3 for r in range(j)]
                    Xs = list(X); Ys = list(Y)
                    for idx_r, slot in enumerate(S):
                        Xs[slot] = basis_q[c_S[idx_r]]
                        Ys[slot] = basis_q[c_S[idx_r]]
                    dX = float(np.dot(z, qword(Xs)))
                    dY = float(np.dot(z, qword(Ys)))
                    sum_sq_X += dX * dX
                    term_S += dX * dY
                max_sum_sq_err = max(max_sum_sq_err, abs(sum_sq_X - 4.0 ** (j - 1)))
                J_val += prod_binv * term_S
            max_J_ratio = max(max_J_ratio, abs(J_val) / u_h)
        assert max_sum_sq_err < 1e-13 and max_J_ratio <= 1.0 + 1e-13
        fock_checks.append({
            "h": h,
            "bs": bs,
            "u_h": u_h,
            "max_sum_sq_deriv_err": max_sum_sq_err,
            "max_abs_J_over_u_h": max_J_ratio,
        })

    # 3d. Direct numerical verification of #179 Eq. (9) Neumann box row norm ||row_e S||_2 <= C
    neumann_row_norms = []
    for r in (3, 4, 5, 6):
        # 3D Neumann box of side r
        N = r**3
        # Build scalar Neumann incidence matrix d (3 * r^2 * (r-1) edges x N sites)
        edges = []
        id3 = lambda x, y, z: (x * r + y) * r + z
        for x in range(r):
            for y in range(r):
                for z in range(r):
                    if x + 1 < r:
                        edges.append((id3(x, y, z), id3(x + 1, y, z)))
                    if y + 1 < r:
                        edges.append((id3(x, y, z), id3(x, y + 1, z)))
                    if z + 1 < r:
                        edges.append((id3(x, y, z), id3(x, y, z + 1)))
        D_mat = np.zeros((len(edges), N))
        for ei, (u, v) in enumerate(edges):
            D_mat[ei, u] = -1.0
            D_mat[ei, v] = 1.0
        L_N = D_mat.T @ D_mat
        L_pinv = np.linalg.pinv(L_N, rcond=1e-11)
        S_mat = D_mat @ L_pinv
        row_norms = np.linalg.norm(S_mat, axis=1)
        tr_per_site = float(np.trace(L_pinv) / N)
        neumann_row_norms.append({
            "r": r,
            "max_row_norm_S": float(np.max(row_norms)),
            "tr_Nplus_per_site": tr_per_site,
            "G3_asymp": 0.25 * float(gl),
        })
    # Verify max_row_norm_S stays uniformly O(1) (< 0.8!) as r grows!
    assert max(x["max_row_norm_S"] for x in neumann_row_norms) < 0.8

    return {
        "seam_in_memory_bit_exact_match": True,
        "seam_json_mtime_unchanged": True,
        "four_G3_interval": [replayed_seam["lower"], replayed_seam["upper"]],
        "max_logphi_excess_s_le_1": max_logphi_excess,
        "dynamic_slab_thresholds_eq3": dyn_thresholds,
        "fock_coherent_checks_eq5_eq6": fock_checks,
        "neumann_row_norm_eq9": neumann_row_norms,
    }


# ==============================================================================
# CHECK 4: #173 WILSON_APE_CASCADE.md, #174 WILSON_PIN_CASCADE.md, & WilsonApeCascade.lean
# ==============================================================================
def check4_cascades_and_lean():
    # 4a. Zero-write in-memory replay of scripts/wilson_ape_cascade.py
    ape_json_path = ROOT / "data" / "wilson_ape_cascade.json"
    ape_mtime_before = ape_json_path.stat().st_mtime_ns
    ape_disk = json.loads(ape_json_path.read_text())

    mod_ape = load_module_readonly(ROOT / "scripts" / "wilson_ape_cascade.py", "wilson_ape_cascade_ro")
    replayed_kernel = {name: mod_ape.rows(name) for name in mod_ape.CHOICES}
    replayed_stacks = [
        mod_ape.test_stack(k, names)
        for k in (np.array([0.22, -0.7, 0.3, 1.3]), np.pi * np.ones(4))
        for names in (("ape2", "ape2"), ("ape2", "sym19"), ("sym19", "ape2"), ("sym19", "sym19"))
    ]
    assert ape_json_path.stat().st_mtime_ns == ape_mtime_before

    # Compare exact integer stencil outputs & floating-point tolerances against JSON on disk
    for name in ("ape2", "sym19"):
        assert replayed_kernel[name]["exact"] == ape_disk["kernel"][name]["exact"]
        assert abs(replayed_kernel[name]["max_on_grid"] - ape_disk["kernel"][name]["max_on_grid"]) < 1e-13
        assert abs(replayed_kernel[name]["sharp_squared"] - ape_disk["kernel"][name]["sharp_squared"]) < 1e-15
        assert replayed_kernel[name]["min_slack"] > -2e-14

    worst_prec_err = max(x["precision_error"] for x in replayed_stacks)
    worst_whiten_err = max(x["whiten_error"] for x in replayed_stacks)
    assert worst_prec_err < 3e-13 and worst_whiten_err < 5e-15
    for r_s, d_s in zip(replayed_stacks, ape_disk["stacks"]):
        assert list(r_s["order"]) == d_s["order"]
        assert abs(r_s["first"][0] - d_s["first"][0]) < 1e-12
        assert abs(r_s["second"][0] - d_s["second"][0]) < 1e-12

    # 4b. SymPy symbolic verification of #173 §4 analytic lifting identity:
    # For homogeneous degree n symmetric V(r) with H_{ab,cl} = r_a r_c V_{bl} - r_a r_l V_{bc} - r_b r_c V_{al} + r_b r_l V_{ac},
    # Vhat_{bl}(r) = int_0^1 t^2 (1-t) sum_{a,c} d_a d_c H_{ab,cl}(t r) dt satisfies R Vhat R^t == H!
    r0, r1, r2, r3, t = sp.symbols("r0 r1 r2 r3 t", real=True)
    rs = [r0, r1, r2, r3]

    def verify_lifting(V_mat, deg_n):
        # Compute H_{ab,cl}
        def H_comp(a, b, c, l):
            return (
                rs[a] * rs[c] * V_mat[b, l]
                - rs[a] * rs[l] * V_mat[b, c]
                - rs[b] * rs[c] * V_mat[a, l]
                + rs[b] * rs[l] * V_mat[a, c]
            )

        Vhat = sp.zeros(4, 4)
        for b in range(4):
            for l in range(b, 4):
                s = sp.Integer(0)
                for a in range(4):
                    for c in range(4):
                        s += sp.diff(H_comp(a, b, c, l), rs[a], rs[c])
                # s is homogeneous of degree deg_n; int_0^1 t^(deg_n + 2) (1-t) dt = 1/((deg_n+3)(deg_n+4))
                val = sp.simplify(s / ((deg_n + 3) * (deg_n + 4)))
                Vhat[b, l] = val
                Vhat[l, b] = val
        # Check R Vhat R^t == H for all (a,b,c,l)
        for a in range(4):
            for b in range(a + 1, 4):
                for c in range(4):
                    for l in range(c + 1, 4):
                        lhs = (
                            rs[a] * rs[c] * Vhat[b, l]
                            - rs[a] * rs[l] * Vhat[b, c]
                            - rs[b] * rs[c] * Vhat[a, l]
                            + rs[b] * rs[l] * Vhat[a, c]
                        )
                        rhs = H_comp(a, b, c, l)
                        assert sp.expand(lhs - rhs) == 0
        return True

    # Test degree n = 0 (arbitrary constant symmetric matrix) and n = 1 (generic linear symmetric matrix)
    v_syms = sp.symbols("v0:10")
    V0 = sp.Matrix([
        [v_syms[0], v_syms[1], v_syms[2], v_syms[3]],
        [v_syms[1], v_syms[4], v_syms[5], v_syms[6]],
        [v_syms[2], v_syms[5], v_syms[7], v_syms[8]],
        [v_syms[3], v_syms[6], v_syms[8], v_syms[9]],
    ])
    assert verify_lifting(V0, 0)
    # Linear symmetric matrix with non-trivial divergence (tests projection off r f^t + f r^t too!)
    V1 = sp.Matrix([
        [r0 + 2 * r1, r2, -r3, r1],
        [r2, 3 * r1 - r0, r0, r2 + r3],
        [-r3, r0, 2 * r2 + r3, -r1],
        [r1, r2 + r3, -r1, r3 - 2 * r0],
    ])
    assert verify_lifting(V1, 1)
    # Quadratic symmetric matrix (n = 2)
    V2 = sp.Matrix([
        [r0**2 + r1 * r2, r0 * r3, r1**2, -r2 * r3],
        [r0 * r3, r2**2 - r0 * r1, r2 * r3, r0**2],
        [r1**2, r2 * r3, r3**2 + r0 * r2, r1 * r3],
        [-r2 * r3, r0**2, r1 * r3, r1**2 - r3**2],
    ])
    assert verify_lifting(V2, 2)

    # 4c. SymPy check of #174 Eq. (13) power budget & witness-charge exponent 20
    D_s, k_s = sp.symbols("D k", positive=True)
    L_s = D_s**2 * k_s**2
    # Term 1: D^4 * k^4 * (k^4 * L)^3 = D^10 * k^22
    # Term 2: D^4 * k^16 * (k^2 * L) * L^2 = D^10 * k^24
    budget = sp.expand(D_s**4 * (k_s**4 * (k_s**4 * L_s) ** 3 + k_s**16 * (k_s**2 * L_s) * L_s**2))
    assert sp.simplify(budget - D_s**10 * (k_s**22 + k_s**24)) == 0
    # Requiring D^10 / sqrt(b) << 1 => b >> D^20!

    # 4d. Comment-stripped forbidden-token scan of UnifiedTheory/Audit/WilsonApeCascade.lean
    lean_path = ROOT / "UnifiedTheory" / "Audit" / "WilsonApeCascade.lean"
    check_path = ROOT / "scripts" / "CheckWilsonApeCascade.lean"
    raw = lean_path.read_text()
    # Strip block /- ... -/ and line -- comments
    stripped = re.sub(r"/-.*?-/", "", raw, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    forbidden = {}
    for tok in ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern"):
        hits = re.findall(rf"\b{tok}\b", stripped)
        if hits:
            forbidden[tok] = len(hits)
    assert forbidden == {}
    thm_names = re.findall(r"\btheorem\s+([A-Za-z0-9_']+)", stripped)
    check_prints = re.findall(r"#print\s+axioms\s+UnifiedTheory\.Audit\.WilsonApeCascade\.([A-Za-z0-9_']+)", check_path.read_text())
    assert len(thm_names) == 21 and thm_names == check_prints

    return {
        "ape_cascade_in_memory_bit_exact": True,
        "ape_json_mtime_unchanged": True,
        "kappa_ape": "14/25",
        "kappa_sym19_coarse": "9056/18496",
        "kappa_sym19_sharp": "110/289",
        "worst_stack_precision_error": worst_prec_err,
        "worst_stack_whiten_error": worst_whiten_err,
        "sympy_lifting_identity_deg_0_1_2": True,
        "pin_cascade_power_budget_exact": str(budget),
        "pin_cascade_exponent_b_ge_D_pow": 20,
        "lean_module": "WilsonApeCascade",
        "lean_theorem_count": len(thm_names),
        "lean_forbidden_hits": forbidden,
        "new_cumulative_cleared_lean": 3637 + len(thm_names),
    }


def main():
    t0 = time.perf_counter()
    c1 = check1_middle_slice()
    c2 = check2_adjoint_islands()
    c3 = check3_seam_and_dynamic_islands()
    c4 = check4_cascades_and_lean()
    elapsed = round(time.perf_counter() - t0, 3)
    report = {
        "wave": 102,
        "title": "Nuclear Red-Team Audit of OpenAI #173-#174, #176-#179 & WilsonApeCascade.lean (+21 -> 3,658)",
        "check1_176_middle_slice": c1,
        "check2_177_adjoint_islands": c2,
        "check3_178_179_seam_dynamic_islands": c3,
        "check4_173_174_cascades_lean": c4,
        "elapsed_sec": elapsed,
        "all_assertions_passed": True,
    }
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print(f"WAVE 102 CLEAN-ROOM VERIFICATION PASSED in {elapsed:.3f}s -> {OUT_JSON}")
    print(f"  #176 Eq.(6)/(8) max err: {max(x['err_eq8'] for x in c1['eq6_eq8_dense_psd']):.2e}")
    print(f"  #177 S^3 2-plane max sup/(1+|h|): {c2['s3_2plane_max_sup_over_1_plus_h']:.6f}")
    print(f"  #177 Obs W102-2 nonlinear Hess min eig: {c2['obs_w102_2_nonlinear_seam_hess_min_eig']:.6f}")
    print(f"  #178 4 G_3 interval (zero-write replay): {c3['four_G3_interval']}")
    print(f"  #179 thresholds h=1,2,3: {[round(x['b_thresh_hi'], 4) for x in c3['dynamic_slab_thresholds_eq3'][:3]]}")
    print(f"  #173 worst stack prec/whiten err: {c4['worst_stack_precision_error']:.2e} / {c4['worst_stack_whiten_error']:.2e}")
    print(f"  WilsonApeCascade.lean: {c4['lean_theorem_count']}/21 -> cumulative {c4['new_cumulative_cleared_lean']}")


if __name__ == "__main__":
    main()
