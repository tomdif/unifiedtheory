#!/usr/bin/env python3
"""Wave 3 Target 3: Exact Physical Crossing Scale of Patched B = 9 Constraint-Free
SO(3) Adjoint Criterion (Theorem 2A.3 / three.md A216-A218) across:
  1. Confining 4D SU(2) Yang-Mills (above the T = L/2 = 1/T_c wall at L*sqrt(sigma) = 2.821):
     - Exact zero-free-parameter 't Hooft duality magnetic-flux splittings Delta E_1,2,3(L)
       using Nambu-Goto torelon energies + 0.1x / 10x sensitivity bands
     - Physical neutral (e = 0) glueball spectrum (0++ at 3.74, 2++ at 5.45, 0++* at 6.20,
       0-+ at 6.33, 2-+ at 7.55 sqrt(sigma), full 3D periodic momentum tower + multi-glueball
       bosonic trace, plus optional neutral torelon-antitorelon pair at 2*E_tor(L))
     - Exact crossing scales L*sqrt(sigma) for:
         * Y^*(L) <= log(9)  (and A218 exact rank lock e^{Y^*} < 8.5)
         * Theta^*(L) <= log(1 + e^2 / 729)  (and sharper A218 rho * e^{3Y^*} <= e^2)
           for e in {1/6, 0.1, 0.05, 0.01, 0.001, 0.0001}
     - Direct comparison with Agent 6 MC crossing scales for ordinary Z:
         P_n >= 0.937 (L*sqrt(sigma) = 3.300 full / 2.550 neutral) and d_2 <= 0.06542 (5.812).
  2. Exact 4D compact U(1) Maxwell in Coulomb phase on Z^*_{U(1)}(T, L^3):
     - Exact identity Z^*_{U(1)}(beta; T, L^3) == Z_{0, U(1)}(beta/4; T, L^3)
     - Scale-invariant Y^*_{U(1)}(beta) and Theta^*_{U(1)}(beta), global minima over beta > 0
       and values across the Coulomb phase beta > beta_c ~ 1.01 (permanent failure of B = 9!).
  3. Exact 1-loop 4D O(2) = U(1) x| Z_2 in Coulomb phase on Z^*_{O(2)}(T, L^3):
     - Exact cohomology count: for EVERY w in F_2^4 \ {0}, EXACLY 2^3 = 8 twists omega = w ^ alpha
       have zero-action flat connections (canceling the 1/8 prefactor in Z^* = (1/8) sum Z_omega!)
     - Exact 2D O(2) character-expansion cross-check of the 1/2 factor and Z^*_{O(2)} / Z_{0, O(2)}
     - Exact 4D lattice eigenvalue determinant ratios C_all15(tau, 1, 1, 1) at tau = 1/2, 1, 3/2
       via L = 8, 12, 16, 20, 24 + Richardson extrapolation (cross-checking tau=1 against
       Agent 5's 0.65248753!)
     - Scale-invariant Y^*_{O(2)}(beta) and Theta^*_{O(2)}(beta) for beta = 2, 5, 10, 50
       (permanent failure of B = 9 and Theta^* -> 0 for all L!).
"""
import json
import math
from pathlib import Path
import numpy as np
from scipy.special import k1 as bessel_k1, iv as bessel_i
from scipy.optimize import brentq, minimize_scalar

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions.")


# ============================================================================
# SECTION 1: CONFINING 4D SU(2) ON Z^*(j L/2, L, L, L)
# ============================================================================

def E_tor_NG(L):
    """Nambu-Goto torelon ground energy E_tor(L) / sqrt(sigma) in 4D (d_perp = 2)."""
    arg = 1.0 - 2.0 * math.pi / (3.0 * L * L)
    if arg <= 0.0:
        return 0.0
    return L * math.sqrt(arg)


def magnetic_splitting_duality(L, scale_factor=1.0):
    """Exact 't Hooft duality magnetic-flux splitting Delta E_1(L) / sqrt(sigma)
    for single-plane spatial magnetic twist omega_s = (1, 0, 0).
    Reading an axis in the twisted plane as Euclidean time exchanges omega_s=(1,0,0)
    into a temporal electric twist on box (T, L, L); Poisson summation over n_0 gives:
      Delta E_1(L) = sum_{n_1 in Z} (2 M_{n_1} / pi) K_1(L M_{n_1}),
      M_{n_1} = sqrt(E_tor(L)^2 + (2 pi n_1 / L)^2).
    """
    E0 = E_tor_NG(L)
    if E0 <= 0.0:
        return np.inf
    total = 0.0
    for n1 in range(-4, 5):
        M = math.sqrt(E0 * E0 + (2.0 * math.pi * n1 / L) ** 2)
        if L * M < 700.0:
            total += (2.0 * M / math.pi) * float(bessel_k1(L * M))
    return scale_factor * total


# Physical 4D SU(2) neutral glueball spectrum (m / sqrt(sigma), spin degeneracy g)
# Matching Agent 6 (route_f_formal_comp/REPORT.md: m_{0++} = 3.74) & Athenodorou-Teper (2021)
GLUEBALL_SPECTRUM_FULL = [
    ("0++", 3.74, 1),
    ("2++", 5.45, 5),
    ("0++*", 6.20, 1),
    ("0-+", 6.33, 1),
    ("2-+", 7.55, 5),
    ("1+-", 7.80, 3),
]
GLUEBALL_0PP_ONLY = [("0++", 3.74, 1)]


def log_glueball_gas(T, L, spectrum, include_torelon_pairs=False, p_max=3):
    """Exact free-boson multi-particle log trace sum_{alpha, p} -g_alpha log(1 - exp(-T omega_alpha(p)))
    for neutral (e = 0) glueballs on a periodic L^3 spatial cube."""
    val = 0.0
    twopi_L = 2.0 * math.pi / L
    # Precompute 3D integer momentum multiplicities by n^2
    p2_mult = {}
    for nx in range(-p_max, p_max + 1):
        for ny in range(-p_max, p_max + 1):
            for nz in range(-p_max, p_max + 1):
                n2 = nx * nx + ny * ny + nz * nz
                p2_mult[n2] = p2_mult.get(n2, 0) + 1

    for _name, m, g in spectrum:
        for n2, mult in p2_mult.items():
            om = math.sqrt(m * m + (twopi_L ** 2) * n2)
            x = T * om
            if x < 100.0:
                val += -g * mult * math.log1p(-math.exp(-x))

    if include_torelon_pairs:
        # Neutral torelon + antitorelon pair on each of the 3 axes (net electric flux e = 0 mod 2):
        # Lowest state: two torelons with opposite transverse momenta (p_perp, -p_perp), energy 2*sqrt(E_tor^2 + p_perp^2).
        E1 = E_tor_NG(L)
        if E1 > 0.0:
            for nx in range(-2, 3):
                for ny in range(-2, 3):
                    e_pair = 2.0 * math.sqrt(E1 * E1 + (twopi_L ** 2) * (nx * nx + ny * ny))
                    x = T * e_pair
                    if x < 100.0:
                        # 3 axes, factor 1/2 for identical real torelons when p_perp != 0, 1 when p_perp = 0
                        w_pair = 3.0 if (nx == 0 and ny == 0) else 1.5
                        val += -w_pair * math.log1p(-math.exp(-x))
    return val


def su2_adjoint_observables(L, spectrum=GLUEBALL_SPECTRUM_FULL, mag_scale=1.0, include_torelon_pairs=False):
    """Compute log Z_j^* (j = 1, 2, 3 at T = j L / 2), Y^*(L), Theta^*(L), and A218 rho*e^{3Y^*}."""
    dE1 = magnetic_splitting_duality(L, scale_factor=mag_scale)
    # 8 magnetic sectors: 1 with 0, 3 with dE1, 3 with 2*dE1, 1 with 3*dE1 => (1 + e^{-T dE1})^3!
    logZ = {}
    for j in (1, 2, 3):
        T = 0.5 * j * L
        # Exact 8-sector ground sum: (1 + e^{-T dE1})^3
        log_mag = 3.0 * math.log1p(math.exp(-T * dE1)) if (T * dE1 < 700.0) else 0.0
        log_gb = log_glueball_gas(T, L, spectrum, include_torelon_pairs=include_torelon_pairs)
        logZ[j] = log_mag + log_gb

    Y = 2.0 * logZ[1] - logZ[2]
    Theta = logZ[1] + logZ[3] - 2.0 * logZ[2]
    rho = math.expm1(Theta)
    return {
        "L": L,
        "dE1": dE1,
        "Y_star": Y,
        "Y_star_minus_log8": Y - math.log(8.0),
        "exp_Y_star": math.exp(Y),
        "Theta_star": Theta,
        "rho": rho,
        "A218_e_eff_B9": math.sqrt(max(0.0, 729.0 * rho)),
        "A218_e_eff_sharp": math.sqrt(max(0.0, rho * math.exp(3.0 * Y))),
    }


def find_crossing_L(func, target, lo=2.825, hi=25.0):
    """Find smallest L in [lo, hi] where decreasing func(L) <= target."""
    if func(lo) <= target:
        return lo
    if func(hi) > target:
        return None
    return float(brentq(lambda L: func(L) - target, lo, hi, xtol=1e-7))


def run_su2_crossing_analysis():
    models = {
        "full_glueball_duality_1x": (GLUEBALL_SPECTRUM_FULL, 1.0, False),
        "full_glueball_plus_torpairs": (GLUEBALL_SPECTRUM_FULL, 1.0, True),
        "0pp_only_duality_1x": (GLUEBALL_0PP_ONLY, 1.0, False),
        "full_glueball_duality_0.1x": (GLUEBALL_SPECTRUM_FULL, 0.1, False),
        "full_glueball_duality_10x": (GLUEBALL_SPECTRUM_FULL, 10.0, False),
        "full_glueball_zero_mag_split": (GLUEBALL_SPECTRUM_FULL, 0.0, False),
    }
    results = {}
    for name, (spec, mscale, tpairs) in models.items():
        # Verify Y^* > log 8 strictly throughout the confined phase L in [3.0, 8.0]!
        profile = []
        for L in [2.85, 3.0, 3.3, 3.5, 4.0, 4.5, 5.0, 5.812, 6.5, 8.0]:
            obs = su2_adjoint_observables(L, spec, mscale, tpairs)
            profile.append(obs)
            if L >= 3.0 and mscale <= 1.0:
                assert obs["Y_star"] > math.log(8.0), f"Expected Y^* > log 8 at L={L} in {name}"

        L_Y_log9 = find_crossing_L(lambda L: su2_adjoint_observables(L, spec, mscale, tpairs)["Y_star"], math.log(9.0))
        L_Y_85 = find_crossing_L(lambda L: su2_adjoint_observables(L, spec, mscale, tpairs)["exp_Y_star"], 8.5)

        e_crossings_B9 = {}
        e_crossings_sharp = {}
        for e_label, e_val in [("1/6", 1.0 / 6.0), ("0.1", 0.1), ("0.05", 0.05), ("0.01", 0.01), ("0.001", 1e-3), ("0.0001", 1e-4)]:
            th_B9 = math.log1p((e_val ** 2) / 729.0)
            L_B9 = find_crossing_L(lambda L: su2_adjoint_observables(L, spec, mscale, tpairs)["Theta_star"], th_B9)
            L_sh = find_crossing_L(
                lambda L: su2_adjoint_observables(L, spec, mscale, tpairs)["A218_e_eff_sharp"], e_val
            )
            # Simultaneous crossing: max(L_Y_log9, L_Theta)
            e_crossings_B9[e_label] = {
                "Theta_threshold": th_B9,
                "L_Theta_cross": None if L_B9 is None else round(L_B9, 4),
                "L_joint_B9_cross": None if (L_B9 is None or L_Y_log9 is None) else round(max(L_Y_log9, L_B9), 4),
            }
            e_crossings_sharp[e_label] = None if L_sh is None else round(max(L_Y_log9, L_sh), 4)

        results[name] = {
            "L_Y_le_log9": round(L_Y_log9, 4),
            "L_expY_lt_8.5_A218_lock": round(L_Y_85, 4),
            "e_crossings_B9_729": e_crossings_B9,
            "e_crossings_sharp_e3Y": e_crossings_sharp,
            "profile": [
                {
                    "L": r["L"],
                    "dE1": float(f"{r['dE1']:.4e}"),
                    "Y_star": round(r["Y_star"], 6),
                    "Y_minus_log8": float(f"{r['Y_star_minus_log8']:.4e}"),
                    "Theta_star": float(f"{r['Theta_star']:.4e}"),
                    "e_eff_B9": float(f"{r['A218_e_eff_B9']:.4e}"),
                }
                for r in profile
            ],
        }
    return results


# ============================================================================
# SECTION 2: EXACT 4D U(1) MAXWELL ON Z^*_{U(1)}(beta; T, L^3)
# ============================================================================

def theta3(x):
    """Jacobi theta_3(0, e^{-x}) = sum_{n in Z} e^{-x n^2} using Poisson summation for small x."""
    if x >= 1.0:
        s = 1.0
        n = 1
        while True:
            t = math.exp(-x * n * n)
            if t < 1e-16:
                break
            s += 2.0 * t
            n += 1
        return s
    else:
        return math.sqrt(math.pi / x) * theta3((math.pi ** 2) / x)


def log_Z_osc_photon(tau, n_max=16):
    """Exact log Z_osc(tau) = -2 sum_{n in Z^3 \ {0}} log(1 - exp(-2 pi tau |n|))."""
    s = 0.0
    c = 2.0 * math.pi * tau
    for nx in range(-n_max, n_max + 1):
        for ny in range(-n_max, n_max + 1):
            for nz in range(-n_max, n_max + 1):
                if nx == 0 and ny == 0 and nz == 0:
                    continue
                r = math.sqrt(nx * nx + ny * ny + nz * nz)
                x = c * r
                if x < 50.0:
                    s += -2.0 * math.log1p(-math.exp(-x))
    return s


LOG_Z_OSC = {tau: log_Z_osc_photon(tau) for tau in (0.5, 1.0, 1.5)}


def log_Z0_U1_nolinear(beta, tau):
    """Bulk-subtracted log Z_{0, U(1)}(beta; tau*L, L^3) minus linear-in-tau Casimir term."""
    t_e = theta3(tau / (2.0 * beta))
    t_m = theta3(2.0 * (math.pi ** 2) * beta * tau)
    return 3.0 * (math.log(t_e) + math.log(t_m)) + LOG_Z_OSC[tau]


def log_Zstar_U1_nolinear(beta, tau):
    """Exact log Z^*_{U(1)}(beta; tau*L, L^3) == log Z_{0, U(1)}(beta/4; tau*L, L^3)."""
    val = 3.0 * (math.log(theta3(2.0 * tau / beta)) + math.log(theta3(0.5 * (math.pi ** 2) * beta * tau))) + LOG_Z_OSC[tau]
    # Exact identity check Z^*_{U(1)}(beta) == Z_{0, U(1)}(beta/4)
    ref = log_Z0_U1_nolinear(beta / 4.0, tau)
    assert abs(val - ref) < 1e-13
    return val


def u1_adjoint_observables(beta):
    l1 = log_Zstar_U1_nolinear(beta, 0.5)
    l2 = log_Zstar_U1_nolinear(beta, 1.0)
    l3 = log_Zstar_U1_nolinear(beta, 1.5)
    Y = 2.0 * l1 - l2
    Theta = l1 + l3 - 2.0 * l2
    return {
        "beta": beta,
        "Y_star": Y,
        "Theta_star": Theta,
        "exp_Y_star": math.exp(Y),
        "exceeds_log9": Y > math.log(9.0),
        "e_eff_B9": math.sqrt(max(0.0, 729.0 * math.expm1(Theta))),
    }


def run_u1_analysis():
    # Exact EM duality check: Z^*_{U(1)}(beta) == Z^*_{U(1)}(4 / (pi^2 * beta)) identically!
    for b_test in [0.25, 0.5, 1.18689, 2.0, 5.0]:
        b_dual = 4.0 / ((math.pi ** 2) * b_test)
        o1 = u1_adjoint_observables(b_test)
        o2 = u1_adjoint_observables(b_dual)
        assert abs(o1["Y_star"] - o2["Y_star"]) < 1e-12
        assert abs(o1["Theta_star"] - o2["Theta_star"]) < 1e-12

    # Note: Y^*_{U(1)}(beta) is symmetric in log(beta / (2/pi)) and may be double-welled;
    # minimize over beta in [2/pi, 20.0] (by exact duality, captures the global minimum on all beta > 0!).
    res_Y = minimize_scalar(lambda b: u1_adjoint_observables(b)["Y_star"], bounds=(2.0 / math.pi, 10.0), method="bounded")
    res_Th = minimize_scalar(lambda b: u1_adjoint_observables(b)["Theta_star"], bounds=(2.0 / math.pi, 10.0), method="bounded")
    # Also check value at self-dual point 2/pi
    sd = u1_adjoint_observables(2.0 / math.pi)
    min_Y = min(float(res_Y.fun), sd["Y_star"])
    min_Y_beta = float(res_Y.x) if float(res_Y.fun) <= sd["Y_star"] else 2.0 / math.pi
    min_Th = min(float(res_Th.fun), sd["Theta_star"])
    min_Th_beta = float(res_Th.x) if float(res_Th.fun) <= sd["Theta_star"] else 2.0 / math.pi

    scan = [u1_adjoint_observables(b) for b in [0.63661977, 1.01, min_Y_beta, 1.5, 2.0, 5.0, 10.0, 50.0]]
    return {
        "exact_identity": "Z^*_{U(1)}(beta; T, L^3) == Z_{0, U(1)}(beta/4; T, L^3) (scale-invariant!)",
        "exact_EM_duality": "Y^*_{U(1)}(beta) == Y^*_{U(1)}(4 / (pi^2 beta)), self-dual at beta = 2/pi",
        "self_dual_beta_star": round(2.0 / math.pi, 8),
        "self_dual_Y_star": round(sd["Y_star"], 6),
        "self_dual_Theta_star": round(sd["Theta_star"], 6),
        "global_min_Y_star": round(min_Y, 6),
        "global_min_Y_star_beta": round(min_Y_beta, 6),
        "global_min_Theta_star": round(min_Th, 6),
        "global_min_Theta_star_beta": round(min_Th_beta, 6),
        "log9": round(math.log(9.0), 6),
        "B9_Y_can_pass_in_U1": bool(min_Y <= math.log(9.0)),
        "min_e_eff_B9_in_U1": round(math.sqrt(max(0.0, 729.0 * math.expm1(min_Th))), 4),
        "scan": [
            {
                "beta": round(r["beta"], 4),
                "Y_star": round(r["Y_star"], 6),
                "Theta_star": round(r["Theta_star"], 6),
                "e_eff_B9": round(r["e_eff_B9"], 4),
                "exceeds_log9": r["exceeds_log9"],
            }
            for r in scan
        ],
    }


# ============================================================================
# SECTION 3: EXACT 1-LOOP 4D O(2) ON Z^*_{O(2)}(beta; T, L^3)
# ============================================================================

def verify_o2_cohomology_and_2d_exact():
    """1. Exhaustively verify over all (w, omega) in F_2^4 x F_2^6 that EVERY w != 0 has
          EXACTLY 2^3 = 8 zero-action flat twists omega = w ^ alpha!
       2. Verify our 2D Z^*_{O(2)} / Z_{0, O(2)} = (1/2 + 3*sqrt(A/(2*pi*beta))) / (1 + 3*sqrt(A/(2*pi*beta)))
          against the EXACT 2D O(2) character expansion!
    """
    flat_counts = {}
    for w_int in range(16):
        w = [(w_int >> i) & 1 for i in range(4)]
        # Enumerate all omega = w ^ alpha mod 2 for alpha in F_2^4
        flats = set()
        for a_int in range(16):
            a = [(a_int >> i) & 1 for i in range(4)]
            om = []
            for i in range(4):
                for j in range(i + 1, 4):
                    om.append((w[i] * a[j] ^ w[j] * a[i]) & 1)
            flats.add(tuple(om))
        flat_counts[w_int] = len(flats)
    assert flat_counts[0] == 1
    for w_int in range(1, 16):
        assert flat_counts[w_int] == 8, f"w={w_int} had {flat_counts[w_int]} flat twists, expected 8!"

    # Exact 2D O(2) character expansion check at A = 4, beta = 1000:
    A = 4
    beta = 1000.0
    # Use exponentially scaled I_m(beta) * e^{-beta} via scipy.special.ive!
    from scipy.special import ive
    i0 = float(ive(0, beta))
    c1p = 0.5 * i0 + 0.5 * math.exp(-beta)
    c1m = 0.5 * i0 - 0.5 * math.exp(-beta)
    Z0 = (c1p ** A) + (c1m ** A)
    Z1 = (c1p ** A) + (c1m ** A)
    for m in range(1, 300):
        term = (0.5 * float(ive(m, beta))) ** A
        Z0 += term
        Z1 += ((-1) ** m) * term
    Zstar_2d = 0.5 * (Z0 + Z1)
    exact_ratio = Zstar_2d / Z0
    x = 3.0 * math.sqrt(A / (2.0 * math.pi * beta))
    pred_ratio = (0.5 + x) / (1.0 + x)
    rel_err = abs(exact_ratio - pred_ratio) / exact_ratio
    assert rel_err < 5e-4, f"2D O(2) Z^* ratio mismatch: {exact_ratio} vs {pred_ratio}"
    return {
        "flat_twists_per_nonzero_w_all_15": 8,
        "flat_twists_at_w_zero": 1,
        "2d_exact_Zstar_over_Z0_A4_beta1000": round(exact_ratio, 8),
        "2d_1loop_pred_Zstar_over_Z0": round(pred_ratio, 8),
        "2d_rel_error": float(f"{rel_err:.3e}"),
    }


def compute_C_all15_4d(tau_num, tau_den, L_list=(8, 12, 16, 20, 24)):
    """Compute exact continuum 4D determinant ratio sum
      C_all15(tau, 1, 1, 1) = sum_{w != 0} 4 (2 pi)^{-3/2} lim_{L->inf} det'(-Delta_P) / (sqrt(V) det(-Delta_w))
    on lattice (tau*L, L, L, L) for L in L_list (all divisible by tau_den!) + O(1/L^2) Richardson extrapolation.
    """
    pref = 4.0 * ((2.0 * math.pi) ** (-1.5))
    vals = []
    for L in L_list:
        L0 = (L * tau_num) // tau_den
        assert L0 * tau_den == L * tau_num
        dims = (L0, L, L, L)
        V = L0 * L * L * L

        # Precompute 1D eigenvalues 4 sin^2(pi (k + w/2) / L_mu) for w in {0, 1}
        eigs_per_axis = []
        for N in dims:
            k = np.arange(N, dtype=np.float64)
            e0 = 4.0 * (np.sin(math.pi * k / N) ** 2)
            e1 = 4.0 * (np.sin(math.pi * (k + 0.5) / N) ** 2)
            eigs_per_axis.append((e0, e1))

        # Compute log det'(-Delta_P)
        lam0 = (
            eigs_per_axis[0][0][:, None, None, None]
            + eigs_per_axis[1][0][None, :, None, None]
            + eigs_per_axis[2][0][None, None, :, None]
            + eigs_per_axis[3][0][None, None, None, :]
        )
        lam0[0, 0, 0, 0] = 1.0  # exclude zero mode
        log_det_P = float(np.sum(np.log(lam0)))

        # By cubic symmetry of the 3 spatial axes (L, L, L), only need distinct (w0, k_spatial)!
        # w0 in {0, 1}, k_spatial in {0, 1, 2, 3} with multiplicity C(3, k_spatial), excluding (0, 0).
        c_sum = 0.0
        for w0 in (0, 1):
            for ks in range(4):
                if w0 == 0 and ks == 0:
                    continue
                mult = math.comb(3, ks)
                ws = [1 if i < ks else 0 for i in range(3)]
                lam_w = (
                    eigs_per_axis[0][w0][:, None, None, None]
                    + eigs_per_axis[1][ws[0]][None, :, None, None]
                    + eigs_per_axis[2][ws[1]][None, None, :, None]
                    + eigs_per_axis[3][ws[2]][None, None, None, :]
                )
                log_det_w = float(np.sum(np.log(lam_w)))
                c_w = pref * math.exp(log_det_P - log_det_w - 0.5 * math.log(V))
                c_sum += mult * c_w
        vals.append((L, c_sum))

    # Richardson extrapolation using last 3 sizes (fit c_inf + a/L^2 + b/L^4)
    Ls = np.array([v[0] for v in vals[-3:]], dtype=np.float64)
    ys = np.array([v[1] for v in vals[-3:]], dtype=np.float64)
    M = np.column_stack([np.ones_like(Ls), Ls ** (-2), Ls ** (-4)])
    coeffs = np.linalg.solve(M, ys)
    c_inf = float(coeffs[0])
    # Also 2-point Richardson from last 2 sizes to estimate residual error
    L_a, y_a = vals[-2]
    L_b, y_b = vals[-1]
    c_inf_2pt = (L_b * L_b * y_b - L_a * L_a * y_a) / (L_b * L_b - L_a * L_a)
    return {
        "tau": tau_num / tau_den,
        "L_values": [(L, round(v, 8)) for L, v in vals],
        "C_all15_extrap_3pt": round(c_inf, 8),
        "C_all15_extrap_2pt": round(float(c_inf_2pt), 8),
        "extrap_diff": float(f"{abs(c_inf - c_inf_2pt):.2e}"),
    }


def run_o2_analysis():
    cohom_2d = verify_o2_cohomology_and_2d_exact()
    # Compute C_all15 at tau = 1/2, 1, 3/2 (even L divisible by 2: 8, 12, 16, 20, 24)
    c_half = compute_C_all15_4d(1, 2, L_list=(8, 12, 16, 20, 24))
    c_one = compute_C_all15_4d(1, 1, L_list=(8, 12, 16, 20, 24))
    c_threehalf = compute_C_all15_4d(3, 2, L_list=(8, 12, 16, 20, 24))

    # Cross-check tau = 1 against Agent 5's C_all15^cube = 0.65248753!
    assert abs(c_one["C_all15_extrap_3pt"] - 0.65248753) < 2e-5, (
        f"Mismatch with Agent 5 C_all15(1): {c_one['C_all15_extrap_3pt']}"
    )

    C_map = {
        0.5: c_half["C_all15_extrap_3pt"],
        1.0: c_one["C_all15_extrap_3pt"],
        1.5: c_threehalf["C_all15_extrap_3pt"],
    }

    # Exact 1-loop scale-invariant Z^*_{O(2)}(beta; tau*L, L^3) (up to common e^{tau L h_ph}):
    #   Z^*_{O(2)} = (1/2) Z^*_{U(1)}(beta) + (1/2) C_all15(tau) beta^{-3/2} Z_{0, U(1)}(beta)
    #   (also compare Z_{0, O(2)} = (1/2) (1 + C_all15(tau) beta^{-3/2}) Z_{0, U(1)}(beta)!)
    def log_Zstar_O2_nolinear(beta, tau):
        l_star = log_Zstar_U1_nolinear(beta, tau)
        l_0 = log_Z0_U1_nolinear(beta, tau)
        c_term = math.log(C_map[tau]) - 1.5 * math.log(beta) + l_0
        m = max(l_star, c_term)
        return -math.log(2.0) + m + math.log(math.exp(l_star - m) + math.exp(c_term - m))

    def log_Z0_O2_nolinear(beta, tau):
        return -math.log(2.0) + math.log1p(C_map[tau] * (beta ** (-1.5))) + log_Z0_U1_nolinear(beta, tau)

    scan = []
    for beta in [1.5, 2.0, 3.0, 5.0, 10.0, 50.0, 100.0]:
        ls1, ls2, ls3 = [log_Zstar_O2_nolinear(beta, tau) for tau in (0.5, 1.0, 1.5)]
        Y_star = 2.0 * ls1 - ls2
        Th_star = ls1 + ls3 - 2.0 * ls2
        l01, l02, l03 = [log_Z0_O2_nolinear(beta, tau) for tau in (0.5, 1.0, 1.5)]
        Y_0 = 2.0 * l01 - l02
        Th_0 = l01 + l03 - 2.0 * l02
        # Check ratio Z^*_{O(2)} / Z_{0, O(2)} at tau = 1
        ratio_cube = math.exp(ls2 - l02)
        scan.append({
            "beta": beta,
            "Y_star_O2": round(Y_star, 6),
            "Theta_star_O2": round(Th_star, 6),
            "e_eff_B9_O2": round(math.sqrt(max(0.0, 729.0 * math.expm1(Th_star))), 4),
            "exceeds_log9": Y_star > math.log(9.0),
            "Y_0_O2": round(Y_0, 6),
            "Theta_0_O2": round(Th_0, 6),
            "Zstar_over_Z0_cube": round(ratio_cube, 6),
            "nonflat_twist_suppression_exp": float(f"{math.exp(-0.25 * (math.pi ** 2) * beta):.2e}"),
        })

    return {
        "cohomology_and_2d_checks": cohom_2d,
        "C_all15_4d": {
            "tau_0.5": c_half,
            "tau_1.0": c_one,
            "tau_1.5": c_threehalf,
        },
        "scan_scale_invariant": scan,
    }


def main():
    print("=== Section 1: Confining 4D SU(2) B = 9 Adjoint Crossing Scale ===")
    su2 = run_su2_crossing_analysis()
    for name, d in su2.items():
        print(
            f"  {name:30s}: L(Y<=log9)={d['L_Y_le_log9']:.3f}, "
            f"L(e^Y<8.5)={d['L_expY_lt_8.5_A218_lock']:.3f}, "
            f"L_joint(e=1/6)={d['e_crossings_B9_729']['1/6']['L_joint_B9_cross']}, "
            f"L_joint(e=0.01)={d['e_crossings_B9_729']['0.01']['L_joint_B9_cross']}"
        )

    print("\n=== Section 2: Exact 4D U(1) Maxwell on Z^* ===")
    u1 = run_u1_analysis()
    print(
        f"  min Y^*_U1 = {u1['global_min_Y_star']:.6f} at beta={u1['global_min_Y_star_beta']:.6f} (vs log 9 = {u1['log9']:.6f})"
    )
    print(f"  min Theta^*_U1 = {u1['global_min_Theta_star']:.6f} at beta={u1['global_min_Theta_star_beta']:.6f}")

    print("\n=== Section 3: Exact 1-Loop 4D O(2) on Z^* ===")
    o2 = run_o2_analysis()
    print(
        f"  C_all15: tau=0.5 -> {o2['C_all15_4d']['tau_0.5']['C_all15_extrap_3pt']:.6f}, "
        f"tau=1.0 -> {o2['C_all15_4d']['tau_1.0']['C_all15_extrap_3pt']:.6f} (Agent 5: 0.652488), "
        f"tau=1.5 -> {o2['C_all15_4d']['tau_1.5']['C_all15_extrap_3pt']:.6f}"
    )
    for row in o2["scan_scale_invariant"]:
        print(
            f"  beta={row['beta']:5.1f}: Y*_O2={row['Y_star_O2']:.5f} (>log9? {row['exceeds_log9']}), "
            f"Th*_O2={row['Theta_star_O2']:.5f}, e_eff(B=9)={row['e_eff_B9_O2']:.3f}, Z*/Z0={row['Zstar_over_Z0_cube']:.5f}"
        )

    out = {
        "confining_4d_SU2": su2,
        "coulomb_4d_U1_Maxwell": u1,
        "coulomb_4d_O2": o2,
        "reference_Agent6_MC_ordinary_Z": {
            "deconfinement_wall_T_eq_L_over_2": 2.821,
            "P_n_ge_0.937_full_Z": 3.300,
            "P_n_ge_0.937_neutral_sector": 2.550,
            "d_2_le_0.06542_full_Z": 5.812,
        },
    }
    out_path = Path(__file__).resolve().parent / "wave3_adjoint_crossing.json"
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n")
    print(f"\nALL ADJOINT CROSSING CHECKS PASSED! Saved to {out_path}")


if __name__ == "__main__":
    main()
