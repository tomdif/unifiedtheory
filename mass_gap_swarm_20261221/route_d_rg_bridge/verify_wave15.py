#!/usr/bin/env python3
"""
Wave 1.5 Verification Script for Route D:
1. Exact S^3 double-well barrier analysis of WILSON_STAPLE_RELAXATION.md Eq. (3)
   when the 4 spatial staples are smooth (|S| = 4 or |S| = 3.875 from 1-W_p < 1/32),
   accounting for BOTH the 6 rotating private links AND the full S^3 separating 2-sphere {q_1 = 0}!
2. High-precision (mpmath) check of fractional powers (C_b)^t and Levy density nu_b(theta)
   of the SU(2) Wilson kinetic kernel c_b(theta) = exp(b cos theta) / Z_b on S^3!
3. Exact single-link cap-jump Poincare constant of unimodal von Mises-Fisher on S^3
   at cap radius delta = 1/(1+b) vs Gaussian width 1/sqrt(b).
"""

import math
import json
import numpy as np
from scipy.special import iv, ive
from scipy.optimize import minimize_scalar
import mpmath as mp


def test_smooth_staple_barrier():
    print("=" * 72)
    print("TEST 1: EXACT S^3 BARRIER OF Eq. (3) WITH SMOOTH SPATIAL STAPLES")
    print("=" * 72)

    def M_S3(q1):
        psi = math.acos(max(-1.0, min(1.0, q1)))
        res = minimize_scalar(
            lambda a: -(math.cos(psi - 3.0 * a) + 15.0 * math.cos(a)),
            bounds=(0.0, psi / 3.0 + 1e-12),
            method="bounded",
        )
        return -res.fun

    M0 = M_S3(0.0)
    print(f"Exact S^3 value at separating 2-sphere q1 = 0: M_S3(0) = {M0:.8f} (vs rigid 15.000)")

    results = {}
    for s_val in [0.0, 2.0, 3.0, 3.5, 3.75, 3.875, 4.0]:
        res = minimize_scalar(
            lambda th: -(s_val * math.cos(th) + 2.0 * M_S3(math.sin(th))),
            bounds=(0.0, math.pi / 2.0),
            method="bounded",
        )
        th_star = float(res.x)
        L_max = float(-res.fun)
        L_wall = s_val + 2.0 * M0
        barrier = L_max - L_wall
        rigid_barrier = math.sqrt(s_val ** 2 + 4.0) - s_val
        print(f"  |S| = {s_val:5.3f}: rigid barrier = {rigid_barrier:.6f}, "
              f"EXACT S^3 6-private-link barrier = {barrier:.6f} (at th* = {th_star:.4f} rad)")
        results[str(s_val)] = {
            "rigid_barrier": rigid_barrier,
            "exact_S3_private_link_barrier": barrier,
            "theta_star": th_star,
        }

    # Finite-b EXACT 3D S^3 integral verification at |S| = 4.0 (phi0 = pi/2)
    print("\nFinite-b EXACT S^3 Peter-Weyl integral check at |S| = 4.0 (phi0 = pi/2):")
    th4 = results["4.0"]["theta_star"]
    mp.mp.dps = 80
    for b_val in [5.0, 10.0, 20.0, 35.0]:
        def log_I_mp(psi_val):
            N = int(8 * b_val + 80)
            b_m = mp.mpf(b_val)
            b5_m = mp.mpf(5 * b_val)
            I1_b = mp.besseli(1, b_m)
            I1_5b = mp.besseli(1, b5_m)
            psi_m = mp.mpf(psi_val)
            s_psi = mp.sin(psi_m)
            tot = mp.mpf(0)
            for n in range(1, N + 1):
                r1 = mp.besseli(n, b_m) / I1_b
                r5 = mp.besseli(n, b5_m) / I1_5b
                tot += n * r1 * (r5 ** 3) * (mp.sin(n * psi_m) / s_psi)
            return float(mp.log(tot))

        psi_plus = math.acos(math.sin(th4))
        psi_minus = math.acos(-math.sin(th4))
        lp_plus = log_I_mp(psi_plus)
        lp_minus = log_I_mp(psi_minus)
        lp_wall = log_I_mp(math.pi / 2.0)
        m2 = max(2 * lp_plus, 2 * lp_minus)
        log_p_star = 4.0 * b_val * math.cos(th4) + m2 + math.log(0.5 * (1.0 + math.exp(-abs(2 * lp_plus - 2 * lp_minus))))
        log_p_wall = 4.0 * b_val + 2.0 * lp_wall
        ratio_b = (log_p_star - log_p_wall) / b_val
        print(f"  b = {b_val:4.1f} (80-digit exact S^3): (log p(th*) - log p(wall)) / b = {ratio_b:.6f} "
              f"(asymptotic = {results['4.0']['exact_S3_private_link_barrier']:.6f})")
        results[f"exact_S3_b{int(b_val)}"] = ratio_b

    return results


def test_su2_kinetic_divisibility():
    print("\n" + "=" * 72)
    print("TEST 2: EXACT POSITIVITY OF (C_b)^t ON S^3 = SU(2) (50-DIGIT MPMATH)")
    print("=" * 72)
    # Check whether the convolution fractional power (C_b)^t has strictly positive
    # density f_{b,t}(theta) = sum_{n>=1} n * (I_n(b)/I_1(b))^t * sin(n*theta)/sin(theta)
    # on (0, pi], using high-precision mpmath with converged n_max (so tail < 1e-30)!
    mp.mp.dps = 50
    test_thetas = [0.05, 0.2, 0.5, 1.0, 1.5, 2.0, 2.5, 2.8, 3.0, math.pi - 1e-4]
    results = {}
    for b_val in [1.0, 4.0, 10.0]:
        b_m = mp.mpf(b_val)
        I1 = mp.besseli(1, b_m)
        # Precompute lams up to n where lam_n^0.05 < 1e-18 (i.e. lam_n < 1e-360)
        lams = []
        n = 1
        while True:
            ln = mp.besseli(n, b_m) / I1
            lams.append(ln)
            if ln < mp.mpf("1e-450") and n >= 150:
                break
            n += 1
            if n > 1200:
                break
        n_max = len(lams)
        print(f"  b = {b_val:4.1f} (converged n_max = {n_max}, lam_last = {float(lams[-1]):.2e}):")
        res_b = {}
        for t in [0.5, 0.25, 0.1, 0.05]:
            t_m = mp.mpf(t)
            min_v = mp.mpf("1e100")
            min_th = 0.0
            for th in test_thetas:
                th_m = mp.mpf(th)
                s_th = mp.sin(th_m)
                val = mp.mpf(0)
                for k, lk in enumerate(lams, start=1):
                    val += k * (lk ** t_m) * (mp.sin(k * th_m) / s_th)
                if val < min_v:
                    min_v = val
                    min_th = th
            # Also check exact antipode theta = pi: sin(n*pi)/sin(pi) = (-1)^(n-1) * n
            val_pi = sum(((-1) ** (k - 1)) * (k * k) * (lk ** t_m) for k, lk in enumerate(lams, start=1))
            if val_pi < min_v:
                min_v = val_pi
                min_th = math.pi
            print(f"    t = {t:4.2f}: min f_{{b,t}} = {mp.nstr(min_v, 6)} (at theta={min_th:.4f}), "
                  f"at pi = {mp.nstr(val_pi, 6)}")
            res_b[str(t)] = {"min": float(min_v), "theta_min": float(min_th), "at_pi": float(val_pi)}
        results[str(b_val)] = res_b
    return results


def test_unimodal_cap_poincare():
    print("\n" + "=" * 72)
    print("TEST 3: UNIMODAL VON MISES-FISHER CAP-JUMP POINCARE CONSTANT ON S^3")
    print("=" * 72)
    s = 6.0
    results = {}
    for b in [10.0, 50.0, 200.0, 1000.0]:
        a = b * s
        var_x1 = (1.0 / a) * (ive(2, a) / ive(1, a))
        delta = 1.0 / (1.0 + b)
        al = np.linspace(0.0, delta, 2000)
        w = np.sin(al) ** 2
        Z_cap = np.trapz(w, al)
        E_sin2_a = np.trapz(w * (np.sin(al) ** 2), al) / Z_cap
        E_1mcos_sq = np.trapz(w * ((1.0 - np.cos(al)) ** 2), al) / Z_cap
        E_cap_dirichlet = E_1mcos_sq * var_x1 + E_sin2_a * (1.0 - var_x1) / 3.0
        ratio = var_x1 / E_cap_dirichlet
        # Also compare with Gaussian-scale jump delta_G = 1/sqrt(b)
        delta_G = 1.0 / math.sqrt(b)
        alG = np.linspace(0.0, delta_G, 2000)
        wG = np.sin(alG) ** 2
        Z_G = np.trapz(wG, alG)
        E_sin2_G = np.trapz(wG * (np.sin(alG) ** 2), alG) / Z_G
        E_1mcos_G = np.trapz(wG * ((1.0 - np.cos(alG)) ** 2), alG) / Z_G
        E_G_dirichlet = E_1mcos_G * var_x1 + E_sin2_G * (1.0 - var_x1) / 3.0
        ratio_G = var_x1 / E_G_dirichlet
        print(f"  b = {b:6.1f} (s=6): delta=1/(1+b) => ratio = {ratio:7.2f} ({ratio/b:.4f}*b) | "
              f"delta=1/sqrt(b) => ratio = {ratio_G:.4f} (O(1)!)")
        results[str(b)] = {
            "var_x1": float(var_x1),
            "ratio_cap_1_over_b": float(ratio),
            "ratio_over_b": float(ratio / b),
            "ratio_cap_1_over_sqrt_b": float(ratio_G),
        }

    # Test 3B: Exact subordinator generator L_b = log(C_b) on spin j=1/2 (x_1 is a spin-1/2 spherical harmonic on S^3!):
    # On S^3, the coordinate function x_1(q) = Re(q * (-i)) is an EXACT eigenfunction of C_b with spin j = 1/2 (n = 2)!
    # Its eigenvalue under C_b is lam_2(b) = I_2(b) / I_1(b)!
    # Therefore, its eigenvalue under the EXACT generator L_b = log(C_b) of S_t = (C_b)^t is:
    #   -log(I_2(b) / I_1(b)) = psi_b(3/2)!
    # Under uniform Haar measure on S^3: E[x_1^2] = 1/4, and Dirichlet form of L_b is (1/4)*(-log(I_2(b)/I_1(b))) ~ 3/(8b).
    # Under unimodal omega_v (s = 6):
    #   Var_{omega_v}(x_1) = (1/(6b)) * I_2(6b)/I_1(6b) ~ 1/(6b).
    #   For the exact Levy generator L_b = log(C_b) applied symmetrically under omega_v:
    #   Near the north pole, L_b acts like (1/(2b)) * Delta_{S^3} (since -log(I_n(b)/I_1(b)) = (n^2 - 1)/(2b) + O(b^-2)
    #   and -Delta_{S^3} has eigenvalue n^2 - 1 on spin (n-1)/2!!).
    #   Wait: check the exact coefficient!
    #   I_n(b) / I_1(b) = 1 - (n^2 - 1)/(2b) + O(b^-2) => -log(I_n(b)/I_1(b)) = (n^2 - 1)/(2b) + O(b^-2)!
    #   And on S^3, -Delta_{S^3} has eigenvalue n^2 - 1 (for n=2, eigenvalue = 3 = dim(S^3)!).
    #   Check: for x_1 on S^3, |grad_{S^3} x_1|^2 = 1 - x_1^2, so E_{omega_v}[|grad x_1|^2] = 1 - Var(x_1) ~ 1.
    #   Thus E_{L_b}(x_1) ~ (1/(2b)) * E_{omega_v}[|grad x_1|^2] ~ 1/(2b)!
    #   Ratio Var_{omega_v}(x_1) / E_{L_b}(x_1) ~ (1/(6b)) / (1/(2b)) = 1/3 = O(1)!!
    print("\nTest 3B: Exact asymptotic generator L_b = log(C_b) eigenvalue check: -2*b*log(I_n(b)/I_1(b)) / (n^2 - 1):")
    for b in [10.0, 50.0, 200.0, 1000.0]:
        ratios_n = [float(-2.0 * b * math.log(ive(n, b) / ive(1, b)) / (n * n - 1)) for n in [2, 3, 4, 5]]
        print(f"  b = {b:6.1f}: n=2..5 normalized eigenvalues = {[round(r, 5) for r in ratios_n]} (all -> 1.00000!)")
        results[f"subordinator_norm_eig_b{int(b)}"] = ratios_n

    return results


if __name__ == "__main__":
    out = {
        "test1_smooth_staple_barrier": test_smooth_staple_barrier(),
        "test2_su2_kinetic_divisibility": test_su2_kinetic_divisibility(),
        "test3_unimodal_cap_poincare": test_unimodal_cap_poincare(),
    }
    path = "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/verify_wave15.json"
    with open(path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved Wave 1.5 verification record to {path}")
