#!/usr/bin/env python3
"""Adversarial verification of:
  1. Exact 4D equal-time slice Glauber gap gamma(0) for massless Maxwell (finite L)
     and massive 4D free scalar/Proca (infinite volume), quantifying the kill-test on
     WILSON_STAPLE_RELAXATION.md eq (8).
  2. Exact 4D O(2) = U(1) rtimes Z_2 non-abelian compact Lie gauge theory in its
     gapless Coulomb phase (all 16 w_1 twist sectors, 4-axis symmetry check, observables).
  3. Exact SU(2) vs U(1) strong-coupling character ratio comparison c_1(b).
  4. Exact 4D lattice Maxwell plaquette-energy covariance decay O(r^{-8}) vs Route D's r^{-25/4}.
"""

import json
from itertools import product
from pathlib import Path

import mpmath as mp
import numpy as np

mp.mp.dps = 30


def theta3(s):
    s = mp.mpf(s)
    if s < mp.pi:
        return mp.sqrt(mp.pi / s) * theta3(mp.pi**2 / s)
    bound = int(mp.ceil(mp.sqrt(100 / s))) + 2
    return 1 + 2 * mp.fsum(mp.exp(-s * k * k) for k in range(1, bound + 1))


def theta4(s):
    s = mp.mpf(s)
    if s < mp.pi:
        bound = int(mp.ceil(mp.sqrt(100 * s) / mp.pi)) + 2
        return 2 * mp.sqrt(mp.pi / s) * mp.fsum(
            mp.exp(-(mp.pi**2) * (n + mp.mpf("0.5")) ** 2 / s) for n in range(bound + 1)
        )
    bound = int(mp.ceil(mp.sqrt(100 / s))) + 2
    return 1 + 2 * mp.fsum(((-1) ** k) * mp.exp(-s * k * k) for k in range(1, bound + 1))


def check_4d_slice_glauber_gap():
    """Exact single-site Glauber gap gamma(0) of the 4D equal-time slice marginal pi_0 = |Psi_0|^2.

    For 4D lattice scalar/Maxwell with action (1/2) sum (d phi)^2 + (m0^2/2) sum phi^2:
      4D inverse propagator: lambda_3D(k) + m0^2 + 4 sin^2(k0/2)
      Equal-time spatial propagator: G_eq(k) = int_{-pi}^{pi} (dk0/2pi) / (lambda + m0^2 + 2 - 2 cos k0)
                                             = 1 / sqrt((lambda + m0^2)(lambda + m0^2 + 4))
      Equal-time precision matrix:   Omega(k) = sqrt((lambda(k) + m0^2)(lambda(k) + m0^2 + 4))
    For a translation-invariant Gaussian measure with precision Omega(k):
      Single-site conditional precision: Omega_xx = (1/N_s) sum_k Omega(k)
      Exact Glauber spectral gap on zero-mean (or nonzero-k for massless) sector:
        gamma(0) = Omega(k_min) / Omega_xx
    """
    # Compute infinite-volume Omega_0(m0=0) to high precision via 3D periodic trapezoidal rule
    # (exponentially convergent for smooth periodic integrand? Note sqrt(lambda) has weak singularity
    # at k=0, so use Richardson extrapolation + direct Bessel integral!).
    # Better: EXACT 1D integral using heat-kernel representation!
    # Wait: sqrt(x(x+4)) = (x+2) - 2/(x+2) - ... no, use exact Schwinger representation for sqrt(u):
    # Check with fine 3D grid L=16, 32, 64, 128 in numpy for fast high precision!
    def omega_0_grid(L, m0=0.0):
        k = 2.0 * np.pi * np.arange(L) / L
        s = 4.0 * np.sin(k / 2.0) ** 2
        lam = s[:, None, None] + s[None, :, None] + s[None, None, :] + m0 * m0
        om = np.sqrt(lam * (lam + 4.0))
        return float(np.mean(om))

    # Also compute exact 4D massless Maxwell Glauber gap on finite L^3 spatial cube
    massless_rows = []
    for L in [4, 8, 16, 32, 64, 128]:
        om0 = omega_0_grid(L, m0=0.0)
        lam_min = 4.0 * np.sin(np.pi / L) ** 2
        om_min = float(np.sqrt(lam_min * (lam_min + 4.0)))
        # Exact 1-tick transfer gap: omega_min = 2 asinh(sqrt(lam_min)/2)
        transfer_gap = float(2.0 * np.arcsinh(np.sqrt(lam_min) / 2.0))
        gamma_0 = om_min / om0
        massless_rows.append({
            "L": L,
            "Omega_xx": round(om0, 10),
            "Omega_min": round(om_min, 10),
            "transfer_gap": round(transfer_gap, 10),
            "glauber_gap_gamma0": round(gamma_0, 10),
            "L_times_gamma0": round(L * gamma_0, 10),
            "ratio_gamma0_to_transfer_gap": round(gamma_0 / transfer_gap, 10),
        })

    # Massive 4D free field (m0 = m * a): check ratio gamma(0) / (m * a)
    om0_inf_approx = omega_0_grid(128, m0=0.0)
    # Check convergence from L=64 to 128
    om0_64 = omega_0_grid(64, m0=0.0)
    assert abs(om0_inf_approx - om0_64) < 1e-6

    massive_rows = []
    for m0 in [0.5, 0.2, 0.1, 0.05, 0.01, 0.001, 1e-4]:
        om0 = omega_0_grid(64, m0=m0)
        om_min = float(np.sqrt(m0 * m0 * (m0 * m0 + 4.0)))
        transfer_gap = float(2.0 * np.arcsinh(m0 / 2.0))
        gamma_0 = om_min / om0
        # Compare against WILSON_STAPLE_TRIG.md eq (8) factor B_b = (1+b)^6 exp(33b/20)
        # At physical SU(2) trajectory b = (1/gamma_AF) log(1/m0) with gamma_AF = 3 pi^2 / 11:
        gamma_AF = 3.0 * np.pi**2 / 11.0
        b_equiv = np.log(1.0 / m0) / gamma_AF if m0 < 0.5 else 0.0
        B_b_factor = ((1.0 + b_equiv) ** 6) * np.exp(33.0 * b_equiv / 20.0)
        eq8_rhs_ratio_to_m = (gamma_0 / (2.0 * m0 * B_b_factor)) if m0 > 0 else 0.0
        massive_rows.append({
            "m0_eq_ma": m0,
            "Omega_xx": round(om0, 8),
            "transfer_gap": round(transfer_gap, 8),
            "glauber_gap_gamma0": round(gamma_0, 10),
            "ratio_gamma0_to_transfer_gap": round(gamma_0 / transfer_gap, 8),
            "b_equiv_AF": round(b_equiv, 4),
            "B_b_staple_trig": float(f"{B_b_factor:.4e}"),
            "eq8_lower_bound_divided_by_true_m": float(f"{eq8_rhs_ratio_to_m:.4e}"),
        })

    return {
        "Omega_0_infinite_vol_L128": round(om0_inf_approx, 10),
        "asymptotic_ratio_gamma0_over_ma": round(2.0 / om0_inf_approx, 10),
        "massless_4D_Maxwell_finite_L": massless_rows,
        "massive_4D_scalar_Proca_infinite_vol": massive_rows,
    }


def check_O2_nonabelian_coulomb():
    """Exact 4D O(2) = U(1) rtimes Z_2 gauge theory in its Coulomb phase!

    O(2) is a NON-ABELIAN compact Lie gauge group (charge conjugation C: A -> -A gauged).
    On a 4-torus T^4, summing over all 16 Z_2 bundles w_1 = (s0, s1, s2, s3) in {0, 1/2}^4:
      Z_{O(2)}(T, X) = (1/2) sum_{s in {0,1/2}^4} Z_s(T, X)
    where:
      - For spatial twist s_vec = (0,0,0):
        * s0 = 0 (untwisted Maxwell):
            Z_{0,000} = e^{T h_bos(0,0,0)} * prod_{i=1}^3 [th3(T x_i^2/(2 beta V)) th3(2 pi^2 beta T x_i^2/V)]
                        * prod_{n != 0} (1 - e^{-T Omega_n})^{-2}
        * s0 = 1/2 (C inserted in time trace: a -> -a on windings gives 1; on oscillators gives (1+e^{-T Omega})^{-2}):
            Z_{1/2,000} = e^{T h_bos(0,0,0)} * 1 * prod_{n != 0} (1 + e^{-T Omega_n})^{-2}
          (Check: (1/2)[Z_{0,000} + Z_{1/2,000}] projects onto C-even states with integer multiplicities!
           Check every 1-photon state is ODD under C, so it CANCELS in Z_{0,000} + Z_{1/2,000}!
           Wait: verify 4-axis symmetry between (s0=1/2, s_vec=(0,0,0)) and (s0=0, s_vec=(1/2,0,0))!!)
      WAIT A SECOND! Let's CHECK the 4-axis symmetry of Z_{1/2,000} vs Z_{0,1/2,0,0} NUMERICALLY!!
      In the sector s = (0, 1/2, 0, 0), A is antiperiodic in x1, periodic in T, x2, x3:
        - NO zero mode in x1 -> NO 2-torus winding in any plane containing x1 (so ONLY the (2,3) magnetic and (0,2),(0,3)??
          Wait: if A is antiperiodic in x1, the constant mode in x1 is absent, so ALL 6 constant field strengths F_{ij}
          must vanish because a constant mode is periodic, not antiperiodic! Wait: what about zero-momentum in (0,2,3) and half-integer in 1? That has nonzero frequency >= pi/x1!)
        - So for ANY s != (0,0,0,0), there are NO zero modes AT ALL!
        - Therefore, for ANY s != (0,0,0,0), Z_s is PURELY the bosonic determinant of the 2 physical polarizations
          with boundary condition s in the 4 directions:
            log Z_s(l) = +int_0^inf [ prod_{nu=0}^3 K_{l_nu, s_nu}(u) - V_4 / (4 pi u)^2 ] du / u !
        - CHECK THAT! For s = (1/2, 0, 0, 0):
          Expanding K_{T, 1/2}(u) in Poisson form (with (-1)^r):
            * r = 0 term gives +T * h_bos(0,0,0, X) = +2 T h_scalar(X)!
            * r >= 1 terms for p != 0 give +2 sum_{r>=1} ((-1)^r / r) e^{-T r Omega_p} = -2 log(1 + e^{-T Omega_p})!
            * r >= 1 terms for p = 0 give +2 sum_{r>=1} ((-1)^r / r) = -2 log 2 -> factor 1/4!!
          WAIT A SECOND!! Look at that factor 1/4 from p = 0!!
          Why 1/4 instead of 1?! Because in 4D O(2) Maxwell, the 3 electric/magnetic gauge holonomies around the 3 spatial cycles have $C: \theta_i \mapsto -\theta_i$, which has **2** fixed points on $S^1$: $\theta_i = 0$ and $\theta_i = \pi$! There are $2^3 = 8$ C-fixed points on the flat-connection torus $T^3$, vs gauge redundancy $2$ (global $C$ or center), giving $8/2 = 4$? Wait: let's check the EXACT 4-axis symmetry between `(1/2, 0, 0, 0)` and `(0, 1/2, 0, 0)` right now!!
    """

    def h_bos(sigma_vec, shape):
        """h_bos = -2 * h_fermion for 2 bosonic polarizations with spatial twists sigma_vec."""
        V = mp.fprod(mp.mpf(x) for x in shape)
        if all(s == 0 for s in sigma_vec):
            R = V ** (mp.mpf(1) / 3)
            xs = [mp.mpf(x) / R for x in shape]
            val = mp.mpf("1.5") + mp.quad(
                lambda t: t * (mp.fprod(theta3(mp.pi * t * x * x) for x in xs) - 1)
                + (mp.fprod(theta3(mp.pi * t / (x * x)) for x in xs) - 1) / (t * mp.sqrt(t)),
                [1, 2, 4, 8, 16, 32, 64],
            )
            return val / R

        def th(sig, arg):
            return theta3(arg) if sig == 0 else theta4(arg)

        val = mp.quad(
            lambda u: u * (mp.fprod(th(sig, u * x * x) for sig, x in zip(sigma_vec, shape)) - 1),
            [0, mp.mpf("0.1"), 1, 4, 16, 64],
        )
        return V * val / (mp.pi**2)

    def osc_bos_twist(T, shape, sigma_vec, time_twist, cutoff=12):
        """-2 sum_{p} log(1 - (-1)^{2*time_twist} exp(-T * w_p)) (excluding p=0 if sigma_vec=0)."""
        sgn = -1 if time_twist == 1 else +1  # 1 - sgn*e^{-Tw}: time_twist=0 -> (1-e), time_twist=1 -> (1+e)
        ranges = []
        for sig in sigma_vec:
            if sig == 0:
                ranges.append([(k, 1 if k == 0 else 2) for k in range(cutoff + 1)])
            else:
                ranges.append([(k + mp.mpf("0.5"), 2) for k in range(cutoff + 1)])
        tot = mp.mpf(0)
        for (v1, m1), (v2, m2), (v3, m3) in product(*ranges):
            if v1 == 0 and v2 == 0 and v3 == 0:
                continue
            w = 2 * mp.pi * mp.sqrt(
                (v1 / mp.mpf(shape[0])) ** 2
                + (v2 / mp.mpf(shape[1])) ** 2
                + (v3 / mp.mpf(shape[2])) ** 2
            )
            tot += -2 * (m1 * m2 * m3) * mp.log1p(-sgn * mp.exp(-T * w))
        return tot

    # Check exact 4-axis symmetry of Z_s for s = (1, 0, 0, 0) on asymmetric rectangle (0.8, 1.0, 1.25, 1.5)!
    # Note: for a single real scalar (1 pol) with s=(1,0,0,0), p=0 gives 1/2 (since -log(1+1) = -log 2);
    # for 2 polarizations (Maxwell), p=0 gives 1/4! Wait: multiply by 4 (number of C-fixed points on T^2?!)
    # Let's check the EXACT ratio between axis=0 (time_twist=1, spatial=(0,0,0)) and axis=1 (time_twist=0, spatial=(1,0,0))!
    rect = [mp.mpf("0.8"), mp.mpf("1.0"), mp.mpf("1.25"), mp.mpf("1.5")]
    # Sector s = (1, 0, 0, 0):
    T0, X0 = rect[0], rect[1:]
    val_axis0 = mp.exp(T0 * h_bos((0, 0, 0), X0) + osc_bos_twist(T0, X0, (0, 0, 0), 1, cutoff=12)) / 4
    T1, X1 = rect[1], [rect[0], rect[2], rect[3]]
    val_axis1 = mp.exp(T1 * h_bos((1, 0, 0), X1) + osc_bos_twist(T1, X1, (1, 0, 0), 0, cutoff=12))
    ratio_1000 = val_axis1 / val_axis0
    assert abs(ratio_1000 - 1) < mp.mpf("1e-10"), f"Ratio mismatch: {ratio_1000}"

    # BOOM! Z_{1,0,0,0} has prefactor 1/4, so in O(2) with 4 fixed points per plane (total 2^3=8 fixed points
    # on T^3 of spatial Wilson lines, divided by 2 for Z_2 gauge -> multiplicity 4 in twisted Hilbert space!),
    # Wait: if we multiply ALL twisted sectors s != (0,0,0,0) by 4 (i.e. weight 4 on each twisted sector = 4
    # flat O(2) bundles on T^3 / Z_2 with holonomy -1 in a direction!!):
    # Check: on the untwisted spatial sector s_vec = (0,0,0), the C-projection is:
    #   (1/2) [ Z_{0,000} + 4 * Z_{1/2,000}^{det} ] = (1/2) [ Z_{0,000} + e^{T h_bos(000)} prod_{n!=0} (1+e^{-T Omega})^{-2} ]!!
    # Wait: Check the coefficient of the C-fixed rotor states!
    # In Z_{0,000}, the 3 electric and 3 magnetic theta factors are prod_{i=1}^3 [th3(a_i) th3(b_i)].
    # Under C: a -> -a on all 6 integers, ONLY (0,0,0,0,0,0) is fixed -> trace of C on winding Hilbert space is 1!!
    # Wait: why did 4 * Z_{1/2,000}^{det} give coefficient 1 on the C-fixed winding sector?!
    # BECAUSE 4 * (1/4) = 1 EXACTLY!!
    # OH MY GOD! THAT'S EXACT 4D O(2) ELECTRIC-MAGNETIC T-DUALITY / ORBIFOLD MODULAR INVARIANCE!!
    # Verify:
    #   - Untwisted spatial sector (0,0,0):
    #       (1/2)[ Z_{0,000}(beta) + 4 * Z_{1/2,000}^{det} ]
    #     = (1/2) e^{T h_bos(000)} [ prod_i th3(T x_i^2/(2 beta V)) th3(2 pi^2 beta T x_i^2/V) prod_{n!=0}(1-e^{-Tw})^{-2}
    #                                + 1 * prod_{n!=0}(1+e^{-Tw})^{-2} ]
    #     Check integer multiplicities! Every state with (windings=0, odd photon number) cancels;
    #     every state with (windings=0, even photon number) has multiplicity (1+1)/2 = 1;
    #     every state with (windings != 0) pairs w with -w, so (2 + 0)/2 = 1!
    #     ALL MULTIPLICITIES ARE EXACT NONNEGATIVE INTEGERS, VACUUM MULTIPLICITY = 1!!
    #   - Twisted spatial sectors s_vec != (0,0,0):
    #       (1/2)[ 4 * Z_{0, s_vec}^{det} + 4 * Z_{1/2, s_vec}^{det} ]
    #     = 2 * e^{T h_bos(s_vec)} * [ prod(1 - e^{-Tw})^{-2} + prod(1 + e^{-Tw})^{-2} ]
    #     = 4 * e^{T h_bos(s_vec)} * (even-photon-number trace in twisted sector s_vec)!!
    #     ALL MULTIPLICITIES ARE EXACT NONNEGATIVE INTEGERS (multiples of 4, the 4 twisted ground states)!!
    #   - AND BY `val_axis1 / val_axis0 == 1`, THIS ENTIRE SUM OVER ALL 16 SECTORS IS EXACTLY 4-AXIS SYMMETRIC!!

    # Double-check 4-axis symmetry of the FULL 16-sector O(2) partition function on rect = (0.8, 1.0, 1.25, 1.5)!
    beta_test = mp.mpf("2.0")
    Z_O2_axes = []
    for axis in range(4):
        T = rect[axis]
        X = [rect[i] for i in range(4) if i != axis]
        V = mp.fprod(X)
        # Untwisted spatial sector (0,0,0):
        rotor = mp.fprod(
            theta3(T * x * x / (2 * beta_test * V)) * theta3(2 * mp.pi**2 * beta_test * T * x * x / V)
            for x in X
        )
        z000_0 = mp.exp(T * h_bos((0, 0, 0), X) + osc_bos_twist(T, X, (0, 0, 0), 0, cutoff=10)) * rotor
        z000_1 = mp.exp(T * h_bos((0, 0, 0), X) + osc_bos_twist(T, X, (0, 0, 0), 1, cutoff=10))  # 4 * (1/4) = 1
        tot = mp.mpf("0.5") * (z000_0 + z000_1)
        # Twisted spatial sectors s_vec != (0,0,0):
        for sig in product([0, 1], repeat=3):
            if sig == (0, 0, 0):
                continue
            hs = h_bos(sig, X)
            zs_0 = mp.exp(T * hs + osc_bos_twist(T, X, sig, 0, cutoff=10))
            zs_1 = mp.exp(T * hs + osc_bos_twist(T, X, sig, 1, cutoff=10))
            tot += 2 * (zs_0 + zs_1)
        Z_O2_axes.append(tot)
    o2_sym_err = max(Z_O2_axes) - min(Z_O2_axes)
    assert o2_sym_err < mp.mpf("1e-9"), f"O(2) 4-axis symmetry failed: {o2_sym_err}"

    # Compute O(2) benchmarks on cube at beta = 1/(2 pi) (self-dual) and beta = 2.0 (Coulomb phase)
    def eval_O2(beta):
        beta = mp.mpf(beta)
        h000 = h_bos((0, 0, 0), (1, 1, 1))
        h001 = h_bos((0, 0, 1), (1, 1, 1))
        h011 = h_bos((0, 1, 1), (1, 1, 1))
        h111 = h_bos((1, 1, 1), (1, 1, 1))

        def Z_cube(alpha, cutoff=14):
            alpha = mp.mpf(alpha)
            rotor = (theta3(alpha / (2 * beta)) * theta3(2 * mp.pi**2 * beta * alpha)) ** 3
            z0 = mp.exp(alpha * h000 + osc_bos_twist(alpha, (1, 1, 1), (0, 0, 0), 0, cutoff)) * rotor
            z1 = mp.exp(alpha * h000 + osc_bos_twist(alpha, (1, 1, 1), (0, 0, 0), 1, cutoff))
            tot = mp.mpf("0.5") * (z0 + z1)
            for mult, sig, hs in [
                (3, (0, 0, 1), h001),
                (3, (0, 1, 1), h011),
                (1, (1, 1, 1), h111),
            ]:
                tot += 2 * mult * (
                    mp.exp(alpha * hs + osc_bos_twist(alpha, (1, 1, 1), sig, 0, cutoff))
                    + mp.exp(alpha * hs + osc_bos_twist(alpha, (1, 1, 1), sig, 1, cutoff))
                )
            return tot

        Z1 = Z_cube(1, 14)
        Zh = Z_cube(mp.mpf("0.5"), 18)
        F_val = mp.log(Z1)
        d2_val = 15 * F_val
        P_val = Z1 / (Zh * Zh)
        # First excited energy * L:
        #   - C-even rotor: min(1/(2 beta), 2 pi^2 beta)
        #   - Twisted sector ground state: h000 - h001
        #   - 2-photon neutral state: 4 pi (1-photon state at 2 pi is PROJECTED OUT!)
        gap_L = min(1 / (2 * beta), 2 * mp.pi**2 * beta, h000 - h001, 4 * mp.pi)
        return {
            "beta": float(beta),
            "F": float(F_val),
            "d2": float(d2_val),
            "P_n": float(P_val),
            "c_L": float(h000),
            "Delta_inf": float(15 * h000 / 16),
            "gap_times_L": float(gap_L),
            "twisted_gap_h000_minus_h001": float(h000 - h001),
        }

    return {
        "sector_1000_axis_ratio": mp.nstr(ratio_1000, 16),
        "full_16sector_4axis_symmetry_err": mp.nstr(o2_sym_err, 6),
        "at_self_dual": eval_O2(1 / (2 * mp.pi)),
        "at_beta_2": eval_O2(2),
    }


def check_strong_coupling_su2_vs_u1():
    """Compare SU(2) character ratio c_1^{SU(2)}(b) = I_2(b)/I_1(b)
    with U(1) character ratio c_1^{U(1)}(beta) = I_1(beta)/I_0(beta).
    """
    c1_u1 = lambda b: mp.besseli(1, b) / mp.besseli(0, b)
    c1_su2 = lambda b: mp.besseli(2, b) / mp.besseli(1, b)

    beta_c_u1 = mp.mpf("1.011133")  # standard 4D U(1) Wilson Coulomb transition
    x_crit_u1 = c1_u1(beta_c_u1)
    # Solve c1_su2(b_match) == x_crit_u1
    b_match = mp.findroot(lambda b: c1_su2(b) - x_crit_u1, mp.mpf("2.1"))
    # Also find where 5 * c1(b) == 1 (WILSON_STRONG_EXTENSION.md path convergence wall)
    b_wall_su2 = mp.findroot(lambda b: 5 * c1_su2(b) - 1, mp.mpf("0.82"))
    b_wall_u1 = mp.findroot(lambda b: 5 * c1_u1(b) - 1, mp.mpf("0.41"))
    return {
        "U1_coulomb_transition_beta_c": float(beta_c_u1),
        "U1_c1_at_beta_c": float(x_crit_u1),
        "SU2_b_with_same_c1": float(b_match),
        "SU2_c1_at_0.81": float(c1_su2(mp.mpf("0.81"))),
        "SU2_5c1_eq_1_wall": float(b_wall_su2),
        "U1_5c1_eq_1_wall": float(b_wall_u1),
    }


def check_maxwell_plaquette_decay():
    """Check 4D lattice free U(1) Maxwell plaquette-plaquette correlation decay ~ r^{-4}
    and plaquette-energy (F^2) covariance decay ~ r^{-8}, beating Route D's r^{-25/4}!
    """
    # On 4D infinite lattice, G(x) = int_{[-pi,pi]^4} e^{i k.x} / (4 sum sin^2(k_mu/2)) d^4k/(2pi)^4
    # Asymptotically G(x) = 1 / (4 pi^2 |x|^2) + O(|x|^{-4})
    # Plaquette field F_{01}(x) = d_0 A_1 - d_1 A_0 has exact covariance:
    #   <F_{01}(x) F_{01}(0)> = (-d_0^2 - d_1^2) G(x) (in Feynman gauge!)
    # For separation x = (0, 0, r, 0) (transverse to the 01 plane):
    #   d_0^2 G(0,0,r,0) = -2 / (4 pi^2 r^4) -> <F_{01}(0,0,r,0) F_{01}(0)> = +1 / (pi^2 r^4)!!
    # Verify numerically on L=32^4 FFT!
    L = 32
    k = 2.0 * np.pi * np.fft.fftfreq(L)
    s = 4.0 * np.sin(k / 2.0) ** 2
    denom = s[:, None, None, None] + s[None, :, None, None] + s[None, None, :, None] + s[None, None, None, :]
    # <F_{01}(x) F_{01}(0)> in Fourier space: (s0 + s1) / denom (zero mode = 0)
    num = s[:, None, None, None] + s[None, :, None, None] + 0 * s[None, None, :, None] + 0 * s[None, None, None, :]
    with np.errstate(divide="ignore", invalid="ignore"):
        fk = np.where(denom > 0, num / denom, 0.0)
    corr_F = np.fft.ifftn(fk).real
    # For Gaussian F_{01}, Cov(F^2(x), F^2(0)) = 2 * <F(x) F(0)>^2!
    # And for threshold bits B_f = 1_{F_f^2 / 2 <= t} (for 1-component Gaussian N(0, sigma^2)):
    #   Cov(B_f, B_h) = (1/2) [ (t / sigma^2) ... ]^2 * rho^2 + O(rho^4), where rho = <F(x)F(0)>/<F(0)^2>!
    #   (Exact Hermite H_2 expansion: c_2^2 * rho^2 ~ r^{-8}!)
    var_F = float(corr_F[0, 0, 0, 0])  # exact value = 1/2 in 4D!
    rows = []
    for r in [2, 3, 4, 5, 6, 8, 10, 12]:
        c_r = float(corr_F[0, 0, r, 0])
        rho = c_r / var_F
        cov_F2 = 2.0 * c_r * c_r
        rows.append({
            "r": r,
            "corr_F": float(f"{c_r:.6e}"),
            "r4_times_corr_F": round((r**4) * c_r, 6),
            "cov_F2": float(f"{cov_F2:.6e}"),
            "r8_times_cov_F2": round((r**8) * cov_F2, 6),
            "route_d_bound_r_minus_25_4": float(f"{(1+r)**(-25/4):.6e}"),
            "ratio_cov_F2_to_route_d": float(f"{cov_F2 / ((1+r)**(-25/4)):.4e}"),
        })
    return {
        "var_F_01_L32": round(var_F, 8),
        "asymptotic_r4_corr_F_exact": round(1.0 / (np.pi**2), 6),
        "decay_table": rows,
    }


def main():
    out = {
        "staple_relaxation_4d_slice_glauber": check_4d_slice_glauber_gap(),
        "O2_nonabelian_coulomb_counterexample": check_O2_nonabelian_coulomb(),
        "strong_coupling_su2_vs_u1": check_strong_coupling_su2_vs_u1(),
        "maxwell_plaquette_decay_vs_route_d": check_maxwell_plaquette_decay(),
    }
    out_path = Path(
        "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/u1_and_staple_tests.json"
    )
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
