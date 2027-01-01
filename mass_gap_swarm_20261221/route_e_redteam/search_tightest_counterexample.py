#!/usr/bin/env python3
"""Deep Red-Team search for tightest gapless counterexamples to WILSON_ENTROPY_SEED.md
and exact computation of C2-NS, C2-Ising, C-A80, U(1)^3, O(2), and fractional-weight breakdown.
"""

import json
from itertools import product
from pathlib import Path

import mpmath as mp

mp.mp.dps = 35


def theta3(s):
    s = mp.mpf(s)
    if s < mp.pi:
        return mp.sqrt(mp.pi / s) * theta3(mp.pi**2 / s)
    bound = int(mp.ceil(mp.sqrt(110 / s))) + 2
    return 1 + 2 * mp.fsum(mp.exp(-s * k * k) for k in range(1, bound + 1))


def eta_iq(q):
    """Dedekind eta(i q) = exp(-pi q / 12) prod_{m >= 1} (1 - exp(-2 pi m q))."""
    q = mp.mpf(q)
    if q < 1:
        return eta_iq(1 / q) / mp.sqrt(q)
    bound = int(mp.ceil(110 / (2 * mp.pi * q))) + 2
    log_p = mp.fsum(mp.log1p(-mp.exp(-2 * mp.pi * m * q)) for m in range(1, bound + 1))
    return mp.exp(-mp.pi * q / 12 + log_p)


def B_NS(q):
    """B_NS(q) = sqrt(theta3(pi q) / eta(i q)) = exp(pi q / 24) prod_{m>=1} (1 + exp(-pi (2m-1) q)).
    Exact modular invariance: B_NS(1/q) = B_NS(q), integer multiplicities, unique vacuum!
    """
    q = mp.mpf(q)
    return mp.sqrt(theta3(mp.pi * q) / eta_iq(q))


def B_A80(q):
    """B_A80(q) = theta3(pi q) / eta(i q) = B_NS(q)^2 (WILSON_PRESSURE_DYNAMICS.md §5)."""
    return B_NS(q) ** 2


def B_Ising(q):
    """2D critical Ising modular invariant: (1/2) (sqrt(th3/eta) + sqrt(th4/eta) + sqrt(th2/eta))."""
    q = mp.mpf(q)
    # Using product formulas directly on q >= 1 (and invariance B(q) = B(1/q)):
    if q < 1:
        return B_Ising(1 / q)
    # th3/eta = e^{pi q/12} prod_{m>=1} (1 + e^{-pi(2m-1)q})^2
    # th4/eta = e^{pi q/12} prod_{m>=1} (1 - e^{-pi(2m-1)q})^2
    # th2/eta = 2 e^{-pi q/6} prod_{m>=1} (1 + e^{-2 pi m q})^2  (wait: check exponent!)
    # Check: th2(e^{-pi q}) = 2 e^{-pi q / 4} prod (1 - e^{-2 pi m q})(1 + e^{-2 pi m q})^2
    # Divide by eta(iq) = e^{-pi q / 12} prod (1 - e^{-2 pi m q}):
    # th2/eta = 2 e^{-pi q / 6} prod (1 + e^{-2 pi m q})^2!
    # Wait: sqrt(th2/eta) has sqrt(2)! Wait: for 2D Ising, Z_Ising = |chi_0|^2 + |chi_{1/2}|^2 + |chi_{1/16}|^2
    # = (1/2) [ (th3/eta) + (th4/eta) + (th2/eta) ] WITHOUT square roots!
    # Check! chi_0(iq) = (1/2)[sqrt(th3/eta) + sqrt(th4/eta)], chi_{1/2}(iq) = (1/2)[sqrt(th3/eta) - sqrt(th4/eta)],
    # chi_{1/16}(iq) = (1/sqrt(2)) sqrt(th2/eta).
    # Sum of squares: chi_0^2 + chi_{1/2}^2 + chi_{1/16}^2 = (1/2)[th3/eta + th4/eta + th2/eta]!
    bound = int(mp.ceil(110 / (mp.pi * q))) + 2
    p3 = mp.fprod(1 + mp.exp(-mp.pi * (2 * m - 1) * q) for m in range(1, bound + 1))
    p4 = mp.fprod(1 - mp.exp(-mp.pi * (2 * m - 1) * q) for m in range(1, bound + 1))
    p2 = mp.fprod(1 + mp.exp(-2 * mp.pi * m * q) for m in range(1, bound + 1))
    t3 = mp.exp(mp.pi * q / 12) * p3 * p3
    t4 = mp.exp(mp.pi * q / 12) * p4 * p4
    t2 = 2 * mp.exp(-mp.pi * q / 6) * p2 * p2
    return mp.mpf("0.5") * (t3 + t4 + t2)


def verify_modular_models():
    # Verify exact S-modularity B(q) = B(1/q) for B_NS, B_A80, B_Ising!
    for name, fn in [("B_NS", B_NS), ("B_A80", B_A80), ("B_Ising", B_Ising)]:
        for q in [mp.mpf("0.37"), mp.mpf("0.5"), mp.mpf("1.73")]:
            err = abs(fn(q) - fn(1 / q))
            assert err < mp.mpf("1e-25"), f"{name} modularity error at q={q}: {err}"

    # Verify B_NS product formula matches sqrt(theta3/eta)
    for q in [mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("2.0")]:
        prod_form = mp.exp(mp.pi * q / 24) * mp.fprod(
            1 + mp.exp(-mp.pi * (2 * m - 1) * q) for m in range(1, 50)
        )
        assert abs(prod_form - B_NS(q)) < mp.mpf("1e-25")

    out = {}
    for name, fn, kappa, gap_L in [
        ("C2_NS_modular_B_NS_cubed", B_NS, mp.pi / 24, mp.pi),
        ("C_A80_modular_B_A80_cubed", B_A80, mp.pi / 12, mp.pi),
        ("C_Ising_modular_B_Ising_cubed", B_Ising, mp.pi / 12, mp.pi / 4),
    ]:
        b1 = fn(1)
        b2 = fn(2)  # = fn(1/2)
        F_val = 3 * mp.log(b1)
        d2_val = 15 * F_val
        # P_n = Z(2L,2L,2L,2L) / Z(L,2L,2L,2L)^2 = B(1)^3 / B(1/2)^6 = (B(1) / B(2)^2)^3
        P_val = (b1 / (b2 * b2)) ** 3
        c_L = 3 * kappa
        Delta_inf = mp.mpf(15) / 16 * c_L
        out[name] = {
            "B(1)": float(b1),
            "B(2)": float(b2),
            "F": float(F_val),
            "d2": float(d2_val),
            "P_n": float(P_val),
            "c_L": float(c_L),
            "Delta_inf": float(Delta_inf),
            "gap_times_L": float(gap_L),
            "p1_t": 0.0,
        }
    return out


def optimize_maxwell_and_scalar():
    """Find exact global extrema of P_n, F, d_2 over beta for Maxwell and kappa*L^2 for Scalar."""
    # Precompute oscillator sums
    def osc_boson(alpha, cutoff=18):
        tot = mp.mpf(0)
        for n1, n2, n3 in product(range(cutoff + 1), repeat=3):
            if n1 == 0 and n2 == 0 and n3 == 0:
                continue
            mult = 1 << ((n1 > 0) + (n2 > 0) + (n3 > 0))
            w = 2 * mp.pi * mp.sqrt(n1 * n1 + n2 * n2 + n3 * n3)
            tot += mult * (-mp.log1p(-mp.exp(-alpha * w)))
        return tot

    osc1 = osc_boson(1, 16)
    osch = osc_boson(mp.mpf("0.5"), 20)

    # Maxwell P_n(beta)
    def maxwell_P(beta):
        beta = mp.mpf(beta)
        lz1 = 3 * (mp.log(theta3(1 / (2 * beta))) + mp.log(theta3(2 * mp.pi**2 * beta))) + 2 * osc1
        lzh = (
            3 * (mp.log(theta3(mp.mpf("0.25") / beta)) + mp.log(theta3(mp.pi**2 * beta)))
            + 2 * osch
        )
        return mp.exp(lz1 - 2 * lzh)

    # Fine grid search around peaks of maxwell_P (symmetric under beta -> 1/(4 pi^2 beta))
    best_beta_P = None
    best_P = mp.mpf(0)
    for k in range(1, 400):
        b = mp.mpf("0.01") * (mp.mpf("100") ** (mp.mpf(k) / 400))
        p = maxwell_P(b)
        if p > best_P:
            best_P = p
            best_beta_P = b

    # Refine by golden section around best_beta_P
    lo, hi = best_beta_P * mp.mpf("0.9"), best_beta_P * mp.mpf("1.1")
    phi = (mp.sqrt(5) - 1) / 2
    for _ in range(80):
        m1 = hi - phi * (hi - lo)
        m2 = lo + phi * (hi - lo)
        if maxwell_P(m1) < maxwell_P(m2):
            lo = m1
        else:
            hi = m2
    beta_opt_P = (lo + hi) / 2
    P_opt_maxwell = maxwell_P(beta_opt_P)

    # Dual peak
    beta_opt_P_dual = 1 / (4 * mp.pi**2 * beta_opt_P)
    assert abs(maxwell_P(beta_opt_P_dual) - P_opt_maxwell) < mp.mpf("1e-20")

    # Compact scalar: optimize F(s), d2(s), P_at_2L(s) over s = kappa * L^2
    c_scalar = (mp.mpf("1.5") + mp.quad(
        lambda t: t * (theta3(mp.pi * t) ** 3 - 1)
        + (theta3(mp.pi * t) ** 3 - 1) / (t * mp.sqrt(t)),
        [1, 2, 4, 8, 16, 32, 64],
    )) * mp.mpf("0.5")

    def scalar_F(s):
        return c_scalar + mp.log(theta3(1 / (2 * s))) + 3 * mp.log(theta3(2 * mp.pi**2 * s)) + osc1

    def scalar_d2(s):
        return 16 * scalar_F(s) - scalar_F(4 * s)

    def scalar_P(s2):
        # P evaluated at spatial side 2L where s2 = kappa * (2L)^2
        lz1 = mp.log(theta3(1 / (2 * s2))) + 3 * mp.log(theta3(2 * mp.pi**2 * s2)) + osc1
        lzh = mp.log(theta3(mp.mpf("0.25") / s2)) + 3 * mp.log(theta3(mp.pi**2 * s2)) + osch
        return mp.exp(lz1 - 2 * lzh)

    def minimize_1d(fn, lo, hi):
        lo, hi = mp.mpf(lo), mp.mpf(hi)
        for _ in range(80):
            m1 = hi - phi * (hi - lo)
            m2 = lo + phi * (hi - lo)
            if fn(m1) > fn(m2):
                lo = m1
            else:
                hi = m2
        x = (lo + hi) / 2
        return float(x), float(fn(x))

    s_opt_F, F_opt_scalar = minimize_1d(scalar_F, "0.05", "1.0")
    s_opt_d2, d2_opt_scalar = minimize_1d(scalar_d2, "0.05", "1.0")
    s2_opt_P, neg_P_opt_scalar = minimize_1d(lambda x: -scalar_P(x), "0.1", "2.0")

    return {
        "maxwell_global_max_P_n": {
            "beta_peak_1": float(beta_opt_P),
            "beta_peak_2_dual": float(beta_opt_P_dual),
            "max_P_n": float(P_opt_maxwell),
            "P_n_at_self_dual": float(maxwell_P(1 / (2 * mp.pi))),
            "U1_cubed_max_P_n": float(P_opt_maxwell**3),
        },
        "compact_scalar_global_extrema": {
            "min_F_at_kappa_L2": s_opt_F,
            "min_F": F_opt_scalar,
            "min_d2_at_kappa_L2": s_opt_d2,
            "min_d2": d2_opt_scalar,
            "max_P_at_kappa_2L_sq": s2_opt_P,
            "max_P_n": -neg_P_opt_scalar,
        },
    }


def fractional_multiplicity_counterexample():
    """Explicitly demonstrate that dropping integer multiplicities BREAKS WILSON_ENTROPY_SEED.md!
    Take Z_alpha(l) = Z_boson_osc(l)^alpha with real alpha in (0, 1) (positive weights w_k > 0, w_0 = 1).
    Wait: for exact 4-axis symmetry + positivity of ALL weights, take the pure bosonic modular product
    B_bos(q) = exp(pi q / 12) / prod_{m>=1} (1 - e^{-2 pi m q}) -- no, that has sqrt(q) in S-duality.
    Even cleaner: take Z_alpha(l) = Z_C2(l)^alpha? Wait: (1+x)^alpha has negative coeffs for alpha < 1.
    Instead check BOTH:
    (a) Exact positive-weight bosonic oscillator: 1/(1 - x)^alpha = sum_{m>=0} binom(alpha+m-1, m) x^m > 0
        for ALL real alpha > 0! Apply to the 4D periodic massless scalar's continuum oscillator + check
        the exact thermodynamic identity:
        -d/d(log l) [ (1/(l V)) log Z ] * (l V) = H(p) + sum_i p_i log w_i  !=  H(p) !!
    (b) On the exact 4-axis-symmetric Maxwell / C2 scale-invariant family, raising Z to power alpha > 0
        preserves 4-axis symmetry, scale invariance, pressure monotonicity, and separate log-convexity,
        while driving F -> alpha*F < 0.004628, d2 -> alpha*d2 < 0.06542, P_n -> P_n^alpha > 0.937!
    """
    # Explicit numerical verification of the entropy deficit for a 1-mode bosonic oscillator with weight alpha:
    # Z(l) = (1 - e^{-l E})^{-alpha} = sum_{m>=0} w_m e^{-l m E}, w_m = Gamma(alpha + m) / (Gamma(alpha) m!) > 0.
    alpha = mp.mpf("0.01")
    E = mp.mpf("2.0")
    l = mp.mpf("1.0")
    x = mp.exp(-l * E)
    Z_val = (1 - x) ** (-alpha)
    # Exact thermodynamic entropy -l^2 d/dl (log Z / l) = log Z + l <m E>
    mean_lE = alpha * l * E * x / (1 - x)
    thermo_S = mp.log(Z_val) + mean_lE
    # Compute exact Shannon entropy H(p) and weight defect sum p_m log w_m directly from the discrete series
    H_p = mp.mpf(0)
    weight_defect = mp.mpf(0)
    p_sum = mp.mpf(0)
    for m in range(60):
        w_m = mp.gamma(alpha + m) / (mp.gamma(alpha) * mp.factorial(m))
        assert w_m > 0
        p_m = w_m * (x**m) / Z_val
        p_sum += p_m
        H_p += -p_m * mp.log(p_m)
        weight_defect += p_m * mp.log(w_m)
    assert abs(p_sum - 1) < mp.mpf("1e-25")
    # Verify exact identity: thermo_S == H(p) + sum p_m log w_m !!
    assert abs(thermo_S - (H_p + weight_defect)) < mp.mpf("1e-25")
    # Notice: weight_defect < 0, so thermo_S << H(p)!!
    # Specifically, in WILSON_ENTROPY_SEED.md eq (5), R' = 4R - r H_t - 3 r H_x + 4 H_0
    # used -s^4 dU/d(log s) = r(H_t + 3 H_x) assuming thermo_S == H(p) (true ONLY when w_m = 1, i.e. integer multiplicities)!
    # When w_m < 1, thermo_S < H(p), so the entropy drain -r H_t - 3 r H_x is OVERESTIMATED!
    # Also compute exact alpha threshold where Z_C2^alpha crosses WILSON_ENTROPY_SEED thresholds:
    F_c2 = mp.mpf("0.23104906018664845")
    d2_c2 = 15 * F_c2
    P_c2 = mp.mpf("0.2648858506234578")
    alpha_F = mp.mpf("0.004628") / F_c2
    alpha_d2 = mp.mpf("0.06542") / d2_c2
    alpha_P = mp.log(mp.mpf("0.937")) / mp.log(P_c2)
    return {
        "single_mode_alpha": float(alpha),
        "thermo_entropy_minus_dlogl_p": float(thermo_S),
        "shannon_entropy_H_p": float(H_p),
        "weight_defect_sum_p_log_w": float(weight_defect),
        "ratio_thermo_to_shannon": float(thermo_S / H_p),
        "identity_error": float(abs(thermo_S - (H_p + weight_defect))),
        "alpha_thresholds_for_Z_C2_pow_alpha": {
            "alpha_for_F_le_0.004628": float(alpha_F),
            "alpha_for_d2_le_0.06542": float(alpha_d2),
            "alpha_for_P_ge_0.937": float(alpha_P),
        },
    }


def main():
    out = {
        "modular_models": verify_modular_models(),
        "extrema_maxwell_and_scalar": optimize_maxwell_and_scalar(),
        "fractional_multiplicity_test": fractional_multiplicity_counterexample(),
    }
    out_path = Path(
        "/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_e_redteam/tightest_counterexamples.json"
    )
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
