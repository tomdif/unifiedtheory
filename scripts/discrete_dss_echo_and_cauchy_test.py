#!/usr/bin/env python3
"""Discrete gravity regulator experiments (Attack 5B):

1. Exact GR5/GR6 DSS echo train & nu-recovery floor under a 4D causal-set cutoff rho:
   Uses the exact GR5.pdf p. 2 scaling law (nu = 4 / (2 - kappa_*), j_c = (nu - 1)/(nu - 2),
   echo curvature amplification exp(4 P), remaining proper-time shrinkage exp(-(2-kappa_*) P))
   and GR6.pdf critical Bondi delay law (phi_b ~ kappa_C^{-1} log(1/(C - b))) to compute:
   - Finite maximum resolvable echo count n_max(rho) at Planck/causal-set cutoff tau_min = rho^{-1/4};
   - Finite-cutoff log-slope nu_hat estimation error (with Poisson timing jitter at scale tau_min);
   - Saturation of Bondi delay and curvature peak at b = C - delta when delta < exp(-kappa_C phi_max).

2. Exact CausalSmoothSelection.lean discrete filter (budget, lo, hi, capOK, jumpOK, permits)
   tested on finite causal orders crossing a Cauchy-horizon gluing seam:
   - Compares smooth Lorentzian-ball continuations vs. non-smooth Cauchy-horizon glued branches
     (which inject a one-sided past-set jump across the seam) at exact integer scales N.
   - Measures the exact sharp threshold where the jumpOK predicate breaks classical
     non-unique Cauchy-horizon branching!
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import numpy as np


# ---------------------------------------------------------------------------
# Exact integer predicates from UnifiedTheory/Audit/CausalSmoothSelection.lean
# ---------------------------------------------------------------------------

def budget(n: int) -> int:
    # def budget (n : Nat) : Nat := 1 + Nat.log 2 (8192 * (n + 1)^4)
    val = 8192 * (n + 1) ** 4
    return 1 + (val.bit_length() - 1)


def lo(k: int, L: int) -> int:
    if k <= L:
        return 0
    return max(0, k + L - (math.isqrt(4 * k * L) + 1))


def hi(k: int, L: int) -> int:
    return k + L + math.isqrt(4 * k * L) + 1


def cap_ok(n: int, k: int) -> bool:
    # Lean Nat subtraction: (2*k - n)^2 <= 2*n*budget(n)
    diff = max(0, 2 * k - n)
    return diff * diff <= 2 * n * budget(n)


def jump_ok(n: int, m: int, a: int, b: int, d: int) -> bool:
    L = budget(n)
    return lo(a, L) * lo(b, L) <= 4 * m * hi(d, L)


# ---------------------------------------------------------------------------
# Experiment 1: Finite DSS echo cascade & nu-recovery under causal-set cutoff
# ---------------------------------------------------------------------------

def run_dss_echo_cutoff_experiment() -> dict:
    P = 3.44  # Choptuik-scale echoing period Delta ~ 3.44
    tau0 = 1.0
    K0 = 1.0
    kappa_values = [0.25, 0.5, 1.0, 1.5]
    rho_values = [1e4, 1e8, 1e12, 1e16, 1e24]  # 4D causal-set density rho -> tau_min = rho^{-1/4}

    rng = np.random.default_rng(5001)
    rows = []
    for kappa_star in kappa_values:
        nu_exact = 4.0 / (2.0 - kappa_star)
        j_c = (nu_exact - 1.0) / (nu_exact - 2.0)
        step = (2.0 - kappa_star) * P

        for rho in rho_values:
            tau_min = rho ** (-0.25)
            # Exact Lean ceiling: n <= log(tau0 / tau_min) / ((2 - kappa_*) P)
            n_max_exact = int(math.floor(math.log(tau0 / tau_min) / step))
            if n_max_exact < 1:
                rows.append({
                    "kappa_star": kappa_star,
                    "nu_exact": nu_exact,
                    "j_c": j_c,
                    "rho": rho,
                    "tau_min": tau_min,
                    "n_max_echoes": n_max_exact,
                    "max_resolvable_logK": 0.0,
                    "nu_hat_mean": None,
                    "nu_hat_abs_err": None,
                })
                continue

            ns = np.arange(0, n_max_exact + 1, dtype=float)
            taus = tau0 * np.exp(-ns * step)
            Ks = K0 * np.exp(ns * 4.0 * P)
            # Verify exact invariant K_n * tau_n^nu == K0 * tau0^nu
            inv_err = float(np.max(np.abs(Ks * (taus ** nu_exact) - K0 * (tau0 ** nu_exact))))

            # Monte Carlo Poisson causal-set arrival jitter ~ Uniform(-0.5 tau_min, +0.5 tau_min)
            # Estimate nu from linear regression of log K_n vs -log(tau_n_obs)
            nu_hats = []
            for _ in range(200):
                jitter = rng.uniform(-0.5 * tau_min, 0.5 * tau_min, size=taus.shape)
                tau_obs = np.maximum(0.1 * tau_min, taus + jitter)
                x = -np.log(tau_obs)
                y = np.log(Ks)
                slope = np.cov(x, y, ddof=0)[0, 1] / np.var(x)
                nu_hats.append(float(slope))
            nu_mean = float(np.mean(nu_hats))
            rows.append({
                "kappa_star": kappa_star,
                "nu_exact": nu_exact,
                "j_c": j_c,
                "rho": rho,
                "tau_min": tau_min,
                "n_max_echoes": n_max_exact,
                "max_resolvable_logK": float(np.log(Ks[-1])),
                "invariant_max_err": inv_err,
                "nu_hat_mean": nu_mean,
                "nu_hat_abs_err": abs(nu_mean - nu_exact),
            })

    # GR6 Bondi delay cutoff table: when |C - b| saturates at discrete resolution tau_min
    kappa_C = 0.25  # Subextremal Kerr surface gravity
    delay_caps = [
        {
            "rho": rho,
            "tau_min": rho ** (-0.25),
            "phi_max_bondi": math.log(1.0 / (rho ** (-0.25))) / kappa_C,
        }
        for rho in rho_values
    ]
    return {
        "echo_period_P": P,
        "dss_cutoff_table": rows,
        "gr6_bondi_delay_caps": delay_caps,
    }


# ---------------------------------------------------------------------------
# Experiment 2: CausalSmoothSelection filter across a Cauchy-horizon gluing seam
# ---------------------------------------------------------------------------

def run_cauchy_seam_selection_experiment() -> dict:
    """Test CausalSmoothSelection.lean's exact (capOK, jumpOK) predicates on finite
    causal past-sets crossing a Cauchy-horizon gluing seam.

    Model:
      - Total existing causal set has size n, past set P has size k = n // 2 (passes capOK!).
      - A smooth continuation has balanced forward-cone overlap d ~ alpha * m (alpha > 0)
        between probes x < y in P with blocks a, b ~ beta * m.
      - A non-smooth Cauchy-horizon gluing seam introduces a one-sided causal shadow
        (forward loss d = 0 or d = epsilon * m) while two macro-blocks a, b straddle
        the seam (generalizing `crossing_rejected` at n = 8196, m = 4096, a = b = 2048, d = 0).
    """
    # Exact reproduction of Lean's `CausalSmoothSelection.crossing_rejected`
    lean_witness = {
        "n": 8196,
        "k": 4098,
        "m": 4096,
        "a": 2048,
        "b": 2048,
        "d": 0,
        "budget": budget(8196),
        "cap_ok": cap_ok(8196, 4098),
        "jump_ok": jump_ok(8196, 4096, 2048, 2048, 0),
    }
    assert lean_witness["cap_ok"] is True and lean_witness["jump_ok"] is False

    # Scan across causal-set sizes n to find the exact minimum non-smooth seam block
    # fraction f_crit = a / m (with b = a, d = 0) rejected by jumpOK, and minimum
    # smooth forward-overlap fraction d_min / m required to survive!
    seam_scan = []
    for n in [256, 1024, 4096, 8196, 32768, 131072, 1048576]:
        k = n // 2
        m = k - 2
        L = budget(n)
        # Binary search minimum symmetric jump block size a_crit rejected at d = 0
        lo_a, hi_a = 1, m // 2
        rejected_any = not jump_ok(n, m, hi_a, hi_a, 0)
        if rejected_any:
            while lo_a < hi_a:
                mid = (lo_a + hi_a) // 2
                if not jump_ok(n, m, mid, mid, 0):
                    hi_a = mid
                else:
                    lo_a = mid + 1
            a_crit = lo_a
            f_crit = a_crit / m
        else:
            a_crit = None
            f_crit = None

        # Also check smooth continuation (a = b = m//4, d = m//16) vs glued seam (d = 0)
        a_macro = m // 4
        smooth_ok = jump_ok(n, m, a_macro, a_macro, max(1, m // 16))
        seam_d0_ok = jump_ok(n, m, a_macro, a_macro, 0)

        seam_scan.append({
            "n": n,
            "k": k,
            "m": m,
            "budget_L": L,
            "cap_ok": cap_ok(n, k),
            "smooth_d_m_over_16_permitted": smooth_ok,
            "cauchy_seam_d0_permitted": seam_d0_ok,
            "min_rejected_seam_block_a": a_crit,
            "min_rejected_block_fraction": f_crit,
            "ratio_a_crit_to_sqrt_mL": (
                None if a_crit is None else a_crit / math.sqrt(m * L)
            ),
        })

    return {
        "lean_crossing_rejected_check": lean_witness,
        "cauchy_seam_threshold_scan": seam_scan,
    }


def main() -> None:
    out = {
        "dss_echo_cutoff": run_dss_echo_cutoff_experiment(),
        "cauchy_seam_selection": run_cauchy_seam_selection_experiment(),
    }
    out_path = Path("/Users/thomasdifiore/unifiedtheory/data/discrete_dss_echo_and_cauchy_test.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
