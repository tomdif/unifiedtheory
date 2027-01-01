#!/usr/bin/env python3
"""Targeted finite checks for SwarmForcedSourceDecay.

These check normalized algebra, a correlated original-word sign-grid model,
and schedule asymptotics. The finite sign grid is NOT SU(2) Haar and its
local channel is NOT substituted for the accepted RG kernel in the proof.
"""

from __future__ import annotations

import itertools
import json
import math
from pathlib import Path

import numpy as np


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "tmp/ym-forced-source-decay-diagnostic.json"
checks: list[dict] = []


def check(name: str, ok: bool, **data: object) -> None:
    checks.append({"name": name, "pass": bool(ok), **data})
    if not ok:
        raise AssertionError((name, data))


def states(n: int) -> np.ndarray:
    return np.asarray(list(itertools.product((-1.0, 1.0), repeat=n)))


def apply_channel(kernel: np.ndarray, features: np.ndarray) -> np.ndarray:
    """Fixed NumPy reductions, avoiding BLAS-dependent matmul summation order."""
    if features.ndim == 1:
        return np.sum(kernel * features[None, :], axis=1)
    return np.sum(kernel[:, :, None] * features[None, :, :], axis=1)


def cover_checks() -> None:
    # All admissible covers of two compulsory flags. The empty cover is absent.
    supports = ({0}, {1}, {0, 1})
    allowed = []
    for bits in itertools.product((False, True), repeat=3):
        chosen = [i for i, b in enumerate(bits) if b]
        union: set[int] = set()
        disjoint = True
        for i in chosen:
            disjoint &= not (union & supports[i])
            union |= supports[i]
        if disjoint and union == {0, 1}:
            allowed.append(chosen)
    check("exact_compulsory_covers", allowed == [[2], [0, 1]], covers=allowed)
    k, fx, fy = 0.02, 0.003, -0.004
    for sign in (-1.0, 1.0):
        for eps in (1e-5, 1e-8, 1e-11):
            weights = (k, sign * k, -sign * k * k + eps)
            gas = sum(math.prod(weights[i] for i in b) for b in allowed)
            mx = sum(
                fx * math.prod(weights[i] for i in b if i != 0)
                for b in allowed if 0 in b
            )
            my = sum(
                fy * math.prod(weights[i] for i in b if i != 1)
                for b in allowed if 1 in b
            )
            joint = fx * fy
            # Two positive-reference states: healthy and compulsory-flagged.
            # This is an algebra stress test, not an actual Wilson history.
            e = np.asarray((eps * eps, 1.0))
            g = np.asarray((1.0, gas))
            m = np.asarray((0.0, mx))
            z = np.sum(e * g)
            mu = e * g / z
            l = m / g
            one = np.sum(mu * l)
            two = np.sum(mu * l * l)
            err = max(abs(one - np.sum(e * m) / z),
                      abs(two - np.sum(e * m * m / g) / z))
            wrong_two = np.sum(e * m * m) / z
            check(
                f"signed_cover_{int(sign)}_{eps:g}",
                gas > 0 and abs(gas / eps - 1) < 2e-8
                and err < 1e-12 * max(1, two)
                and abs(two - wrong_two) > 0.9 * two
                and abs(mx * my / gas - joint) > abs(joint),
                gas=float(gas), punctured_sign=int(np.sign(mx / fx)),
                one_forced=float(one), two_forced=float(two),
                denominator_identity_error=float(err),
                full_joint=float(joint), product_numerator=float(mx * my / gas),
            )
    # Support price can be arbitrarily large while cancellation is finer still.
    priced = []
    for distance in (1.0, 8.0, 20.0):
        log_k = -distance - 8
        # weighted long activity ~exp(distance)*k^2; ratio Fk/eps diverges.
        log_eps = 5 * log_k
        priced.append({"distance": distance,
                       "log_weighted_joint_activity": distance + 2 * log_k,
                       "log_marked_ratio": 2 * log_k - log_eps})
    check("support_price_does_not_bound_signed_ratio",
          all(q["log_weighted_joint_activity"] < -10
              and q["log_marked_ratio"] > 20 for q in priced), samples=priced)


def correlated_channel(beta: float, attenuation: float) -> None:
    """8 fine signs, four reflected two-spin cells, independent local outputs.

    The fine exponent beta sum u_t u_(t+1)+4beta sum u_t is the original
    temporal bond plus four spatial plaquette pin WORD evaluated on central
    signs for one moving spatial link. Haar has been replaced by a sign grid.
    """
    u, y = states(8), states(4)
    energy = beta * (np.sum(u * np.roll(u, -1, axis=1), axis=1)
                     + 4 * np.sum(u, axis=1))
    mu = np.exp(energy - np.max(energy))
    mu /= np.sum(mu)
    means = attenuation * np.tanh(0.7 * (u[:, ::2] + u[:, 1::2]))
    kernel = np.prod((1 + means[:, None, :] * y[None, :, :]) / 2, axis=2)
    nu = np.sum(mu[:, None] * kernel, axis=0)
    normerr = max(float(np.max(abs(np.sum(kernel, axis=1) - 1))),
                  float(abs(np.sum(nu) - 1)))
    check(f"normalized_channel_{beta}_{attenuation}", normerr < 2e-15,
          normalization_error=normerr)

    # A complex base probe and its conjugated alternating reflected copies.
    base = 0.8 + (0.3 + 0.2j) * y
    event = y == -1
    marked = base * event
    copies = marked.copy()
    copies[:, 1::2] = np.conj(copies[:, 1::2])
    pulled = apply_channel(kernel, copies)
    total_coarse = np.sum(nu * np.prod(copies, axis=1))
    total_fine = np.sum(mu * np.prod(pulled, axis=1))
    point_error = np.max(abs(apply_channel(kernel, np.prod(copies, axis=1))
                             - np.prod(pulled, axis=1)))
    root = abs(total_coarse) ** 0.25
    bprob = float(np.sum(nu * event[:, 0]))
    bound = np.max(abs(base)) * bprob ** 0.25
    check(f"root_event_identity_{beta}_{attenuation}",
          point_error < 2e-15 and abs(total_fine - total_coarse) < 2e-15
          and root <= bound + 2e-15,
          factorization_error=float(point_error), root=float(root),
          event_probability=bprob, rare_root_bound=float(bound))

    # Fine source in cell0. Reflections reverse the two fine positions and
    # conjugate on odd cells; coarse test is in a different even cell2.
    o = 2.0 * (0.4 + u[:, 0] + 0.35j * u[:, 1])
    ocopies = []
    for cell in range(4):
        a, b = 2 * cell, 2 * cell + 1
        value = 2.0 * (0.4 + u[:, a] + 0.35j * u[:, b])
        if cell % 2:
            value = np.conj(2.0 * (0.4 + u[:, b] + 0.35j * u[:, a]))
        ocopies.append(value)
    aroot = abs(np.sum(mu * np.prod(np.stack(ocopies, axis=1), axis=1))) ** 0.25
    f = np.sum((mu * o)[:, None] * kernel, axis=0) / nu
    regular = 0.13 + 0.27 * y[:, 0] + 0.09j * y[:, 0]
    forced = f - regular
    g = marked[:, 2]
    lhs = np.sum(nu * forced * g)
    pulled_g = apply_channel(kernel, g)
    rhs = np.sum(mu * o * pulled_g) - np.sum(nu * regular * g)
    signal = np.sum(mu * o * pulled_g)
    mreg = float(np.max(abs(regular)))
    dual_bound = np.max(abs(base)) * (aroot * bprob ** 0.25 + mreg * bprob)
    check(f"single_forced_local_dual_{beta}_{attenuation}",
          abs(lhs - rhs) < 2e-14 and abs(lhs) <= dual_bound + 2e-14
          and abs(signal) <= aroot * bound + 2e-14,
          identity_error=float(abs(lhs - rhs)), actual_pairing=float(abs(lhs)),
          dual_bound=float(dual_bound), original_source_root=float(aroot))

    # Actual local conditional projection, obtained by duality, not |forced|.
    projected = np.zeros(len(y), dtype=complex)
    for sign in (-1, 1):
        mask = y[:, 2] == sign
        projected[mask] = np.sum(nu[mask] * forced[mask]) / np.sum(nu[mask])
    phase = np.zeros_like(projected)
    nz = abs(projected) > 0
    phase[nz] = np.conj(projected[nz]) / abs(projected[nz])
    abs_projected = float(np.sum(nu * abs(projected)))
    phase_pair = np.sum(nu * forced * phase)
    pk, q = 4 / 3, 7 / 6
    positive_part = np.maximum(abs(projected) - mreg, 0)
    moment = float(np.sum(nu * positive_part ** q) ** (1 / q))
    moment_bound = aroot * (pk / (pk - q)) ** (1 / q)
    rare_abs = float(np.sum(nu * event[:, 2] * abs(projected)))
    rare_bound = aroot * bprob ** 0.25 + mreg * bprob
    check(f"local_projection_absolute_duality_{beta}_{attenuation}",
          abs(phase_pair - abs_projected) < 2e-14
          and abs_projected <= aroot + mreg + 2e-14
          and rare_abs <= rare_bound + 2e-14
          and moment <= moment_bound + 2e-14,
          projected_L1=abs_projected, L1_bound=float(aroot + mreg),
          rare_projected_L1=rare_abs, rare_bound=float(rare_bound),
          projected_excess_Lq=moment, q=q, bound=float(moment_bound))

    # Conditional expectation of a product retains conditional covariance.
    a, b = u[:, 0], u[:, 7]
    fa = np.sum((mu * a)[:, None] * kernel, axis=0) / nu
    fb = np.sum((mu * b)[:, None] * kernel, axis=0) / nu
    fab = np.sum((mu * a * b)[:, None] * kernel, axis=0) / nu
    gap = float(np.max(abs(fab - fa * fb)))
    check(f"complete_joint_not_singleton_product_{beta}_{attenuation}",
          gap > 1e-6, max_difference=gap)


def dependence_and_schedule() -> None:
    tag = states(3)
    p = np.prod((1 + tag * np.asarray((0.3, 0.4, 0.7))) / 2, axis=1)
    e0, e1 = tag[:, 0] * tag[:, 1], tag[:, 1] * tag[:, 2]
    cov = np.sum(p * e0 * e1) - np.sum(p * e0) * np.sum(p * e1)
    check("distinct_edges_shared_site_fail_factorization", abs(cov) > 0.1,
          conditional_covariance=float(cov))
    rows = []
    for logs in (5., 10., 20., 40., 80.):
        # s=log(1/a), log(s)=logs, beta~s. Work in log ratios to avoid overflow.
        ratio = math.exp(0.2 * math.log(logs) ** 2 - logs)
        physical_log_ratio = 1 - ratio / 2  # d=1, ignoring positive column cost
        rows.append({"log_s": logs, "minus_log_w_over_s": ratio,
                     "log_a_inverse_sqrtw_over_s": physical_log_ratio})
    check("forced_allowance_loses_to_physical_source_power",
          all(rows[i+1]["minus_log_w_over_s"] < rows[i]["minus_log_w_over_s"]
              for i in range(len(rows)-1))
          and rows[-1]["log_a_inverse_sqrtw_over_s"] > 0.999999,
          samples=rows)
    gains = {str(k): math.exp(-80 * math.log(10) / k) for k in (16, 256, 4096)}
    check("rarity_exponent_has_fixed_period_scope",
          gains["16"] < gains["256"] < gains["4096"], probability_root=gains)


def main() -> None:
    cover_checks()
    for beta, attenuation in ((0.1, 0.35), (0.4, 0.65), (0.8, 0.9)):
        correlated_channel(beta, attenuation)
    dependence_and_schedule()
    report = {
        "scope": "finite algebra and original-word sign-grid diagnostics, not SU2 Haar/actual RG simulation",
        "checks": checks,
        "count": len(checks),
        "all_pass": all(c["pass"] for c in checks),
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"all_pass": report["all_pass"], "count": len(checks),
                      "diagnostic": str(OUT)}, indent=2))


if __name__ == "__main__":
    main()
