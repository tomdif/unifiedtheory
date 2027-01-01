#!/usr/bin/env python3
"""Finite normalized OS models and actual SU2-output-score quadrature.

The stationary finite sign/word grids are models, not SU2 Haar Wilson paths
or an implementation of the accepted RG. The SU2 noise and Lie derivatives
are the actual final-noise formulas. Assertions use unrounded values.
"""

from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.special import iv


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "tmp/ym-forced-physical-defect-diagnostic.json"
checks: list[dict] = []


def check(name: str, ok: bool, **data: object) -> None:
    checks.append({"name": name, "pass": bool(ok), **data})
    if not ok:
        raise AssertionError((name, data))


def mv(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.sum(a * b[None, :], axis=1)


def mm(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.sum(a[:, :, None] * b[None, :, :], axis=1)


def haar_grid() -> tuple[np.ndarray, np.ndarray]:
    # Haar S3 Hopf coordinates: u uniform[0,1], two independent uniform angles.
    z, w = np.polynomial.legendre.leggauss(20)
    u = (z + 1) / 2
    angles = 2 * math.pi * np.arange(24) / 24
    uu, aa, bb = np.meshgrid(u, angles, angles, indexing="ij")
    q = np.stack((np.sqrt(uu) * np.cos(aa), np.sqrt(uu) * np.sin(aa),
                  np.sqrt(1-uu) * np.cos(bb), np.sqrt(1-uu) * np.sin(bb)), axis=-1)
    weights = np.broadcast_to(w[:, None, None] / (2 * 24 * 24), uu.shape)
    return q.reshape(-1, 4), weights.reshape(-1)


def noise(v: np.ndarray, centers: np.ndarray, t: float) -> tuple[np.ndarray, np.ndarray]:
    dot = np.sum(v[:, None, :] * centers[None, :, :], axis=2)
    n = np.exp(t * dot) / (2 * iv(1, t) / t)
    # For left unit-quaternion derivatives, score=-t Im(v center^-1).
    rel_im = (-v[:, None, 0, None] * centers[None, :, 1:]
              + centers[None, :, 0, None] * v[:, None, 1:]
              - np.cross(v[:, None, 1:], centers[None, :, 1:]))
    return n, -t * rel_im


def rotate_left(v: np.ndarray, color: int, step: float) -> np.ndarray:
    axis = np.eye(3)[color]
    ev = np.column_stack((-v[:, color+1],
                          v[:, 0, None] * axis + np.cross(axis, v[:, 1:])))
    return math.cos(step) * v + math.sin(step) * ev


def word_chain(beta: float, centers: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    # Original temporal dot + four spatial pins, restricted to three group values.
    weight = np.exp(-2 * beta * (1-centers[:, 0]))
    gram = np.sum(centers[:, None, :] * centers[None, :, :], axis=2)
    kernel = weight[:, None] * np.exp(beta * gram) * weight[None, :]
    ev, vec = np.linalg.eigh(kernel)
    h = vec[:, -1]
    if np.sum(h) < 0:
        h = -h
    pi = h*h
    transition = kernel * h[None, :] / (ev[-1] * h[:, None])
    err = max(np.max(abs(np.sum(transition, axis=1)-1)),
              np.max(abs(pi[:, None] * transition
                         - pi[None, :] * transition.T)))
    check(f"actual_word_grid_perron_{beta}",
          np.min(ev) > 0 and np.min(h) > 0 and err < 2e-14,
          normalization_reversibility_error=float(err), minimum_eigenvalue=float(np.min(ev)))
    return pi, transition


def model_case(beta: float, t: float, word: bool, v: np.ndarray, weights: np.ndarray,
               centers: np.ndarray, pi: np.ndarray, p: np.ndarray) -> None:
    tag = f"beta{beta}_noise{t}_{'word' if word else 'single'}"
    f = np.asarray((3+1.2j, -4+0.3j, 2-1.5j))
    h = np.asarray((0.5+2j, 1.4-1j, -0.8+0.2j))
    if word:
        # COMPLETE source F=f(X1)h(X2), not a product of separate posteriors.
        psi = mv(p, f * mv(p, h))
        pl = mm(p, p)
        wrong = mv(p, f) * mv(pl, h)
        check(f"joint_word_not_singleton_product_{tag}",
              np.max(abs(psi-wrong)) > 1e-3,
              max_difference=float(np.max(abs(psi-wrong))))
    else:
        psi = mv(p, f)
        pl = p
    a2 = float(np.sum(pi * abs(psi)**2))
    n, score = noise(v, centers, t)
    q = np.sum(n * pi[None, :], axis=1)
    physical_mean = mv(pl, psi)
    numerator = np.sum(n * (pi * physical_mean)[None, :], axis=1)
    y = numerator / q
    ell = np.sum(n[:, :, None] * pi[None, :, None] * score, axis=1) / q[:, None]
    z = np.sum(n[:, :, None] * (pi*physical_mean)[None, :, None] * score,
               axis=1) / q[:, None]
    dy = z - y[:, None] * ell
    law = weights * q
    mass_error = abs(np.sum(law)-1)
    noise_error = np.max(abs(np.sum(weights[:, None] * n, axis=0)-1))
    score_max = np.max(np.sqrt(np.sum(score*score, axis=2)))
    check(f"su2_noise_and_actual_marginal_{tag}",
          mass_error < 3e-13 and noise_error < 3e-13 and score_max <= t+2e-14
          and np.min(q) >= math.exp(-2*t) and np.max(q) <= math.exp(2*t),
          noise_mass_error=float(noise_error), marginal_mass_error=float(mass_error),
          maximum_score_norm=float(score_max), actual_t=t)
    y2 = float(np.sum(law * abs(y)**2))
    z2 = float(np.sum(law * np.sum(abs(z)**2, axis=1)))
    energy = float(np.sum(law * np.sum(abs(dy)**2, axis=1)))
    check(f"physical_L2_and_score_energy_{tag}",
          y2 <= a2+3e-12 and z2 <= t*t*a2+3e-12
          and energy <= 4*t*t*a2+3e-12,
          source_OS_norm_squared=a2, mixed_density_L2_squared=y2,
          score_source_L2_squared=z2, score_source_bound=t*t*a2,
          weighted_gradient_energy=energy, gradient_bound=4*t*t*a2)

    # Differentiate the full normalized conditional ratio, including q.
    pick = np.arange(7, len(v), 379)
    finite_errors = []
    step = 1e-5
    for color in range(3):
        values = []
        for sign in (-1, 1):
            nn, _ = noise(rotate_left(v[pick], color, sign*step), centers, t)
            qq = np.sum(nn*pi[None, :], axis=1)
            values.append(np.sum(nn*(pi*physical_mean)[None, :], axis=1)/qq)
        finite_errors.append(np.max(abs((values[1]-values[0])/(2*step)-dy[pick, color])))
    check(f"full_conditional_score_derivative_{tag}",
          max(finite_errors) < 3e-8, maximum_finite_difference_error=float(max(finite_errors)))

    # True physical map g -> P^L integral n_k g, with actual Perron boundary pi.
    def physical(g: np.ndarray) -> np.ndarray:
        conditional = np.sum(weights[:, None] * n * g[:, None], axis=0)
        return mv(pl, conditional)

    def error(g: np.ndarray) -> float:
        return float(np.sum(pi * abs(psi-physical(g))**2))

    g = 0.8 + 0.3*v[:, 0] + 0.2j*v[:, 1]
    r = 1.3
    threshold = float(np.quantile(abs(y), 0.6))
    bad = abs(y) > threshold
    delta = float(np.sum(law * bad))
    gg = g * (~bad)
    e0, e1 = error(g), error(gg)
    source_cross = np.sum(law*np.conj(y)*g)
    cross_direct = np.sum(pi*np.conj(psi)*physical(g))
    bound_event = 2*math.sqrt(a2)*r*math.sqrt(delta)+2*r*r*delta
    bound_tail = 2*a2*r/threshold+2*a2*r*r/(threshold*threshold)
    check(f"complete_physical_tail_error_{tag}",
          0.01 < delta < 0.99 and abs(source_cross-cross_direct) < 3e-12
          and abs(e1-e0) <= bound_event+3e-12
          and abs(e1-e0) <= bound_tail+3e-12
          and delta <= a2/(threshold*threshold)+3e-12,
          posterior_tail_probability=delta, threshold=threshold,
          physical_error_before=e0, physical_error_after=e1,
          actual_error_change=abs(e1-e0), event_bound=bound_event, tail_bound=bound_tail,
          mixed_identity_error=float(abs(source_cross-cross_direct)))

    # Finite constrained family closed under the prescribed tail truncation.
    candidates = [np.zeros(len(v), dtype=complex)]
    for phase in (1, -1, 1j, -1j):
        candidates.extend((phase*g, phase*(0.4+0.6*v[:, 2])))
    good = [candidate*(~bad) for candidate in candidates]
    full_min = min(error(candidate) for candidate in candidates+good)
    good_min = min(error(candidate) for candidate in good)
    check(f"bounded_probe_optimization_{tag}",
          -3e-12 <= good_min-full_min <= bound_tail+3e-12,
          full_family_infimum=full_min, truncated_family_infimum=good_min,
          difference=good_min-full_min, upper_bound=bound_tail)

    # Constant + fundamental quaternion coefficients: Haar Casimir band Lambda=3.
    mean = np.sum(weights*y)
    coefficients = 4*np.sum(weights[:, None]*v*y[:, None], axis=0)
    projected = mean + np.sum(v*coefficients[None, :], axis=1)
    residual = y-projected
    orth_error = max(abs(np.sum(weights*residual)),
                     np.max(abs(np.sum(weights[:, None]*v*residual[:, None], axis=0))))
    haar_energy = float(np.sum(weights*np.sum(abs(dy)**2, axis=1)))
    haar_tail = float(np.sum(weights*abs(residual)**2))
    weighted_tail = float(np.sum(law*abs(residual)**2))
    final_bound = 4*t*t*math.exp(4*t)*a2/3
    check(f"haar_casimir_band_normalization_{tag}",
          orth_error < 3e-12 and haar_tail <= haar_energy/3+3e-12
          and weighted_tail <= final_bound+3e-12,
          band_eigenvalue=3, orthogonality_error=float(orth_error),
          haar_tail_squared=haar_tail, haar_dirichlet_energy=haar_energy,
          actual_weighted_tail_squared=weighted_tail, comparison_bound=final_bound)


def scale_and_visibility_checks() -> None:
    samples = []
    for a in (0.2, 0.05, 0.01):
        aa, c, r, eta = 2.3, 1.4, 3.0, 0.7
        radius = c*a**(-r)
        threshold = aa*a**(-(r+eta))
        direct = 2*aa*aa*radius/threshold+2*aa*aa*radius*radius/threshold**2
        scaled = 2*aa*c*a**eta+2*c*c*a**(2*eta)
        samples.append({"a":a,"direct":direct,"mesh_bound":scaled})
    check("physical_probe_power_tail_ledger",
          all(abs(x['direct']-x['mesh_bound']) < 2e-14 for x in samples), samples=samples)
    # Vacuum-preserving two-state observer: upper row control is not an inverse bound.
    samples = []
    for eps in (1e-2, 1e-5, 1e-8):
        y_norm = math.sqrt(eps)
        gram = eps
        radius = 2.0
        error = (1-radius*y_norm)**2
        samples.append({"epsilon":eps,"mixed_density_norm":y_norm,
                        "coarse_Gram":gram,"exact_Schur_capture":y_norm*y_norm/gram,
                        "fixed_probe_budget_error":error})
    check("small_mixed_rows_do_not_control_inverse_Gram",
          all(abs(x['exact_Schur_capture']-1)<2e-15 for x in samples)
          and samples[-1]['fixed_probe_budget_error']>0.999,
          scope="finite observation model, not an actual Yang-Mills obstruction", samples=samples)


def main() -> None:
    v, weights = haar_grid()
    check("unit_quaternion_haar_grid", np.max(abs(np.sum(v*v, axis=1)-1)) < 2e-15
          and abs(np.sum(weights)-1)<2e-15,
          quadrature_points=len(v), fundamental_Casimir=3)
    centers = np.asarray(((1.,0.,0.,0.),
                          (math.cos(0.9),math.sin(0.9),0.,0.),
                          (math.cos(1.2),0.,math.sin(1.2),0.)))
    for beta, word in ((0.3, False), (0.8, True)):
        pi, p = word_chain(beta, centers)
        for t in (0.5,1.5,4.0):
            model_case(beta,t,word,v,weights,centers,pi,p)
    scale_and_visibility_checks()
    report={"scope":"finite reflection-positive Perron models and SU2 noise quadrature; not accepted RG simulation",
            "floating_point_scope":"Assertions unrounded; cross-process byte identity is not claimed",
            "checks":checks,"count":len(checks),"all_pass":all(q['pass'] for q in checks)}
    OUT.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({"all_pass":report['all_pass'],"count":len(checks),"diagnostic":str(OUT)},indent=2))


if __name__=='__main__':
    main()
