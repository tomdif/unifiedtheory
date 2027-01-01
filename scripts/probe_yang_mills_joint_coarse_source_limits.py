#!/usr/bin/env python3
"""Targeted normalized finite models for joint ordered-limit identities.

Actual SU2 last-noise formulas are checked by Haar quadrature. The latent
reflection-positive and finite-chain models are diagnostics, not the accepted
RG or a proof of infinite-dimensional compactness. No old artifacts are run.
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.special import iv

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'tmp/ym-joint-coarse-source-limits-diagnostic.json'
checks: list[dict] = []


def check(name: str, ok: bool, **data: object) -> None:
    checks.append({'name': name, 'pass': bool(ok), **data})
    if not ok:
        raise AssertionError((name, data))


def mv(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.sum(a * b[None, :], axis=1)


def mm(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.sum(a[:, :, None] * b[None, :, :], axis=1)


def haar_grid() -> tuple[np.ndarray, np.ndarray]:
    x, w = np.polynomial.legendre.leggauss(22)
    u = (x + 1) / 2
    angles = 2 * np.pi * np.arange(28) / 28
    uu, aa, bb = np.meshgrid(u, angles, angles, indexing='ij')
    v = np.stack((np.sqrt(uu)*np.cos(aa), np.sqrt(uu)*np.sin(aa),
                  np.sqrt(1-uu)*np.cos(bb), np.sqrt(1-uu)*np.sin(bb)), axis=-1)
    weights = np.broadcast_to(w[:, None, None]/(2*28*28), uu.shape)
    return v.reshape(-1, 4), weights.reshape(-1)


def bell(t: float, n: int) -> float:
    s = np.zeros((n+1, n+1), dtype=int)
    s[0, 0] = 1
    for i in range(1, n+1):
        for k in range(1, i+1):
            s[i, k] = k*s[i-1, k]+s[i-1, k-1]
    return float(sum(int(s[n, k])*t**k for k in range(n+1)))


def qbudget(t: float, n: int) -> list[float]:
    q = [1.0]
    for r in range(1, n+1):
        q.append(bell(t, r)+sum(math.comb(r, k)*bell(t, k)*q[r-k]
                                  for k in range(1, r+1)))
    return q


def noise_derivatives(v: np.ndarray, t: float) -> list[np.ndarray]:
    # Two actual SU2 centers +/-I, and repeated left derivative in color1.
    signs = np.array([1., -1.])
    x = v[:, 0, None]*signs
    y = v[:, 1, None]*signs
    n = np.exp(t*x)/(2*iv(1, t)/t)
    l1, l2, l3, l4 = -t*y, -t*x, t*y, t*x
    return [n, n*l1, n*(l2+l1*l1),
            n*(l3+3*l1*l2+l1**3),
            n*(l4+4*l1*l3+3*l2*l2+6*l1*l1*l2+l1**4)]


def su2_cases() -> None:
    v, w = haar_grid()
    pi = np.array([.37, .63])
    f = np.array([1.3+.4j, -.7+1.1j])
    a = math.sqrt(float(np.sum(pi*abs(f)**2)))
    last = None
    for t in (.2, .8, 2.0):
        ns = noise_derivatives(v, t)
        q = [mv(n, pi) for n in ns]
        numerator = [mv(n, pi*f) for n in ns]
        ys = [numerator[0]/q[0]]
        for r in range(1, 5):
            ys.append((numerator[r]-sum(math.comb(r, k)*q[k]*ys[r-k]
                                       for k in range(1, r+1)))/q[0])
        normerr = float(np.max(abs(np.sum(w[:, None]*ns[0], axis=0)-1)))
        check(f'su2_normalized_probability_t{t}', normerr < 2e-13,
              maximum_mass_error=normerr, marginal_min=float(np.min(q[0])))
        check(f'su2_strict_local_density_t{t}',
              np.min(q[0]) >= math.exp(-2*t) and np.max(q[0]) <= math.exp(2*t),
              lower_bound=math.exp(-2*t), upper_bound=math.exp(2*t))
        ratios = [float(np.max(abs(ns[r])/ns[0]))/bell(t, r) for r in range(1, 5)]
        check(f'su2_ordered_output_derivative_t{t}', max(ratios) <= 1+2e-14,
              ratios_to_touchard=ratios)
        yratios = [float(np.max(abs(ys[r])))/(a*math.exp(2*t)*qbudget(t, 4)[r])
                   for r in range(5)]
        y2 = float(np.sum(w*q[0]*abs(ys[0])**2))
        check(f'normalized_mixed_source_L2_and_smooth_budget_t{t}',
              y2 <= a*a+2e-13 and max(yratios) <= 1+2e-14,
              source_OS_norm_squared=a*a, mixed_L2_squared=y2,
              derivative_budget_ratios=yratios)
        if last is not None:
            s, nold = last
            l1 = np.sum(w[:, None]*abs(ns[0]-nold), axis=0)
            check(f'actual_noise_parameter_L1_{s}_{t}',
                  np.max(l1) <= 2*abs(t-s)+2e-13,
                  largest_L1=float(np.max(l1)), bound=2*abs(t-s))
        last = (t, ns[0])

    t0 = .9
    n0 = noise_derivatives(v, t0)[0]
    q0 = mv(n0, pi)
    y0 = mv(n0, pi*f)/q0
    errs = []
    for index in (5, 10, 20, 40):
        n = noise_derivatives(v, t0+1/index)[0]
        qn = mv(n, pi)
        yn = mv(n, pi*f)/qn
        varying = float(np.sum(w*qn*abs(yn-y0)**2))
        stronghaar = float(np.sum(w*abs(yn-y0)**2))
        pairing = np.sum(w*qn*np.conj(yn)*(v[:, 0] > 0))
        target = np.sum(w*q0*np.conj(y0)*(v[:, 0] > 0))
        errors = (float(np.max(abs(qn-q0))), math.sqrt(varying),
                  math.sqrt(stronghaar), float(abs(pairing-target)))
        errs.append(errors)
    check('varying_probability_strong_mixed_convergence',
          all(errs[i+1][k] < errs[i][k] for i in range(3) for k in range(4)),
          cases=errs, discontinuous_probe='indicator(Re v > 0)')


def finite_kernel(t: float, costs: np.ndarray) -> np.ndarray:
    a = np.exp(t*costs)
    return a/np.sum(a, axis=1)[:, None]


def finite_chain_cases() -> None:
    cost1 = np.array([[1., -.4, .1], [-.7, .8, .2]])
    cost2 = np.array([[.9, -.2], [-.8, .3], [.1, 1.]])
    pi0 = np.array([.41, .59])
    source = np.array([1.4-.2j, -.8+.5j])
    t0, s0 = .7, 1.1
    k0, l0 = finite_kernel(t0, cost1), finite_kernel(s0, cost2)
    joint0 = pi0[:, None, None]*k0[:, :, None]*l0[None, :, :]
    source_os2 = float(np.sum(pi0*abs(source)**2))
    qxy = np.sum(joint0, axis=0)
    nxy = np.sum(joint0*source[:, None, None], axis=0)
    yxy = nxy/qxy
    qx = np.sum(qxy, axis=1)
    yx = np.sum(nxy, axis=1)/qx
    qy = np.sum(qxy, axis=0)
    yy = np.sum(nxy, axis=0)/qy
    check('complete_normalized_tower_two_local_supports',
          np.max(abs(np.sum(qxy*yxy, axis=1)-qx*yx)) < 1e-15
          and np.max(abs(np.sum(qxy*yxy, axis=0)-qy*yy)) < 1e-15,
          joint_mass=float(np.sum(qxy)), full_source_OS_squared=source_os2)
    nxy_wrong = np.sum(joint0*source[:, None, None]**2, axis=0)/qxy
    check('complete_word_not_product_of_single_posteriors',
          np.max(abs(nxy_wrong-yxy*yxy)) > .01,
          discrepancy=float(np.max(abs(nxy_wrong-yxy*yxy))))
    check('normalized_tower_L2_contraction',
          np.sum(qx*abs(yx)**2) <= np.sum(qxy*abs(yxy)**2)+1e-14
          and np.sum(qxy*abs(yxy)**2) <= source_os2+1e-14,
          first=float(np.sum(qx*abs(yx)**2)), full=float(np.sum(qxy*abs(yxy)**2)))

    phi = np.array([.7, -1.2+.3j, .2])
    psi = np.array([1.1-.6j, -.5])
    mphi = mv(k0, phi)
    mpsi = mv(mm(k0, l0), psi)
    features = np.column_stack((np.ones(2), source, mphi, mpsi))
    gram = np.sum(pi0[:, None, None]*np.conj(features[:, :, None])
                  *features[:, None, :], axis=0)
    mixed = np.sum(qx*np.conj(yx)*phi)
    check('exact_fine_mixed_reflected_Gram',
          abs(mixed-gram[1, 2]) < 1e-14 and np.min(np.linalg.eigvalsh(gram)) > -1e-13,
          mixed_error=float(abs(mixed-gram[1, 2])),
          minimum_eigenvalue=float(np.min(np.linalg.eigvalsh(gram))))
    same_half = np.sum(qxy*np.conj(phi[:, None])*psi[None, :])
    check('cross_level_reflected_not_same_half_joint',
          abs(same_half-gram[2, 3]) > .01,
          distinction=float(abs(same_half-gram[2, 3])))
    # Add a physically independent extra probe direction, preserving all sources.
    enlarged = np.zeros((5, 5), dtype=complex)
    enlarged[:4, :4] = gram
    enlarged[4, 4] = .4
    check('joint_Gram_source_preservation_not_completeness',
          np.array_equal(enlarged[:2, :2], gram[:2, :2])
          and np.min(np.linalg.eigvalsh(enlarged)) > -1e-13,
          extra_orthogonal_coarse_norm_squared=.4)

    tvs = []
    for index in (4, 8, 16, 32):
        eps = 1/index
        pin = pi0+np.array([.05, -.05])*eps
        kn = finite_kernel(t0+eps, cost1)
        ln = finite_kernel(s0-.3*eps, cost2)
        jointn = pin[:, None, None]*kn[:, :, None]*ln[None, :, :]
        tv = float(np.sum(abs(jointn-joint0)))
        budget = float(np.sum(abs(pin-pi0))+2*eps+2*.3*eps)
        rn, r0 = mv(ln, psi), mv(l0, psi)
        qxn = np.sum(jointn, axis=(0, 2))
        nxn = np.sum(jointn*source[:, None, None], axis=(0, 2))
        pairn = np.sum(np.conj(nxn)*rn)
        pair0 = np.sum(qx*np.conj(yx)*r0)
        check(f'finite_chain_TV_and_parameter_pullback_{index}',
              tv <= budget+1e-14
              and np.max(abs(rn-r0)) <= 2*.3*eps*np.max(abs(psi))+1e-14,
              joint_L1=tv, telescoping_bound=budget,
              mixed_pullback_error=float(abs(pairn-pair0)))
        tvs.append(tv)
    check('finite_chain_TV_decreases', all(tvs[i+1] < tvs[i] for i in range(3)), values=tvs)

    # A measurable branch need not preserve weak convergence; this cannot be
    # repaired by pretending that the minimizing input map is continuous.
    branch = lambda x: float(x > 0)
    weak_output = branch(1/100000)
    limit_output = branch(0)
    check('weak_input_not_sufficient_for_branch_passage',
          weak_output-limit_output == 1,
          weak_input_distance=1e-5, output_difference=1.)
    # With true L1 convergence, every bounded measurable branch is controlled.
    p = np.array([.2, .5, .3]); pn = p+np.array([.01, -.02, .01])
    branch_value = np.array([0., 1., 0.])
    check('TV_input_controls_discontinuous_branch',
          abs(np.sum((pn-p)*branch_value)) <= np.sum(abs(pn-p)),
          difference=float(abs(np.sum((pn-p)*branch_value))), L1=float(np.sum(abs(pn-p))))


def ordered_and_consistency_cases() -> None:
    # A normalized finite-law oscillation requiring a common mesh refinement.
    base = np.array([.2, .3, .5]); direction = np.array([1., -1., 0.])
    def law(n: int, period: int) -> np.ndarray:
        return base+(.05*(-1)**n/(period+1)+.02/(n+1))*direction
    limits = []
    for period in (1, 2, 5, 9):
        rowlimit = base+.05/(period+1)*direction
        err = float(np.max(abs(law(200000, period)-rowlimit)))
        check(f'common_even_mesh_refines_period_{period}', err < 1.01e-7,
              error=err, mass=float(np.sum(rowlimit)))
        limits.append(float(np.max(abs(rowlimit-base))))
    check('second_volume_refinement_of_mesh_limits',
          all(limits[i+1] < limits[i] for i in range(3)), values=limits)
    n = 1000000
    fixed_period = 7
    iterated_inner = fixed_period/(n+fixed_period)
    diagonal = n/(n+n)
    check('mesh_volume_diagonal_is_not_iterated_limit',
          iterated_inner < 1e-5 and diagonal == .5,
          inner_fixed_period=iterated_inner, diagonal=diagonal,
          exact_iterated_limit=0., exact_diagonal_limit=.5)
    accepted = math.exp(-1.7)
    value = accepted+fixed_period/(n+fixed_period)+1/fixed_period
    check('refinement_preserves_already_convergent_source_block',
          abs(value-(accepted+1/fixed_period)) < 1e-5,
          accepted_final_source_value=accepted,
          fixed_period_mesh_limit=accepted+1/fixed_period)


def main() -> None:
    su2_cases()
    finite_chain_cases()
    ordered_and_consistency_cases()
    result = {
        'status': 'PASS', 'total_high_level_checks': len(checks),
        'checks': checks,
        'scope': 'Actual SU2 final-noise quadrature; finite normalized RP/Markov diagnostic models. No accepted RG implementation or numerical compactness proof.',
        'limit_order': 'One common accepted mesh refinement for every period, then accepted volume refinement. No diagonal substitution.',
        'continuum_mass_gap_proved': False,
        'coarse_probe_completeness_proved': False,
        'floating_point_scope': 'Assertions use unrounded values; hashes identify the saved successful artifact, not guaranteed cross-process bitwise identity.'
    }
    OUT.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'checks': len(checks), 'output': str(OUT)}))


if __name__ == '__main__':
    main()
