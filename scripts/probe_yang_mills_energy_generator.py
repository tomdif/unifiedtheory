#!/usr/bin/env python3
"""Exact energy-generator identities and a finite polynomial-closure obstruction.

Geometry checks use four-dimensional periodic SU(2) fields. Radial quadrature
is a one-plaquette comparison only. The reversible-chain control is not Yang--Mills.
No probability estimate or physical spectral gap is inferred from these checks.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss

from probe_yang_mills_covariant_noise import adjoint, face_value, geometry
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_nonflat_hessian import jet, mul, inv

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ONE = np.array([1., 0., 0., 0.])


def gradients(field, faces):
    values = field[faces]
    a, b, c = values[:, 0], values[:, 1], values[:, 2]
    hol = face_value(values)
    rotations = np.stack([np.broadcast_to(np.eye(3), (len(faces), 3, 3)),
                          adjoint(a), -adjoint(qmul(qmul(a, b), qinv(c))),
                          -adjoint(hol)], axis=1)
    grad = np.einsum('fi,feij->fej', hol[:, 1:], rotations)
    total = np.zeros((len(field), 3))
    np.add.at(total, faces.ravel(), grad.reshape(-1, 3))
    return hol, grad, total


def word_value(field, word):
    value = ONE.copy()
    for e, sign in word:
        value = qmul(value, field[e] if sign == 1 else qinv(field[e]))
    return value


def edge_word(face, shared, wanted_sign):
    word = list(zip(face, [1, 1, -1, -1]))
    if next(sign for e, sign in word if e == shared) != wanted_sign:
        word = [(e, -sign) for e, sign in reversed(word)]
    k = next(i for i, (e, _) in enumerate(word) if e == shared)
    return word[k:]+word[:k] if wanted_sign == 1 else word[k+1:]+word[:k+1]


def joining_and_laplacian_checks():
    rng = np.random.default_rng(2026111443)
    sites, index, faces, _ = geometry(4)
    incident = [[] for _ in index]
    for p, face in enumerate(faces):
        for e in face:
            incident[e].append(p)
    rows, lap_rows = [], []
    for trial in range(16):
        field = qexp(rng.normal(size=(len(index), 3)))
        hol, grad, _ = gradients(field, faces)
        e = int(rng.integers(len(index)))
        p, q = rng.choice(incident[e], 2, replace=False)
        ip = list(faces[p]).index(e)
        iq = list(faces[q]).index(e)
        direct = float(grad[p, ip]@grad[q, iq])
        wp = edge_word(faces[p], e, 1)
        wq = edge_word(faces[q], e, -1)
        assert wp[0] == (e, 1) and wq[-1] == (e, -1)
        joined = word_value(field, wp[1:]+wq[:-1])[0]
        expected = float(joined-hol[p, 0]*hol[q, 0])
        assert abs(direct-expected) < 4e-15
        assert abs(float(np.sum(grad[p]**2))-4*(1-hol[p, 0]**2)) < 8e-15
        rows.append(dict(trial=trial, shared_edge=e, face_pair=[int(p), int(q)],
                         direct_gamma=direct, joined_loop_expression=expected,
                         identity_error=abs(direct-expected), joined_word_length=6))
        values = field[faces[p]]
        lap = 0.
        for edge_slot in range(4):
            for axis in range(3):
                h = np.zeros((4, 3))
                h[edge_slot, axis] = 1
                js = [jet(u, v) for u, v in zip(values, h)]
                v = mul(mul(mul(js[0], js[1]), inv(js[2])), inv(js[3]))
                lap -= float(v[2][0])
        exact = 12*hol[p, 0]
        assert abs(lap-exact) < 2e-14
        lap_rows.append(dict(trial=trial, laplacian=lap, exact_laplacian=float(exact),
                             identity_error=abs(lap-exact)))
    return rows, lap_rows


def fiber_examples():
    rows = []
    # A padding column separates the first plaquette from the final inverse
    # plaquette across the periodic seam; side four has a different drift.
    for side in [5, 6]:
        sites, index, faces, _ = geometry(side)
        p = 0  # (0,1) face based at the origin
        q = 6*sites.index((1, 0, 0, 0))
        shared = index[((1, 0, 0, 0), 1)]
        for theta in [.1, .3, .6]:
            reference = None
            for rho in [0., math.pi/2, math.pi]:
                u = qexp(np.array([theta, 0., 0.]))
                v = qexp(theta*np.array([math.cos(rho), math.sin(rho), 0.]))
                chain = [ONE, u, qmul(v, u), u]+[ONE]*(side-4)
                field = np.broadcast_to(ONE, (len(index), 4)).copy()
                for x in sites:
                    field[index[x, 1]] = chain[x[0]]
                hol, grad, total = gradients(field, faces)
                energy = 1-hol[:, 0]
                if reference is None:
                    reference = energy.copy()
                same_energy_error = float(abs(energy-reference).max())
                ip, iq = list(faces[p]).index(shared), list(faces[q]).index(shared)
                gamma = float(grad[p, ip]@grad[q, iq])
                drift = float(np.sum(grad[p]*total[faces[p]]))
                exact_gamma = -math.sin(theta)**2*math.cos(rho)
                exact_drift = (2-math.cos(rho))*math.sin(theta)**2
                beta = 7.
                generator = 12*hol[p, 0]-beta*drift
                expected_generator = 12*math.cos(theta)-beta*exact_drift
                assert same_energy_error < 2e-15
                assert abs(gamma-exact_gamma) < 2e-15
                assert abs(drift-exact_drift) < 5e-15
                assert abs(generator-expected_generator) < 4e-14
                assert abs(float(energy.sum())-4*side**3*(1-math.cos(theta))) < 3e-12
                rows.append(dict(side=side, theta=theta, relative_axis_angle=rho,
                                 energy_vector_error=same_energy_error,
                                 shared_gamma=gamma, exact_shared_gamma=exact_gamma,
                                 wilson_drift=drift, exact_wilson_drift=exact_drift,
                                 beta=beta, generator=float(generator),
                                 exact_generator=expected_generator,
                                 plaquette_chord=2*math.sin(theta/2),
                                 full_periodic_field=True, probability_estimate=False))
    return rows


def radial_ibp_checks():
    x, weights = leggauss(256)
    theta = (x+1)*math.pi/2
    energy = 1-np.cos(theta)
    rows = []
    for beta in [0., 1., 4., 16., 64.]:
        mass = weights*np.sin(theta)**2*np.exp(-beta*energy)
        mass /= mass.sum()
        drift = 12*(1-energy)-4*beta*energy*(2-energy)
        gamma = 4*energy*(2-energy)
        for degree in [1, 2, 3, 4]:
            value = degree*energy**(degree-1)*drift
            if degree >= 2:
                value += degree*(degree-1)*energy**(degree-2)*gamma
            mean = float(mass@value)
            assert abs(mean) < 3e-12
            rows.append(dict(beta=beta, degree=degree, generator_mean=mean,
                             single_plaquette_comparison_not_full_lattice=True))
    return rows


def restricted_gamma2_checks():
    low = np.array([1., 1., -2.])/math.sqrt(6)
    high = np.array([1., -1., 0.])/math.sqrt(2)
    rows = []
    for epsilon in [.1, .01, .001, .0001, .00001]:
        operator = epsilon*np.outer(low, low)+np.outer(high, high)
        rates = -operator.copy()
        np.fill_diagonal(rates, 0)
        f = math.sqrt(3)*(math.sqrt(1-epsilon)*low+math.sqrt(epsilon)*high)
        af = operator@f
        variance = float(f@f)/3
        gamma = float(f@af)/3
        gamma2 = float(af@af)/3
        assert rates.min() >= 0 and float(abs(operator.sum(axis=1)).max()) < 1e-15
        assert abs(variance-1) < 1e-14
        assert abs(gamma-(2*epsilon-epsilon**2)) < 1e-15
        assert abs(gamma2-(epsilon+epsilon**2-epsilon**3)) < 1e-15
        assert gamma2 >= .5*gamma
        rows.append(dict(epsilon=epsilon, variance=variance, gamma=gamma, gamma2=gamma2,
                         restricted_gamma2_to_gamma=gamma2/gamma,
                         restricted_dirichlet_to_variance=gamma/variance,
                         reversible_uniform_three_state_chain=True, yang_mills_model=False))
    return rows


def main():
    joining, laplacian = joining_and_laplacian_checks()
    fibers = fiber_examples()
    radial = radial_ibp_checks()
    leakage = restricted_gamma2_checks()
    local = ['scripts/probe_yang_mills_energy_generator.py',
             'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_nonflat_hessian.py']
    upstream = ['YM/Wilson/Law.lean', 'YM/Gauge/MatrixGroup.lean',
                'YM/Lattice/Faces.lean', 'YM/RG/History.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='exact_energy_generator_checks_passed',
                  loop_joining_checks=joining, plaquette_laplacian_checks=laplacian,
                  same_energy_different_drift_checks=fibers,
                  radial_integration_by_parts_checks=radial,
                  restricted_gamma2_noninvariant_controls=leakage,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  actual_bare_wilson_generator_and_ibp_analytic=True,
                  finite_energy_polynomial_class_not_generator_invariant_analytic=True,
                  pointwise_energy_drift_not_determined_by_energy_vector_analytic=True,
                  bare_energy_fiber_conditionals_are_beta_independent_analytic=True,
                  compressed_energy_dirichlet_form_is_exact_analytic=True,
                  compressed_generator_is_original_physical_heat=False,
                  all_measurable_energy_function_noninvariance_proved=False,
                  conditional_haar_joined_loop_coefficients_bounded_for_pi=False,
                  restricted_energy_poincare_proved=False,
                  uniform_selected_restricted_poincare_proved=False,
                  common_physical_heat_gap_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False,
                  literature_context=[
                      dict(url='https://arxiv.org/abs/2204.12737',
                           scope='Primary stochastic functional-inequality result is at strong coupling.'),
                      dict(url='https://ai.vixra.org/pdf/2602.0040v2.pdf',
                           scope='Weak-coupling multiscale theorem is conditional on H-DIS; not verified here for Selected.')])
    (ROOT/'data/yang_mills_energy_generator_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], joining_cases=len(joining),
                          laplacian_cases=len(laplacian), fiber_cases=len(fibers),
                          radial_cases=len(radial), restricted_gamma2_cases=len(leakage),
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
