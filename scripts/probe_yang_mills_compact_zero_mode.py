#!/usr/bin/env python3
"""Check a compact four-constant-link Wilson comparison and energy bound.

The exact reduced action retains SU(2) Haar measure and the commutator
interaction. It is NOT the marginal of the full lattice Wilson law.
Separate full-lattice directional fibers check a conditional energy-excess
estimate with the generally nonzero minima retained. Universal estimates
are written in the accompanying README, not Lean.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import ive

from probe_yang_mills_linearized_blocking import qmul, qinv, qexp

ROOT = Path(__file__).resolve().parents[1]


def circle_energy(a):
    x = a/2
    return x*(1-ive(1, x)/ive(0, x)) if x else 0.


def circle_checks():
    records = []
    for a in np.r_[0., np.geomspace(1e-4, 1e4, 33)]:
        normalizer = quad(lambda theta: np.exp(-a*np.sin(theta)**2), 0, np.pi/2,
                          epsabs=2e-13, epsrel=2e-13)[0]
        numerator = quad(lambda theta: a*np.sin(theta)**2*np.exp(-a*np.sin(theta)**2),
                         0, np.pi/2, epsabs=2e-13, epsrel=2e-13)[0]
        value = numerator/normalizer
        bessel = circle_energy(a)
        error = abs(value-bessel)
        x = a/2
        lower = x/(1+np.sqrt(1+x*x)) if x else 0.
        ratio = float(ive(1, x)/ive(0, x)) if x else 0.
        assert error < 2e-11 and value <= 1+1e-13 and ratio+1e-13 >= lower
        records.append(dict(a=float(a), direct_energy=float(value), bessel_energy=float(bessel),
                            error=float(error), ratio=ratio, riccati_lower=float(lower)))
    return records


def bingham_energy(eigenvalues):
    """S^3 fiber integration with real-coordinate eigenvalue zero.

    q=(sqrt(s)cos(theta),sqrt(s)sin(theta),sqrt(1-s)cos(phi),
       sqrt(1-s)sin(phi)); s is uniform on [0,1]. Angular integrals
    are evaluated exactly with scaled I functions; one scalar quadrature
    remains. Its adaptive rescaling resolves concentrated endpoints.
    """
    d1, d2, d3 = sorted(map(float, eigenvalues), reverse=True)
    rate = min(d2, d3)
    scale = 1+rate

    def integrand(u, numerator):
        rest = u/scale
        s = 1-rest
        x, y = d1*s/2, abs(d3-d2)*rest/2
        weight = ive(0, x)*ive(0, y)*np.exp(-rate*rest)/scale
        energy = circle_energy(d1*s)+rate*rest+circle_energy(abs(d3-d2)*rest)
        return weight*(energy if numerator else 1.)

    # Omitted tail has an exp(-80) factor whenever this limit truncates.
    upper = min(scale, 80*scale/rate) if rate else scale
    z = quad(lambda u: integrand(u, False), 0, upper, epsabs=2e-14, epsrel=2e-11)[0]
    n = quad(lambda u: integrand(u, True), 0, upper, epsabs=2e-14, epsrel=2e-11)[0]
    return n/z


def bingham_checks():
    spectra = [[0, 0, 0], [.01, .02, .03], [1, 2, 3], [100, 0, 0],
               [0, 100, 100], [100, 100, 100], [.1, 10, 100],
               [1, 100, 10000], [10000]*3]
    rows = []
    for values in spectra:
        energy = bingham_energy(values)
        assert 0 <= energy <= 3+1e-10
        rows.append(dict(spectrum=values, expected_dimensionless_energy=float(energy), ceiling=3))
    rank_two = []
    for a in [.001, .1, 1., 10., 100., 10000.]:
        value = bingham_energy([0, a, a])
        expected = 1-a/np.expm1(a) if a < 700 else 1.
        error = abs(value-expected)
        assert error < 3e-10
        rank_two.append(dict(a=a, quadrature=value, uniform_radial_formula=float(expected), error=error))
    return dict(generic_spectra=rows, independent_rank_two_checks=rank_two)


def power(q, length):
    out = np.array([1., 0., 0., 0.])
    for _ in range(length):
        out = qmul(out, q)
    return out


def commutator(q, r):
    return qmul(qmul(qmul(q, r), qinv(q)), qinv(r))


def quaternion_checks():
    rng = np.random.default_rng(2026111340)
    largest_identity_error = 0.
    largest_power_ratio = 0.
    largest_incidence_error = 0.
    for _ in range(128):
        links = rng.normal(size=(4, 4)); links /= np.linalg.norm(links, axis=1)[:, None]
        vectors = links[:, 1:]
        energy = 0.
        local = np.zeros(4)
        for i, j in itertools.combinations(range(4), 2):
            loop = commutator(links[i], links[j])
            direct = np.sum((loop-np.array([1., 0., 0., 0.]))**2)/2
            quartic = 2*np.sum(np.cross(vectors[i], vectors[j])**2)
            largest_identity_error = max(largest_identity_error, abs(direct-quartic))
            energy += quartic
            for length in [1, 3, 5, 9]:
                large = commutator(power(links[i], length), power(links[j], length))
                large_energy = np.sum((large-np.array([1., 0., 0., 0.]))**2)/2
                ratio = large_energy/(length**4*quartic)
                largest_power_ratio = max(largest_power_ratio, ratio)
                assert ratio <= 1+2e-12
        for i in range(4):
            matrix = sum((2*(np.dot(vectors[j], vectors[j])*np.eye(3)
                              -np.outer(vectors[j], vectors[j])) for j in range(4) if j != i),
                         np.zeros((3, 3)))
            assert np.linalg.eigvalsh(matrix).min() > -2e-14
            local[i] = vectors[i]@matrix@vectors[i]
        largest_incidence_error = max(largest_incidence_error, abs(local.sum()-2*energy))
    assert largest_identity_error < 2e-14 and largest_incidence_error < 2e-14
    return dict(configurations=128, plaquettes=768, powers_checked=[1, 3, 5, 9],
                maximum_commutator_action_error=float(largest_identity_error),
                maximum_power_loop_ratio=float(largest_power_ratio),
                maximum_twice_counted_energy_error=float(largest_incidence_error))


def directional_fiber_checks():
    """Independent lattice plaquette energies versus a 4x4 quadratic form."""
    rng = np.random.default_rng(2026111341)
    rows = []
    basis = np.eye(4)
    for period, pattern in itertools.product([2, 3], ['constant', 'small', 'haar']):
        shape = (period,)*4+(4, 4)
        if pattern == 'constant':
            base = np.zeros(shape); base[..., 0] = 1.
        elif pattern == 'small':
            base = qexp(.05*rng.normal(size=(period,)*4+(4, 3)))
        else:
            base = rng.normal(size=shape); base /= np.linalg.norm(base, axis=-1)[..., None]
        base[0, 0, 0, 0] = basis[0]
        rotations = rng.normal(size=(4, 4)); rotations /= np.linalg.norm(rotations, axis=1)[:, None]

        def local_energy(axis, q):
            g = rotations.copy(); g[axis] = q
            links = qmul(base, g)
            energy = 0.
            for i, j in itertools.combinations(range(4), 2):
                if axis not in (i, j):
                    continue
                loop = qmul(qmul(qmul(links[..., i, :], np.roll(links[..., j, :], -1, axis=i)),
                                  qinv(np.roll(links[..., i, :], -1, axis=j))),
                            qinv(links[..., j, :]))
                energy += np.sum(1-loop[..., 0])
            return float(energy)

        for axis in range(4):
            matrix = np.diag([local_energy(axis, e) for e in basis])
            for i, j in itertools.combinations(range(4), 2):
                value = local_energy(axis, (basis[i]+basis[j])/np.sqrt(2))
                matrix[i, j] = matrix[j, i] = value-(matrix[i, i]+matrix[j, j])/2
            eigenvalues = np.linalg.eigvalsh(matrix)
            assert eigenvalues.min() >= -1e-11
            errors = []
            for _ in range(8):
                q = rng.normal(size=4); q /= np.linalg.norm(q)
                errors.append(abs(local_energy(axis, q)-q@matrix@q))
            assert max(errors) < 1e-11
            if pattern == 'constant':
                assert abs(eigenvalues[0]) < 1e-11
            conditional = []
            for beta in [1., 10., 100.]:
                dimensionless = bingham_energy(beta*(eigenvalues[1:]-eigenvalues[0]))
                assert dimensionless <= 3+1e-9
                conditional.append(dict(beta=beta, beta_times_expected_excess=dimensionless))
            rows.append(dict(period=period, pattern=pattern, direction=axis,
                             eigenvalues=eigenvalues.tolist(), conditional_minimum=float(eigenvalues[0]),
                             quadratic_representation_error=max(errors), conditional_checks=conditional))
    return rows


def main():
    paths = ['scripts/probe_yang_mills_compact_zero_mode.py',
             'scripts/probe_yang_mills_linearized_blocking.py']
    report = dict(status='compact_constant_link_wilson_checks_passed',
                  circle=circle_checks(), bingham=bingham_checks(), quaternion=quaternion_checks(),
                  full_lattice_directional_fibers=directional_fiber_checks(),
                  source_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths},
                  reduced_model='four constant SU2 links with product Haar and exp(-t E), t=beta*f^4',
                  dimensionless_mean_energy_ceiling=6,
                  mean_and_exponential_bounds_are_analytic_not_lean=True,
                  wilson_directional_excess_bound_is_analytic_not_lean=True,
                  actual_low_mode_marginal_identified=False,
                  actual_effective_weight_controlled=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_compact_zero_mode_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], circle_cases=len(report['circle']),
                         circle_maximum_error=max(x['error'] for x in report['circle']),
                         bingham_cases=len(report['bingham']['generic_spectra']),
                         rank_two_cases=len(report['bingham']['independent_rank_two_checks']),
                         directional_fiber_matrices=len(report['full_lattice_directional_fibers']),
                         maximum_directional_quadratic_error=max(x['quadratic_representation_error']
                             for x in report['full_lattice_directional_fibers']),
                         quaternion=report['quaternion'], mass_gap_proved=False)))


if __name__ == '__main__':
    main()
