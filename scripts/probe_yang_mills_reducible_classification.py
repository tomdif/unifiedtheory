#!/usr/bin/env python3
"""Check the reducible small-curvature Hodge reduction in full Wilson fields.

The classification and eigenstate event estimate are analytical. Finite
Fourier/quaternion checks do not classify irreducible stationary fields
or compute a spectral gap.
"""
from fractions import Fraction as F
import itertools
import json
import math
from pathlib import Path

import numpy as np

from probe_yang_mills_covariant_noise import adjoint, geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
PLANES = list(itertools.combinations(range(4), 2))


def representative(n, flux, torons):
    sites, edges, faces, _ = geometry(n)
    angles = np.tile(torons, len(sites))
    for (mu, nu), m in zip(PLANES, flux):
        theta = 2*math.pi*m/(n*n)
        for x in sites:
            if x[mu] == n-1:
                angles[edges[x, mu]] -= theta*n*x[nu]
            angles[edges[x, nu]] += theta*x[mu]
    return sites, edges, faces, angles


def circle_field(angles):
    tangent = np.zeros((len(angles), 3)); tangent[:, 2] = angles
    return qexp(tangent)


def real_primitive(curvature, n):
    values = curvature.reshape(n, n, n, n, 6)
    transformed = np.fft.fftn(values, axes=(0, 1, 2, 3), norm='ortho')
    p = 2*math.pi*np.fft.fftfreq(n)
    z = np.exp(1j*np.stack(np.meshgrid(p, p, p, p, indexing='ij'), axis=-1))-1
    eta = np.sum(abs(z)**2, axis=-1)
    wedge = np.zeros((n, n, n, n, 6, 4), complex)
    for j, (mu, nu) in enumerate(PLANES):
        wedge[..., j, nu] = z[..., mu]
        wedge[..., j, mu] = -z[..., nu]
    source = np.einsum('...pm,...p->...m', wedge.conj(), transformed)
    denominator = np.where(eta == 0, 1., eta)
    solution = source/denominator[..., None]
    solution[0, 0, 0, 0] = 0.
    curl = np.einsum('...pm,...m->...p', wedge, solution)
    reconstruction = np.fft.ifftn(curl, axes=(0, 1, 2, 3), norm='ortho')
    primitive = np.fft.ifftn(solution, axes=(0, 1, 2, 3), norm='ortho')
    assert np.max(abs(primitive.imag)) < 2e-13
    assert np.max(abs(reconstruction-values)) < 2e-12
    assert np.linalg.norm(np.sum(z.conj()*solution, axis=-1)) < 3e-12
    return primitive.real.ravel(), float(np.max(abs(reconstruction-values)))


def closedness_error(theta, n):
    t = theta.reshape(n, n, n, n, 6)
    worst = 0.
    for mu, nu, rho in itertools.combinations(range(4), 3):
        a = t[..., PLANES.index((nu, rho))]
        b = t[..., PLANES.index((mu, rho))]
        c = t[..., PLANES.index((mu, nu))]
        defect = np.roll(a, -1, axis=mu)-a-np.roll(b, -1, axis=nu)+b+np.roll(c, -1, axis=rho)-c
        worst = max(worst, float(np.max(abs(defect))))
    return worst


def gauge(field, sites, n, rng):
    index = {x: i for i, x in enumerate(sites)}
    target = np.zeros((len(sites), 4), int)
    for i, x in enumerate(sites):
        for mu in range(4):
            y = list(x); y[mu] = (y[mu]+1) % n
            target[i, mu] = index[tuple(y)]
    values = qexp(rng.normal(size=(len(sites), 3)))
    transformed = qmul(qmul(values[:, None], field.reshape(-1, 4, 4)),
                       qinv(values[target])).reshape(-1, 4)
    return transformed, values, target


def checks():
    rng = np.random.default_rng(2026111550)
    records = []
    for n in (4, 5, 6):
        cases = [np.zeros(6, int), np.array([1, 0, 0, 0, 0, 0]),
                 np.array([1, 0, 0, 0, 0, 1]), np.full(6, 2),
                 np.array([2, -1, 1, -2, 0, 2]), rng.integers(-2, 3, size=6)]
        for case, flux in enumerate(cases):
            torons = rng.uniform(-math.pi, math.pi, 4)
            sites, edges, faces, reference = representative(n, flux, torons)
            base = circle_field(reference)
            base_hol, _, base_force = gradients(base, faces)
            expected = np.tile(2*math.pi*flux/(n*n), len(sites))
            base_angle = np.arctan2(base_hol[:, 3], base_hol[:, 0])
            assert np.max(abs(base_angle-expected)) < 5e-14
            assert np.linalg.norm(base_force) < 3e-11
            angles = reference+.025*rng.normal(size=len(edges))
            field = circle_field(angles)
            hol, _, force = gradients(field, faces)
            theta = np.arctan2(hol[:, 3], hol[:, 0])
            assert np.max(abs(theta)) < math.pi/3
            closed = closedness_error(theta, n)
            assert closed < 3e-13
            harmonic = np.mean(theta.reshape(-1, 6), axis=0)
            assert np.max(abs(harmonic-2*math.pi*flux/(n*n))) < 5e-14
            fluctuation = theta-np.tile(harmonic, len(sites))
            primitive, reconstruction = real_primitive(fluctuation, n)
            neutral_force = np.zeros(len(edges))
            face_source = np.sin(theta)[:, None]*np.array([1., 1., -1., -1.])
            np.add.at(neutral_force, faces.ravel(), face_source.ravel())
            force_error = float(np.max(abs(force[:, 2]-neutral_force)))
            assert force_error < 2e-13 and np.max(abs(force[:, :2])) < 2e-13
            pairing = float(fluctuation@(np.sin(theta)-np.sin(np.tile(harmonic, len(sites)))))
            dual_pairing = float(primitive@neutral_force)
            assert abs(pairing-dual_pairing) < 2e-11
            norm_fluctuation, norm_primitive, norm_force = map(float,
                [np.linalg.norm(fluctuation), np.linalg.norm(primitive), np.linalg.norm(force)])
            eta = 4*math.sin(math.pi/n)**2
            assert pairing >= .5*norm_fluctuation**2-2e-12
            assert norm_primitive <= norm_fluctuation/math.sqrt(eta)+2e-12
            assert norm_fluctuation <= 2*norm_force/math.sqrt(eta)+2e-12
            assert norm_primitive <= 2*norm_force/eta+2e-12
            corrected = circle_field(angles-primitive)
            fixed_hol, _, fixed_force = gradients(corrected, faces)
            fixed_angle = np.arctan2(fixed_hol[:, 3], fixed_hol[:, 0])
            corrected_error = float(np.max(abs(fixed_angle-np.tile(harmonic, len(sites)))))
            assert corrected_error < 3e-13 and np.linalg.norm(fixed_force) < 5e-11
            gauge_error = None
            nearby_check = None
            if case in (0, 4):
                transformed, gs, target = gauge(field, sites, n, rng)
                gh, _, gf = gradients(transformed, faces)
                r = adjoint(gs)
                expected_force = np.einsum('sij,smj->smi', r, force.reshape(-1, 4, 3)).reshape(-1, 3)
                gauge_error = float(np.max(abs(gf-expected_force)))
                assert gauge_error < 3e-12
                section = r[:, :, 2]
                transported = np.einsum('smij,smj->smi', adjoint(transformed.reshape(-1, 4, 4)), section[target])
                assert np.max(abs(transported-section[:, None])) < 3e-13
                epsilon = .0001
                noise = rng.normal(size=force.shape); noise /= np.linalg.norm(noise)
                nearby = qmul(qexp(epsilon*noise), transformed)
                nh, _, nf = gradients(nearby, faces)
                nearby_force = float(np.linalg.norm(nf))
                assert abs(nearby_force-norm_force) <= 24*epsilon+2e-11
                # The constructed reducible field witnesses distance<=epsilon.
                # Triangle distance to its corrected flux field is <=epsilon+|a|.
                upper_distance = epsilon+norm_primitive
                proposed_bound = (2/eta)*nearby_force+(1+48/eta)*epsilon
                assert upper_distance <= proposed_bound+2e-11
                nearby_check = dict(reducible_distance_witness=epsilon,
                                    constructed_flux_distance_upper=upper_distance,
                                    force_plus_reducibility_upper=proposed_bound)
            records.append(dict(side=n, flux=flux.tolist(), maximum_plaquette_angle=float(np.max(abs(theta))),
                                cube_closedness_error=closed, hodge_reconstruction_error=reconstruction,
                                force_formula_error=force_error, pairing_identity_error=abs(pairing-dual_pairing),
                                curvature_fluctuation_norm=norm_fluctuation, primitive_norm=norm_primitive,
                                force_norm=norm_force, corrected_flux_error=corrected_error,
                                corrected_force_norm=float(np.linalg.norm(fixed_force)),
                                gauge_force_error=gauge_error, nearby_field_check=nearby_check))
    assert 5**6 == 15625
    assert F(2, 2) == 1 and 1+F(48, 2) == 25
    return records


def main():
    rows = checks()
    data = dict(status='PASS', full_wilson_cases=rows,
                side4_flux_integer_range=[-2, -1, 0, 1, 2], side4_flux_label_count=15625,
                labels_may_be_gauge_equivalent=True,
                side4_force_distance_coefficient=1, side4_reducibility_distance_coefficient=25,
                all_flux_spectra_certified=False, irreducible_critical_fields_classified=False,
                actual_low_wilson_eigenstate_computed=False, global_auxiliary_gap_proved=False,
                physical_mass_gap_proved=False, volume_uniformity_proved=False, lean_verified=False)
    destination = ROOT/'tmp/ym-reducible-classification-diagnostic.json'
    destination.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', full_wilson_cases=len(rows),
                          side4_flux_label_count=15625,
                          maximum_hodge_error=max(r['hodge_reconstruction_error'] for r in rows),
                          maximum_pairing_error=max(r['pairing_identity_error'] for r in rows),
                          output=str(destination)), indent=2))


if __name__ == '__main__':
    main()
