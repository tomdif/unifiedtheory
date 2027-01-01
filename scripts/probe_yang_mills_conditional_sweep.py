#!/usr/bin/env python3
"""Check conditional-sweep algebra and physical-null compatibility.

The Ising and Gaussian calculations are comparison models. No actual
Yang--Mills sweep-contraction constant or physical mass is computed.
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from threadpoolctl import threadpool_limits

ROOT = Path(__file__).resolve().parents[1]


def rational_projection_checks():
    projections = []
    for pair in ((1, 0), (3, 4), (5, -12), (8, 15)):
        v = sp.Matrix(pair)
        projections.append(v*v.T/(v.dot(v)))
    rows = []
    for indices in ((0,), (1, 2), (0, 1, 2, 3), (1, 3, 2, 1, 3, 2)):
        product = sp.eye(2)
        energy = sp.zeros(2)
        for i in indices:
            product = projections[i]*product
            energy += sp.eye(2)-projections[i]
        difference = sp.eye(2)-product
        margin = energy-difference.T*difference
        assert margin == margin.T
        assert margin[0, 0] >= 0 and margin[1, 1] >= 0 and margin.det() >= 0
        rows.append(dict(sequence=list(indices), exact_diagonal=[str(margin[i, i]) for i in range(2)],
            exact_determinant=str(margin.det()), Loewner_inequality_verified=True))
    return rows


def matrix_projection_checks():
    rng = np.random.default_rng(2026111511)
    rows = []
    for dimension in (2, 3, 7, 13):
        for length in (1, 2, 7, 31):
            for trial in range(4):
                product = np.eye(dimension, dtype=complex)
                energy = np.zeros_like(product)
                for _ in range(length):
                    basis, _ = np.linalg.qr(rng.normal(size=(dimension, dimension))
                        +1j*rng.normal(size=(dimension, dimension)))
                    rank = int(rng.integers(1, dimension))
                    projection = basis[:, :rank]@basis[:, :rank].conj().T
                    product = projection@product
                    energy += np.eye(dimension)-projection
                difference = np.eye(dimension)-product
                margin = energy-difference.conj().T@difference
                minimum = float(np.linalg.eigvalsh(margin)[0])
                assert minimum >= -5e-12
                v = rng.normal(size=dimension)+1j*rng.normal(size=dimension)
                v /= np.linalg.norm(v)
                w = product@v
                epsilon = float(np.vdot(v, energy@v).real)
                loss = max(0., 1-float(np.vdot(w, w).real))
                distance = float(np.linalg.norm(v-w)**2)
                assert distance+loss <= 2*math.sqrt(max(0., epsilon*loss))+1e-12
                if np.linalg.norm(w) < 1-1e-12:
                    assert epsilon >= (1-np.linalg.norm(w))/(1+np.linalg.norm(w))-1e-12
                rows.append(dict(dimension=dimension, sequence_length=length,
                    trial=trial, minimum_Loewner_margin=minimum,
                    original_vector_loss=epsilon, squared_disturbance=distance,
                    norm_squared_drop=loss))
    return rows


def ising_comparison_checks():
    # Open reflection-symmetric chain with sites -3,...,3. The positive
    # algebra uses sites0,1,2,3; interior updates at1,2,3 preserve it.
    spins = np.array(list(itertools.product((-1., 1.), repeat=7)))
    count = len(spins)
    lookup = {tuple(s): i for i, s in enumerate(spins)}
    reflected = np.array([lookup[tuple(s[::-1])] for s in spins])
    basis_plus = []
    for mask in range(16):
        indices = [3+j for j in range(4) if (mask >> j) & 1]
        basis_plus.append(np.prod(spins[:, indices], axis=1) if indices else np.ones(count))
    rows = []
    for coupling in (.1, .6, 1.5, 3.):
        logweight = coupling*np.sum(spins[:, :-1]*spins[:, 1:], axis=1)
        probability = np.exp(logweight-np.max(logweight))
        probability /= np.sum(probability)
        vacuum = np.sqrt(probability)
        projections = []
        for site in range(7):
            Q = np.zeros((count, count))
            for i, s in enumerate(spins):
                changed = s.copy(); changed[site] *= -1
                j = lookup[tuple(changed)]
                denominator = probability[i]+probability[j]
                Q[i, i] = probability[i]/denominator
                Q[i, j] = math.sqrt(probability[i]*probability[j])/denominator
            assert np.linalg.norm(Q-Q.T) < 1e-13
            assert np.linalg.norm(Q@Q-Q) < 1e-13
            assert np.linalg.norm(Q@vacuum-vacuum) < 1e-13
            projections.append(Q)
        def update_function(Q, f):
            return (Q@(vacuum*f))/vacuum
        def pairing(f, g):
            return np.sum(probability*np.conj(f[reflected])*g)
        def l2_squared(f):
            return float(np.sum(probability*abs(f)**2))
        source = spins[:, 5]+.2j*spins[:, 4]*spins[:, 6]
        source -= np.sum(probability*source)
        initial_pairing = pairing(source, source)
        expected = math.tanh(coupling)**4
        assert abs(initial_pairing-expected) < 2e-13
        response = source.copy()
        maximum_null_pairing = 0.
        removed_norms = []
        for site in (4, 5, 6)*3:
            updated = update_function(projections[site], response)
            removed = response-updated
            for test in basis_plus:
                maximum_null_pairing = max(maximum_null_pairing, abs(pairing(test, removed)))
            removed_norms.append(l2_squared(removed))
            assert abs(pairing(removed, removed)) < 3e-13
            assert abs(pairing(updated, updated)-initial_pairing) < 4e-13
            assert l2_squared(updated) >= initial_pairing.real-4e-13
            response = updated
        assert maximum_null_pairing < 3e-13
        # The true boundary response at site0 can be integrated exactly.
        boundary = np.zeros(count, dtype=complex)
        for value in (-1., 1.):
            select = spins[:, 3] == value
            boundary[select] = np.sum(probability[select]*source[select])/np.sum(probability[select])
        assert np.max(abs(boundary-math.tanh(coupling)**2*spins[:, 3])) < 3e-13
        assert abs(l2_squared(boundary)-initial_pairing.real) < 3e-13
        # Test the all-vector projection inequality on the actual Gibbs
        # conditional projections, and the sharpened contraction-to-gap bound.
        product = np.eye(count)
        generator = np.zeros((count, count))
        for Q in projections:
            product = Q@product
            generator += np.eye(count)-Q
        difference = np.eye(count)-product
        minimum_margin = float(np.linalg.eigvalsh(generator-difference.T@difference)[0])
        assert minimum_margin >= -3e-12
        q = float(np.linalg.norm(product-np.outer(vacuum, vacuum), 2))
        gap = float(np.linalg.eigvalsh(generator)[1])
        lower = (1-q)/(1+q)
        assert q < 1 and gap >= lower-3e-12
        rows.append(dict(coupling=coupling, model='finite Ising comparison, not SU2 Wilson',
            reflected_source_norm_squared=float(initial_pairing.real),
            analytic_boundary_norm_squared=expected,
            maximum_null_pairing_against_full_positive_algebra=maximum_null_pairing,
            largest_removed_ordinary_L2_norm_squared=max(removed_norms),
            global_sweep_centered_norm=q, actual_heatbath_gap=gap,
            projection_lemma_gap_lower=lower, minimum_Loewner_margin=minimum_margin))
    return rows


def gaussian_comparison_checks():
    rows = []
    for length in (8, 16, 32, 64, 128, 256):
        mass = 1/length**2
        omega_squared = mass*mass+4*math.sin(math.pi/length)**2
        gamma = 2*math.asinh(math.sqrt(omega_squared)/2)
        def covariance(t):
            return math.exp(-gamma*abs(t))/(2*math.sinh(gamma))
        errors = []
        for t in range(7):
            residual = (2+omega_squared)*covariance(t)-covariance(t+1)-covariance(t-1)
            errors.append(abs(residual-int(t == 0)))
        assert max(errors) < 2e-13
        for t in (1, 3, 11):
            neutral_ratio = 2*covariance(t)**2/(2*covariance(0)**2)
            assert abs(neutral_ratio-math.exp(-2*gamma*t)) < 3e-15
        rows.append(dict(spatial_side=length, bare_mass=mass,
            uniform_single_site_conditional_gap=8+mass*mass,
            physical_neutral_mode_energy=2*gamma,
            side_times_neutral_energy=length*2*gamma,
            neutral_one_step_contraction=math.exp(-2*gamma),
            covariance_recurrence_error=max(errors)))
    assert rows[-1]['physical_neutral_mode_energy'] < rows[0]['physical_neutral_mode_energy']/25
    assert abs(rows[-1]['side_times_neutral_energy']-4*math.pi) < .002
    return rows


def gaussian_local_correlation_checks():
    nodes, weights = np.polynomial.legendre.leggauss(96)
    momenta = (nodes+1)*math.pi/2
    weights *= math.pi/2
    omega_squared = 4*(np.sin(momenta[:, None, None]/2)**2
        +np.sin(momenta[None, :, None]/2)**2
        +np.sin(momenta[None, None, :]/2)**2)
    gamma = 2*np.arcsinh(np.sqrt(omega_squared)/2)
    integrand_weight = weights[:, None, None]*weights[None, :, None]*weights[None, None, :]
    integrand_weight /= math.pi**3*2*np.sinh(gamma)
    rows = []
    for time in (8, 16, 32):
        covariance = float(np.sum(integrand_weight*np.exp(-time*gamma)))
        scaled = 4*math.pi**2*time*time*covariance
        assert abs(scaled-1) < .02
        rows.append(dict(time=time, scalar_covariance=covariance,
            scaled_scalar_covariance=scaled,
            local_even_covariance=2*covariance*covariance,
            scaled_local_even_covariance=8*math.pi**4*time**4*2*covariance*covariance))
    assert abs(rows[-1]['scaled_scalar_covariance']-1) < .002
    return rows


def main():
    with threadpool_limits(limits=1):
        rational = rational_projection_checks()
        matrices = matrix_projection_checks()
        ising = ising_comparison_checks()
        gaussian = gaussian_comparison_checks()
        local_gaussian = gaussian_local_correlation_checks()
    data = dict(status='PASS', exact_rational_projection_cases=rational,
        noncommuting_matrix_cases=matrices, Ising_comparison_cases=ising,
        Gaussian_comparison_cases=gaussian,
        Gaussian_local_correlation_quadrature=local_gaussian,
        Wilson_sweep_band_bound='analytical: sqrt(r alpha/3), all beta, no volume factor',
        interior_innovation_OS_null='analytical with positive-half plaquette-collar condition',
        finite_volume_auxiliary_gap='analytical: 3 epsilon/(2-epsilon), epsilon=exp(-15 beta E)',
        actual_Yang_Mills_sweep_norm_computed=False,
        volume_uniform_auxiliary_gap_proved=False,
        stable_sector_scalar_overlap_vanishing_proved=False,
        physical_mass_gap_proved=False, lean_formalized=False)
    output = ROOT/'tmp/ym-conditional-sweep-diagnostic.json'
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', exact_projection_cases=len(rational),
        noncommuting_matrix_cases=len(matrices), Ising_comparison_cases=len(ising),
        Gaussian_comparison_cases=len(gaussian),
        Gaussian_local_quadrature_cases=len(local_gaussian),
        maximum_null_pairing=max(r['maximum_null_pairing_against_full_positive_algebra'] for r in ising),
        maximum_covariance_recurrence_error=max(r['covariance_recurrence_error'] for r in gaussian),
        physical_mass_gap_proved=False)), flush=True)


if __name__ == '__main__':
    main()
