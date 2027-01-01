#!/usr/bin/env python3
"""Gauge-orbit Dirichlet identities and exact compact-energy PI reduction.

Finite checks validate geometry and conditional algebra. They do not supply
a uniform Poincare inequality for the retained Yang--Mills law.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh

from probe_yang_mills_covariant_noise import adjoint, differential, face_value, geometry
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_poincare_pairs import add, covariance, derivative, expectation, multiply

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def layout(side):
    sites, index, faces, _ = geometry(side)
    lookup = {x: i for i, x in enumerate(sites)}
    source = np.repeat(np.arange(len(sites)), 4)
    target = []
    for x in sites:
        for axis in range(4):
            y = list(x); y[axis] = (y[axis]+1) % side
            target.append(lookup[tuple(y)])
    parent = {}; edge = {}
    for x in sites[1:]:
        axis = next(i for i in range(4) if x[i])
        y = list(x); y[axis] -= 1; y = tuple(y)
        parent[lookup[x]] = lookup[y]; edge[lookup[x]] = index[y, axis]
    tree = np.array([edge[i] for i in range(1, len(sites))])
    off = np.array(sorted(set(range(len(index)))-set(tree)))
    return sites, faces, source, np.array(target), parent, edge, tree, off


def reduce_tree(field, data):
    sites, _, source, target, parent, edges, _, _ = data
    transport = np.zeros((len(sites), 4)); transport[:, 0] = 1
    for child in sorted(parent, key=lambda i: sum(sites[i])):
        transport[child] = qmul(transport[parent[child]], field[edges[child]])
    quotient = qmul(qmul(transport[source], field), qinv(transport[target]))
    return quotient, transport


def source_data(field, faces, linear, pair, centers):
    h = face_value(field[faces]); energy = 1-h[:, 0]
    local = np.array([np.einsum('i,eij->ej', h[i, 1:], differential(field[face]))
                      for i, face in enumerate(faces)])
    jacobian = np.zeros((len(faces), len(field), 3))
    jacobian[np.arange(len(faces))[:, None], faces] = local
    y = energy-centers
    gradient = np.einsum('f,fej->ej', linear+pair@y, jacobian)
    value = linear@energy+y@pair@y/2
    return value, gradient, energy, jacobian


def green(side, harmonic):
    sites = np.array(list(itertools.product(range(side), repeat=4)))
    phases = 2*np.pi*sites/side
    laplacian = np.sum(abs(np.expm1(1j*phases))**2, axis=1)
    inverse = np.divide(1., laplacian, out=np.zeros_like(laplacian), where=laplacian > 1e-25)
    inverse[0] = harmonic
    kernel = np.fft.ifftn(inverse.reshape((side,)*4)).real
    differences = (sites[:, None]-sites[None, :]) % side
    matrix = kernel[tuple(differences.transpose(2, 0, 1))]
    return np.kron(matrix, np.eye(4)), float(kernel[(0,)*4])


def quotient_gradient_embedding(quotient, data):
    sites, _, source, target, parent, edges, _, off = data
    embedding = np.zeros((len(quotient), 3, len(off), 3))
    for j, e in enumerate(off):
        embedding[e, :, j, :] = np.eye(3)
    rotations = adjoint(quotient)
    for child, tree_edge in edges.items():
        subtree = set()
        for vertex in range(len(sites)):
            at = vertex
            while at:
                if at == child:
                    subtree.add(vertex); break
                at = parent[at]
        for j, e in enumerate(off):
            embedding[tree_edge, :, j, :] = ((np.eye(3) if source[e] in subtree else 0)
                -(rotations[e].T if target[e] in subtree else 0))
    return embedding.reshape(3*len(quotient), 3*len(off))


def pauli_orbit_average(gradient, matrix, vertices):
    rank = math.ceil(math.log2(vertices+1))
    labels = np.arange(1, vertices+1)
    signs = np.array([[(-1)**(bin(z & int(v)).count('1') % 2) for v in labels]
                      for z in range(2**rank)])
    left, right = np.meshgrid(np.arange(len(signs)), np.arange(len(signs)), indexing='ij')
    s, t = signs[left.ravel()], signs[right.ravel()]
    rotations = np.stack([s, t, s*t], axis=-1)
    changed = (gradient.reshape(vertices, 4, 3)[None]*rotations[:, :, None, :]).reshape(-1, 4*vertices, 3)
    values = np.einsum('nei,ef,nfi->n', changed, matrix, changed, optimize=True)
    return float(values.mean()), len(values)


def geometric_checks():
    rng = np.random.default_rng(2026111435)
    rows = []; gradient_rows = []
    for side, scale in [(2, 0.), (2, .2), (2, 1.), (2, 2.), (3, .2), (3, 1.)]:
        data = layout(side)
        sites, faces, source, target, _, _, tree, off = data
        field = qexp(scale*rng.normal(size=(4*len(sites), 3)))
        linear = rng.normal(size=len(faces))/np.sqrt(len(faces))
        pair = rng.normal(size=(len(faces), len(faces)))/len(faces)
        pair = (pair+pair.T)/2; np.fill_diagonal(pair, 0)
        centers = rng.uniform(0, 2, size=len(faces))
        value, gradient, energy, jacobian = source_data(field, faces, linear, pair, centers)
        quotient, transport = reduce_tree(field, data)
        qvalue, qgradient, _, _ = source_data(quotient, faces, linear, pair, centers)
        rotation = adjoint(transport[source])
        rotated = np.einsum('eij,ej->ei', rotation, gradient)
        embedding = quotient_gradient_embedding(quotient, data)
        recovered = (embedding@qgradient[off].ravel()).reshape(-1, 3)
        inverse_field = qmul(qmul(qinv(transport[source]), quotient), transport[target])
        error = max(abs(qvalue-value), float(abs(qgradient-rotated).max()),
                    float(abs(recovered-qgradient).max()), float(abs(inverse_field-field).max()),
                    float(abs(quotient[tree]-np.array([1., 0, 0, 0])).max()))
        assert error < 2e-12
        gauge = qexp(rng.normal(size=(len(sites), 3)))
        transformed = qmul(qmul(gauge[source], field), qinv(gauge[target]))
        _, gauge_gradient, _, _ = source_data(transformed, faces, linear, pair, centers)
        _, gauge_transport = reduce_tree(transformed, data)
        gauge_rotated = np.einsum('eij,ej->ei', adjoint(gauge_transport[source]), gauge_gradient)
        root_expected = np.einsum('ij,ej->ei', adjoint(gauge[0]), rotated)
        gauge_error = float(abs(gauge_rotated-root_expected).max())
        assert gauge_error < 3e-12
        direction = rng.normal(size=gradient.shape); direction /= np.linalg.norm(direction)
        step = 1e-4
        values = []
        for h in [step, step/2]:
            plus = source_data(qmul(qexp(h*direction), field), faces, linear, pair, centers)[0]
            minus = source_data(qmul(qexp(-h*direction), field), faces, linear, pair, centers)[0]
            values.append((plus-minus)/(2*h))
        derivative_error = abs((4*values[1]-values[0])/3-float(np.sum(direction*gradient)))
        assert derivative_error < 5e-9
        for harmonic in [.5, 2.]:
            matrix, diagonal = green(side, harmonic)
            full_form = float(np.einsum('ei,ef,fi', rotated, matrix, rotated))
            covariance_form = float(np.einsum('ei,ef,fi', gauge_rotated, matrix, gauge_rotated))
            effective = embedding.T@np.kron(matrix, np.eye(3))@embedding
            reduced_form = float(qgradient[off].ravel()@effective@qgradient[off].ravel())
            form_error = max(abs(full_form-reduced_form), abs(full_form-covariance_form))
            assert form_error < 3e-10
            eigenvalue = float(np.linalg.eigvalsh(effective)[0])
            assert eigenvalue >= 1/16-2e-12
            if side == 2:
                average, orbit_count = pauli_orbit_average(gradient, matrix, len(sites))
                expected = diagonal*float(np.sum(gradient**2))
                orbit_error = abs(average-expected)
                assert orbit_error < 2e-12
            else:
                orbit_count = 0; orbit_error = None
            rows.append(dict(side=side, scale=scale, harmonic_metric_eigenvalue=harmonic,
                             tree_and_gradient_identity_error=error, gauge_covariance_error=gauge_error,
                             direct_derivative_error=derivative_error, reduced_form_error=form_error,
                             reduced_metric_minimum_eigenvalue=eigenvalue,
                             exact_pairwise_independent_gauge_cubature_size=orbit_count,
                             gauge_orbit_averaging_error=orbit_error,
                             actual_density_poincare_not_tested=True))
        subsets = [('all_faces', np.arange(len(faces)))]
        chosen = []; used = set()
        for i, face in enumerate(faces):
            if not (set(face) & used):
                chosen.append(i); used.update(face)
        subsets.append(('edge_disjoint', np.array(chosen)))
        for name, chosen in subsets:
            selected = jacobian[chosen].reshape(len(chosen), -1)
            load = np.bincount(faces[chosen].ravel(), minlength=len(field)).max()
            gram = selected@selected.T
            diagonal_error = float(abs(np.diag(gram)-4*energy[chosen]*(2-energy[chosen])).max())
            excess = float(np.linalg.eigvalsh(gram-np.diag(8*load*energy[chosen]))[-1])
            assert diagonal_error < 3e-13 and excess < 2e-12
            gradient_rows.append(dict(side=side, scale=scale, subset=name, faces=len(chosen), edge_load=int(load),
                                      compact_energy_gradient_identity_error=diagonal_error,
                                      gram_minus_self_bounding_diagonal_maximum_eigenvalue=excess,
                                      pointwise_nonlinear_group_calculation=True))
    return rows, gradient_rows


def product_energy_checks():
    # Independent central plaquette variables: a comparison law, not the 4D lattice.
    nodes, weights = leggauss(256)
    theta = (nodes+1)*np.pi/2
    rows = []
    for beta, number in itertools.product([1., 4., 16., 64., 256.], [2, 3, 5]):
        z = beta*(1-np.cos(theta))
        mass = weights*np.sin(theta)**2*np.exp(-z); mass /= mass.sum()
        moment = [float(mass@z**k) for k in range(5)]
        basis = []
        for i in range(number):
            exponent = [0]*number; exponent[i] = 1; basis.append({tuple(exponent): 1.})
        for i, j in itertools.combinations_with_replacement(range(number), 2):
            exponent = [0]*number; exponent[i] += 1; exponent[j] += 1
            basis.append({tuple(exponent): 1.})
        cov = covariance(basis, moment)
        gradients = [[derivative(poly, i) for i in range(number)] for poly in basis]
        dirichlet = np.zeros_like(cov)
        for i in range(number):
            exponent = [0]*number; exponent[i] = 1
            second = [0]*number; second[i] = 2
            metric = {tuple(exponent): 8., tuple(second): -4/beta}
            for a in range(len(basis)):
                for b in range(len(basis)):
                    dirichlet[a, b] += expectation(multiply(metric, multiply(gradients[a][i], gradients[b][i])), moment)
        constant = float(eigh(cov, dirichlet, eigvals_only=True)[-1])
        # Slight slack for a finite numerical check; no analytic PI producer claimed.
        p = constant*(1+1e-10)
        m = moment[1]; k1 = moment[2]-m*m; m3 = moment[3]; k2 = k1*k1
        ell = 8*p
        m3_bound = 2*m**3+2*ell*m*m+4*ell*ell*m
        k2_bound = 8*ell*m**3+12*ell*ell*m*m+24*ell**3*m
        assert k1 <= ell*m+1e-10 and m3 <= m3_bound+1e-10 and k2 <= k2_bound+1e-10
        rows.append(dict(beta=beta, independent_plaquettes=number,
                         numerically_computed_degree_two_poincare_constant=constant,
                         normalized_mean=m, normalized_marginal_third_moment=m3,
                         marginal_third_moment_bound=m3_bound,
                         normalized_pair_covariance=k2, exact_energy_pair_bound=k2_bound,
                         comparison_law_not_actual_selected_distribution=True,
                         quadrature_not_a_universal_poincare_proof=True))
    return rows


def main():
    metric_rows, gradient_rows = geometric_checks()
    groups = dict(gauge_and_quotient_dirichlet_checks=metric_rows,
                  exact_energy_gradient_checks=gradient_rows, restricted_pi_energy_budget_checks=product_energy_checks())
    local = ['scripts/probe_yang_mills_quotient_dirichlet.py', 'scripts/probe_yang_mills_covariant_noise.py',
             'scripts/probe_yang_mills_linearized_blocking.py', 'scripts/probe_yang_mills_poincare_pairs.py',
             'scripts/probe_yang_mills_third_moment.py']
    upstream = ['YM/Wilson/Symmetry.lean', 'YM/RG/History.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='quotient_dirichlet_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  gauge_averaging_of_fixed_green_form_is_local_analytic=True,
                  transported_metric_and_exact_quotient_form_analytic=True,
                  compact_energy_pair_bound_from_restricted_pi_analytic=True,
                  energy_pair_reduction_uses_exact_nonlinear_observables=True,
                  actual_retained_finite_volume_poincare_bound_analytic=True,
                  uniform_selected_restricted_poincare_proved=False,
                  uniform_selected_quotient_poincare_proved=False,
                  volume_uniform_estimate_from_density_comparison=False,
                  actual_uniform_energy_mean_proved=False,
                  uniform_selected_pair_covariance_proved=False,
                  common_physical_heat_gap_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_quotient_dirichlet_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
