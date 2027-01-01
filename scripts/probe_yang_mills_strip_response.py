#!/usr/bin/env python3
"""Diagnostics for exact strip response localization, not a mass-gap proof.

Middle spins are integrated with the continuous S3 partition function.
Backbone sums in the finite-state checks are explicitly labelled quadratures.
"""
import collections
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive, logsumexp
import sympy as sp

from probe_yang_mills_diamond_resummation import log_z
from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_nonflat_hessian import inv, jet, mul
from probe_yang_mills_two_colour_loops import bond_jets, matrix_product_jets, sphere_design


def contraction(beta):
    x = min(2*beta, beta*beta/2)
    decay = math.exp(-2*x)
    epsilon = 2*decay/(1+decay)
    rho = -math.expm1(-2*x)/(1+decay)
    return rho, epsilon


def radial(k):
    """Return m/k and m', with their analytic values at k=0."""
    k = np.asarray(k, dtype=float)
    small = k < 1e-3
    safe = np.where(small, 1., k)
    m = ive(2, safe)/ive(1, safe)
    b = np.where(small, .25-k*k/96+k**4/1536, m/safe)
    prime = np.where(small, .25-k*k/32+5*k**4/1536,
                     1-3*m/safe-m*m)
    return b, prime


def symbolic_checks():
    u, v = sp.symbols('u v', positive=True)
    difference = (u-1)/(u+1)-(u*u-v)*(v-1)/(v*(u*u-1))
    assert sp.simplify(difference-(v-u)**2/(v*(u*u-1))) == 0
    rho = sp.symbols('rho')
    assert sp.simplify(1+(2+rho)/(1-rho)-3/(1-rho)) == 0
    k = sp.symbols('k')
    i1 = sum((k/2)**(2*j+1)/(sp.factorial(j)*sp.factorial(j+1)) for j in range(5))
    i2 = sum((k/2)**(2*j+2)/(sp.factorial(j)*sp.factorial(j+2)) for j in range(5))
    mean = sp.series(i2/i1, k, 0, 7).removeO()
    assert mean == k/4-k**3/96+k**5/1536
    barrier_difference = sp.series(i2/i1-k/(2+sp.sqrt(k*k+4)), k, 0, 5)
    assert barrier_difference.removeO() == k**3/192
    values = np.concatenate(([0.], np.geomspace(1e-6, 1e3, 300)))
    b, prime = radial(values)
    assert np.min(prime) >= -2e-13
    assert np.max(prime-b) <= 2e-13
    assert np.max(b) <= .25+2e-13
    return dict(likelihood_bound_remainder=str(sp.factor(difference)),
                covariance_row_sum='3/(1-rho)', radial_values_checked=len(values),
                maximum_radial_minus_transverse=float(np.max(prime-b)),
                minimum_radial_covariance=float(np.min(prime)))


def unit_vectors(rng, shape):
    value = rng.normal(size=shape+(4,))
    return value/np.linalg.norm(value, axis=-1, keepdims=True)


def cell_model(rng, length, field_scale):
    transforms = np.empty((length, 2, 2, 4, 4))
    for index in np.ndindex(length, 2, 2):
        transforms[index] = np.linalg.qr(rng.normal(size=(4, 4)))[0]
    return transforms, field_scale*rng.normal(size=(length, 2, 4)), \
        field_scale*rng.normal(size=(length, 4))


def synthetic_kernels(beta, points, model):
    transforms, middle, backbone = model
    logs, fields = [], []
    for i in range(len(backbone)):
        logarithm = np.broadcast_to(beta*(points@backbone[i])[:, None],
                                    (len(points), len(points))).copy()
        cell_fields = []
        for channel in range(2):
            first = points@transforms[i, channel, 0].T
            second = points@transforms[i, channel, 1].T
            argument = beta*(first[:, None, :]+second[None, :, :]+middle[i, channel])
            logarithm += log_z(np.linalg.norm(argument, axis=-1))
            cell_fields.append(argument)
        logs.append(logarithm)
        fields.append(np.array(cell_fields))
    return np.array(logs), np.array(fields)


def tv_coefficient(transition):
    return max(.5*math.fsum(abs(row-other)) for row in transition for other in transition)


def crossratio_checks():
    rng = np.random.default_rng(20261115301)
    points = unit_vectors(rng, (10,))
    results = []
    for scale in [0., 1., 10., 100.]:
        model = cell_model(rng, 4, scale)
        for beta in [0., .02, .32, 1., 4., 8.]:
            rho, epsilon = contraction(beta)
            logs, _ = synthetic_kernels(beta, points, model)
            maximum_crossratio = 0.
            maximum_tv = 0.
            terminal = rng.normal(size=len(points))*5
            transitions = []
            for logarithm in reversed(logs):
                # Arbitrary row and column fields must cancel in the rectangle.
                reduced = logarithm-logarithm[:, :1]-logarithm[:1, :]+logarithm[0, 0]
                for a in range(len(points)):
                    for b in range(len(points)):
                        difference = reduced[a]-reduced[b]
                        maximum_crossratio = max(maximum_crossratio, float(np.ptp(difference)))
                log_transition = logarithm+terminal[None, :]
                denominator = logsumexp(log_transition, axis=1)
                transition = np.exp(log_transition-denominator[:, None])
                maximum_tv = max(maximum_tv, tv_coefficient(transition))
                transitions.append(transition)
                terminal = denominator-max(denominator)
            assert maximum_crossratio <= min(8*beta, 2*beta*beta)+2e-11
            assert maximum_tv <= rho+2e-12
            product = np.eye(len(points))
            for transition in reversed(transitions):
                product = product@transition
            observed = tv_coefficient(product)
            assert observed <= rho**len(logs)+2e-12
            results.append(dict(beta=beta, unscaled_exterior_field_scale=scale,
                                log_crossratio=maximum_crossratio,
                                proved_log_crossratio_upper=min(8*beta, 2*beta*beta),
                                maximum_transition_TV=maximum_tv, rho=rho,
                                epsilon=epsilon, segment_TV=observed,
                                segment_upper=rho**len(logs)))
    return results


def ring_covariance_checks():
    rng = np.random.default_rng(20261115302)
    points = unit_vectors(rng, (4,))
    rows = []
    for length in [4, 6, 8]:
        configurations = np.array(list(itertools.product(range(len(points)), repeat=length)))
        following = np.roll(configurations, -1, axis=1)
        model = cell_model(rng, length, .7)
        axes = unit_vectors(rng, (length, 4))
        for beta in [0., .02, .32, 1., 4.]:
            rho, _ = contraction(beta)
            logs, middle_fields = synthetic_kernels(beta, points, model)
            local_means, local_variances = [], []
            for i in range(length):
                # Each cell observable is bounded by .35+.35+.15+.15=1.
                mean = .35*((points@axes[i, 0])[:, None]+(points@axes[i, 1])[None, :])
                variance = np.zeros_like(mean)
                for channel in range(2):
                    argument = middle_fields[i, channel]
                    k = np.linalg.norm(argument, axis=-1)
                    b, prime = radial(k)
                    projection = argument@axes[i, channel+2]
                    mean += .15*b*projection
                    radial_projection = projection/np.where(k > 0, k, 1.)
                    variance += .15**2*(b+(prime-b)*radial_projection**2)
                assert np.max(abs(mean)) <= 1+2e-14
                local_means.append(mean)
                local_variances.append(variance)
            slots = np.arange(length)[None, :]
            weight_log = logs[slots, configurations, following].sum(axis=1)
            weights = np.exp(weight_log-logsumexp(weight_log))
            means = np.array(local_means)[slots, configurations, following]
            hidden_variances = np.array(local_variances)[slots, configurations, following]

            def moments(weights_):
                average = weights_@means
                centered = means-average
                covariance = centered.T@(weights_[:, None]*centered)
                covariance += np.diag(weights_@hidden_variances)
                return average, covariance

            averages, covariance = moments(weights)
            upper = np.eye(length)
            for i in range(length):
                for j in range(length):
                    if i != j:
                        distance = (i-j) % length
                        a, b = rho**(distance-1), rho**(length-distance-1)
                        upper[i, j] = min(1., a+b+rho*min(a, b))
            assert np.all(abs(covariance) <= upper+3e-12)
            assert max(np.linalg.eigvalsh(covariance)) <= 3/(1-rho)+3e-12
            # Verify the actual pinning decomposition, open covariance bound,
            # and both-endpoint oscillation on the very same periodic law.
            conditional_means, conditional_covariances, masses = [], [], []
            for state in range(len(points)):
                mask = configurations[:, 0] == state
                mass = math.fsum(weights[mask])
                pinned_weights = np.where(mask, weights/mass, 0.)
                mean, cov = moments(pinned_weights)
                for i in range(length):
                    for j in range(i+1, length):
                        assert abs(cov[i, j]) <= rho**(j-i-1)+3e-12
                conditional_means.append(mean)
                conditional_covariances.append(cov)
                masses.append(mass)
            conditional_means = np.array(conditional_means)
            centered = conditional_means-averages
            recombined = np.einsum('s,sij->ij', masses, conditional_covariances)
            recombined += centered.T@(np.array(masses)[:, None]*centered)
            error = float(np.max(abs(recombined-covariance)))
            assert error < 3e-12
            observed_osc = np.ptp(conditional_means, axis=0)
            osc_upper = 2*np.array([rho**i+rho**(length-i-1) for i in range(length)])
            assert np.all(observed_osc <= osc_upper+3e-12)
            rows.append(dict(length=length, beta=beta, backbone_states=len(points),
                             exact_configurations_summed=len(configurations),
                             continuous_middle_spins=True,
                             total_covariance_reconstruction_error=error,
                             largest_covariance_eigenvalue=float(max(np.linalg.eigvalsh(covariance))),
                             proved_variance_constant=3/(1-rho),
                             finite_backbone_check_is_not_continuous_proof=True))
    return rows


def strip_geometry(length):
    _, edges, faces, colors = lattice((length, 4, 4, 4))
    backbone, middle = [], []
    for i in range(length):
        backbone.append(edges[(i, 1, 0, 0), 0])
        axis = 3 if i % 2 == 0 else 2
        base = [(i+1) % length, 1, 0, 0]
        positive = edges[tuple(base), axis]
        base[axis] = 3
        middle.append((positive, edges[tuple(base), axis]))
    strip = set(backbone) | {e for pair in middle for e in pair}
    owner = {e:i for i, pair in enumerate(middle) for e in pair}
    owner.update({e:i for i, e in enumerate(backbone)})
    cells = [[] for _ in range(length)]
    for face_index, face in enumerate(faces):
        inside = set(map(int, face)) & strip
        if inside:
            intermediate = inside & set(owner).difference(backbone)
            cell = owner[next(iter(intermediate))] if intermediate else owner[next(iter(inside))]
            assert len(intermediate) <= 1
            cells[cell].append(face_index)
    active = [p for cell in cells for p in cell]
    occurrences = []
    per_cell = []
    for cell in cells:
        external = [int(e) for p in cell for e in faces[p] if int(e) not in strip]
        assert len(cell) == 14 and len(external) == 38
        internal_counts = collections.Counter(len(set(map(int, faces[p])) & strip) for p in cell)
        assert internal_counts == {2:4, 1:10}
        occurrences.extend(external)
        per_cell.append(external)
    assert len(set(active)) == len(active) == 14*length
    incidence = collections.Counter(occurrences)
    assert max(incidence.values()) <= 6
    return dict(length=length, edges=edges, faces=faces, colors=colors,
                backbone=backbone, middle=middle, strip=strip, cells=cells,
                active=active, per_cell=per_cell, incidence=incidence)


def mv_jets(matrix, vector):
    return (matrix[0]@vector[0],
            matrix[1]@vector[0]+matrix[0]@vector[1],
            matrix[2]@vector[0]+2*matrix[1]@vector[1]+matrix[0]@vector[2])


def strip_partition_jets(geometry, field, tangent, beta, points):
    faces, active, colors = geometry['faces'], geometry['active'], geometry['colors']
    matrix_jets = bond_jets(field, tangent, faces[active], colors)
    link_jets = jet(field, tangent)
    external_fields = {e:np.zeros((3, 4)) for e in geometry['strip']}
    selected = {}
    for row, p in enumerate(active):
        a = next(int(e) for e in faces[p] if colors[e] == 0)
        b = next(int(e) for e in faces[p] if colors[e] == 1)
        matrix = [entry[row] for entry in matrix_jets]
        if a in geometry['strip'] and b in geometry['strip']:
            selected[a, b] = matrix
        elif a in geometry['strip']:
            external_fields[a] += np.array(mv_jets(matrix, [entry[b] for entry in link_jets]))
        else:
            external_fields[b] += np.array(mv_jets([entry.T for entry in matrix],
                                                 [entry[a] for entry in link_jets]))
    n = len(points)
    product = (np.eye(n), np.zeros((n, n)), np.zeros((n, n)))
    scales = []
    for i, left in enumerate(geometry['backbone']):
        right = geometry['backbone'][(i+1) % geometry['length']]
        logarithms = [np.broadcast_to(beta*(points@entry)[:, None], (n, n)).copy()
                      for entry in external_fields[left]]
        for k in geometry['middle'][i]:
            argument = [beta*((points@selected[k, left][j].T)[:, None, :]
                             +(points@selected[k, right][j].T)[None, :, :]
                             +external_fields[k][j]) for j in range(3)]
            norm = np.linalg.norm(argument[0], axis=-1)
            b, prime = radial(norm)
            inner_first = np.sum(argument[0]*argument[1], axis=-1)
            radial_first = inner_first/np.where(norm > 0, norm, 1.)
            logarithms[0] += log_z(norm)
            logarithms[1] += b*inner_first
            logarithms[2] += b*(np.sum(argument[1]**2, axis=-1)
                                      +np.sum(argument[0]*argument[2], axis=-1)) \
                              +(prime-b)*radial_first**2
        scale = float(np.max(logarithms[0]))
        weight = np.exp(logarithms[0]-scale)
        local = (weight, weight*logarithms[1],
                 weight*(logarithms[2]+logarithms[1]**2))
        product = matrix_product_jets(product, local)
        scales.append(scale)
    partition = [float(np.trace(entry)) for entry in product]
    first = partition[1]/partition[0]
    second = partition[2]/partition[0]-first*first
    return math.fsum(scales)+math.log(partition[0])-geometry['length']*math.log(n), first, second


def geometry_and_derivative_checks():
    rng = np.random.default_rng(20261115303)
    rows = []
    for length in [4, 6, 8, 12]:
        g = strip_geometry(length)
        field = qexp(.8*rng.normal(size=(len(g['edges']), 3)))
        tangent = np.zeros((len(g['edges']), 3))
        exterior = sorted(g['incidence'])
        tangent[exterior] = rng.normal(size=(len(exterior), 3))
        tangent /= np.linalg.norm(tangent)
        amplitudes = np.array([math.fsum(np.linalg.norm(tangent[e]) for e in cell)
                               for cell in g['per_cell']])
        assert float(amplitudes@amplitudes) <= 228+2e-12
        link_jets = jet(field, tangent)
        plaquette_jets = []
        for p in g['active']:
            a, b, c, d = [tuple(part[e] for part in link_jets) for e in g['faces'][p]]
            plaquette_jets.append(mul(mul(mul(a, b), inv(c)), inv(d)))
        by_face = dict(zip(g['active'], plaquette_jets))
        for i, cell in enumerate(g['cells']):
            score = math.fsum(by_face[p][1][0] for p in cell)
            assert abs(score) <= amplitudes[i]+2e-13
        absolute_second = math.fsum(abs(value[2][0]) for value in plaquette_jets)
        assert absolute_second <= 18+2e-12
        rows.append(dict(length=length, touched_faces=len(g['active']),
                         faces_per_cell=14, exterior_occurrences_per_cell=38,
                         maximum_exterior_face_incidence=max(g['incidence'].values()),
                         score_amplitude_squared=float(amplitudes@amplitudes),
                         score_amplitude_squared_upper=228,
                         sum_absolute_direct_face_Hessians=absolute_second,
                         direct_Hessian_upper=18))
        if length == 4:
            points = unit_vectors(rng, (12,))
            derivative_rows = []
            for beta in [0., .1, .32, 1., 4.]:
                value, first, second = strip_partition_jets(g, field, tangent, beta, points)
                step = .002
                nearby = {}
                for multiple in [-2, -1, 1, 2]:
                    changed = qmul(qexp(multiple*step*tangent), field)
                    nearby[multiple] = strip_partition_jets(g, changed, np.zeros_like(tangent),
                                                            beta, points)[0]
                numerical_first = (nearby[-2]-8*nearby[-1]+8*nearby[1]-nearby[2])/(12*step)
                numerical_second = (-nearby[-2]+16*nearby[-1]-30*value
                                    +16*nearby[1]-nearby[2])/(12*step*step)
                first_error, second_error = abs(first-numerical_first), abs(second-numerical_second)
                assert first_error < 2e-8
                assert second_error < 2e-6
                rho, epsilon = contraction(beta)
                upper = 18*beta+684*beta*beta/epsilon
                assert abs(second) <= upper+2e-12
                derivative_rows.append(dict(beta=beta, log_partition=value,
                                            analytic_first=first, analytic_second=second,
                                            first_derivative_error=first_error,
                                            second_derivative_error=second_error,
                                            proved_Hessian_norm_upper=upper,
                                            continuous_middle_spins=True,
                                            finite_backbone_check_is_not_continuous_proof=True))
            rows[-1]['exact_partition_derivatives'] = derivative_rows
    return rows


def balanced_exterior_checks():
    rows = []
    for length in [4, 6, 8, 12]:
        g = strip_geometry(length)
        outside_neighbors = {e:[] for e in g['strip']}
        outside_owners = {}
        for p in g['active']:
            pair = [int(e) for e in g['faces'][p] if g['colors'][e] < 2]
            inside = [e for e in pair if e in g['strip']]
            if len(inside) == 1:
                outside = next(e for e in pair if e not in g['strip'])
                assert outside not in outside_owners
                outside_owners[outside] = inside[0]
                outside_neighbors[inside[0]].append(outside)

        def link(base, direction):
            sides = (length, 4, 4, 4)
            return g['edges'][tuple(int(x % n) for x, n in zip(base, sides)), direction]

        directions = np.eye(4, dtype=int)
        for i, backbone in enumerate(g['backbone']):
            assert set(outside_neighbors[backbone]) == {link((i, 0, 0, 0), 0), link((i, 2, 0, 0), 0)}
            nu = 3 if i % 2 == 0 else 2
            tau = 5-nu
            w = np.array([i+1, 1, 0, 0])
            positive, negative = g['middle'][i]
            assert set(outside_neighbors[positive]) == {
                link(w-directions[1]+directions[nu], 1), link(w+directions[nu], 1),
                link(w+directions[tau], nu), link(w-directions[tau], nu)}
            assert set(outside_neighbors[negative]) == {
                link(w-directions[1]-directions[nu], 1), link(w-directions[nu], 1),
                link(w-directions[nu]+directions[tau], nu),
                link(w-directions[nu]-directions[tau], nu)}

        field = np.zeros((len(g['edges']), 4)); field[:, 0] = 1
        for neighbors in outside_neighbors.values():
            neighbors = sorted(neighbors)
            assert len(neighbors) in [2, 4]
            for e in neighbors[len(neighbors)//2:]:
                field[e, 0] = -1
        marked = link((0, 0, 0, 0), 0)
        assert field[marked, 0] == 1 and outside_owners[marked] == g['backbone'][0]
        # All retained colour2/3 links are identity, including those shared
        # by different cells. Boundary bilinear matrices use actual plaquettes.
        matrices = bond_jets(field, np.zeros((len(field), 3)), g['faces'][g['active']], g['colors'])[0]
        total_fields = {e:np.zeros(4) for e in g['strip']}
        for matrix, p in zip(matrices, g['active']):
            a = next(int(e) for e in g['faces'][p] if g['colors'][e] == 0)
            b = next(int(e) for e in g['faces'][p] if g['colors'][e] == 1)
            if a in g['strip'] and b not in g['strip']:
                total_fields[a] += matrix@field[b]
            elif b in g['strip'] and a not in g['strip']:
                total_fields[b] += matrix.T@field[a]
        assert all(np.array_equal(value, np.zeros(4)) for value in total_fields.values())
        tangent = np.zeros((len(field), 3)); tangent[marked, 0] = 1
        outside_faces = [p for p, face in enumerate(g['faces'])
                         if marked in face and p not in set(g['active'])]
        assert len(outside_faces) == 5
        # All exterior values are central here, so each one-link second
        # derivative is exactly minus the product of the four scalar signs.
        bare_second = -sum(int(np.prod(field[g['faces'][p], 0])) for p in outside_faces)
        assert bare_second >= -5
        cases = []
        if length in [4, 6]:
            points = sphere_design()
            for beta in [0., .32, 1., 4., 5., 8., 16.]:
                value, first, second = strip_partition_jets(g, field, tangent, beta, points)
                error = abs(second-beta*beta/4)
                assert abs(first) < 2e-12
                assert error < 2e-11
                time = .125
                changed = qmul(qexp(time*tangent), field)
                perturbed = strip_partition_jets(g, changed, np.zeros_like(tangent), beta, points)[0]
                source = beta*np.array([math.cos(time)-1, math.sin(time), 0., 0.])
                discrete_prediction = logsumexp(points@source)-math.log(len(points))
                identity_error = abs((perturbed-value)-discrete_prediction)
                assert identity_error < 2e-11
                complete_second = second+beta*bare_second
                assert complete_second >= beta*beta/4-5*beta-2e-11
                cases.append(dict(beta=beta, analytic_second=second,
                                  proved_continuous_Hessian=beta*beta/4,
                                  Hessian_error=error, first_derivative=first,
                                  complete_exterior_Hessian=complete_second,
                                  complete_exterior_Hessian_lower=beta*beta/4-5*beta,
                                  finite_backbone_single_source_identity_error=identity_error,
                                  finite_backbone_check_is_not_continuous_proof=True))
        rows.append(dict(length=length, distinct_boundary_conditional_links=len(outside_owners),
                         explicit_coordinate_lists_verified=True,
                         all_actual_exterior_fields_exactly_zero=True,
                         single_marked_exterior_link_has_one_strip_neighbor=True,
                         outside_only_faces_at_marked_link=5,
                         bare_Hessian_coefficient=bare_second,
                         exact_transfer_jet_cases=cases))
    return rows


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  full_four_dimensional_marginal_contraction_proved=False,
                  auxiliary_gap_window_extended=False,
                  analytical_scope='one actual conditioned periodic strip; exact generated response',
                  symbolic=symbolic_checks(), crossratios=crossratio_checks(),
                  periodic_covariances=ring_covariance_checks(),
                  original_lattice=geometry_and_derivative_checks(),
                  balanced_exterior=balanced_exterior_checks())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-strip-response-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                         crossratio_cases=len(result['crossratios']),
                         periodic_covariance_cases=len(result['periodic_covariances']),
                         lattice_geometries=len(result['original_lattice']),
                         contraction='tanh(min(2 beta,beta^2/2))',
                         strip_Hessian_bound='18 beta+684 beta^2/(1-rho)',
                         actual_balanced_exterior_Hessian='beta^2/4',
                         physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
