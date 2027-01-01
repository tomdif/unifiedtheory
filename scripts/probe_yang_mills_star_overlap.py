#!/usr/bin/env python3
"""Check star-update Haar spectrum and actual Wilson exterior response.

These are diagnostics for the analytical proofs in StarOverlapAndResponse.txt.
No interacting global gap, low eigenstate, or physical mass gap is computed.
"""
import itertools
import json
import math
from collections import Counter
from fractions import Fraction

import numpy as np
from scipy.integrate import quad

from probe_yang_mills_covariant_noise import face_value, geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul


def star(edges, x, n=4):
    outgoing = [edges[x, mu] for mu in range(4)]
    incoming = []
    for mu in range(4):
        y = list(x)
        y[mu] = (y[mu]-1) % n
        incoming.append(edges[tuple(y), mu])
    return outgoing, incoming


def curve_checks():
    sites, edges, faces, _ = geometry(4)
    rng = np.random.default_rng(2026111460)
    rows = []
    for trial in range(6):
        x = sites[int(rng.integers(len(sites)))]
        outgoing, incoming = star(edges, x)
        field = qexp(rng.normal(size=(len(edges), 3)))
        axes = rng.normal(size=(5, 3))
        axes /= np.linalg.norm(axes, axis=1)[:, None]
        curve_error = action_error = half_turn_error = 0.
        energies = []
        angles = [0., math.pi/2, math.pi/4, -.31, .84, 1.73, math.pi]
        for alpha in angles:
            q = qexp(alpha*axes)
            original = field.copy()
            original[incoming] = qmul(original[incoming], q[0])
            original[outgoing] = qmul(original[outgoing], q[1:])
            transformed = original.copy()
            transformed[incoming] = qmul(transformed[incoming], qinv(q[0]))
            transformed[outgoing] = qmul(q[0], transformed[outgoing])
            outgoing_field = field.copy()
            outgoing_field[outgoing] = qmul(qmul(q[0], field[outgoing]), q[1:])
            curve_error = max(curve_error, float(np.max(abs(transformed-outgoing_field))))
            old_hol = face_value(original[faces])[:, 0]
            new_hol = face_value(outgoing_field[faces])[:, 0]
            action_error = max(action_error, float(np.max(abs(old_hol-new_hol))))
            energies.append(float(np.sum(1-new_hol)))
            if alpha == math.pi:
                half_turn_error = float(np.max(abs(outgoing_field-field)))
        a, b = (energies[0]+energies[1])/2, (energies[0]-energies[1])/2
        c = energies[2]-a
        fourier_error = max(abs(y-a-b*math.cos(2*t)-c*math.sin(2*t))
                            for y, t in zip(energies, angles))
        counts = np.isin(faces, outgoing).sum(axis=1)
        assert np.sum(counts == 1) == 12 and np.sum(counts == 2) == 6
        assert curve_error < 2e-15 and action_error < 2e-15
        assert fourier_error < 3e-12 and half_turn_error < 2e-15
        rows.append(dict(trial=trial, gauge_curve_error=curve_error,
                         plaquette_trace_error=action_error,
                         frequency_two_error=fourier_error,
                         exact_period_pi_error=half_turn_error))
    return rows


def allowed_totals(labels):
    totals = {0}
    for j in labels:
        totals = {k for t in totals for k in range(abs(t-j), t+j+1, 2)}
    return totals


def weight_probability(labels):
    counts, denominator = Counter({0: 1}), 1
    for twice_j in labels:
        updated = Counter()
        for value, count in counts.items():
            for weight in range(-twice_j, twice_j+1, 2):
                updated[value+weight] += count
        counts = updated
        denominator *= twice_j+1
    return Fraction(counts[0], denominator)


def character_checks():
    # Labels here are 2j; the proof covers all spins without a cutoff.
    count = 0
    largest = Fraction(0)
    examples = []
    for labels in itertools.product(range(5), repeat=4):
        for total in allowed_totals(labels):
            value = weight_probability((total,)+labels)
            if any(labels):
                assert 0 <= value <= Fraction(1, 2)
                largest = max(largest, value)
            else:
                assert value == 1
            count += 1
            if labels in [(1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 1), (4, 3, 2, 1)]:
                angles = 2*math.pi*np.arange(128)/128
                product = np.ones(128, dtype=complex)
                for j in (total,)+labels:
                    weights = np.arange(-j, j+1, 2)
                    product *= np.exp(1j*angles[:, None]*weights).mean(axis=1)
                quadrature = complex(product.mean())
                assert abs(quadrature-float(value)) < 5e-16
                examples.append(dict(twice_outgoing_spins=labels, twice_J=total,
                                     eigenvalue=str(value), quadrature_error=abs(quadrature-float(value))))
    assert largest == Fraction(1, 2)
    return dict(exact_rational_cases=count, largest_nonconstant_eigenvalue=str(largest),
                independent_character_integrals=examples)


def cycle_geometry_checks():
    rows = []
    for sides in [(4,)*4, (5,)*4, (6,)*4, (4, 5, 6, 7)]:
        origin = (0,)*4
        def out(x):
            result = []
            for mu in range(4):
                y = list(x)
                y[mu] = (y[mu]+1) % sides[mu]
                result.append(tuple(y))
            return result
        origin_out = out(origin)
        cases = 0
        for y in itertools.product(*(range(n) for n in sides)):
            if y == origin:
                continue
            assert len(set(origin_out) & set(out(y))) <= 1
            # Union-find checks that the complete graph with only these two
            # possible positive-edge tails is a forest, without assuming it.
            parent = {}
            def root(z):
                parent.setdefault(z, z)
                while parent[z] != z:
                    z = parent[z]
                return z
            for a in [origin, y]:
                for b in out(a):
                    ra, rb = root(a), root(b)
                    assert ra != rb
                    parent[ra] = rb
            cases += 1
        rows.append(dict(side_lengths=sides, two_tail_forests_checked=cases))
    return rows


def plaquette_eigenfunction_checks():
    sites, edges, faces, _ = geometry(4)
    rng = np.random.default_rng(2026111461)
    tetra = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])/math.sqrt(3)
    # All independent tetrahedral axes, not a pairwise design. First moments
    # suffice for this fundamental plaquette integrand; this is exact cubature.
    axes = tetra[np.array(list(itertools.product(range(4), repeat=5)))]
    vertices = [(0, 0, 0, 0), (1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0)]
    rows = []
    for trial in range(3):
        field = qexp(rng.normal(size=(len(edges), 3)))
        face = faces[0]
        base_value = float(face_value(field[face])[0])
        gap_action, error = 0., 0.
        for x, eigenvalue in zip(vertices, [.5, .5, .5, 1.]):
            outgoing, _ = star(edges, x)
            value = 0.
            for alpha in math.pi*np.arange(8)/8:
                q = qexp(alpha*axes)
                values = np.broadcast_to(field[face], (len(axes), 4, 4)).copy()
                for slot, e in enumerate(face):
                    if e in outgoing:
                        mu = outgoing.index(e)
                        values[:, slot] = qmul(qmul(q[:, 0], values[:, slot]), q[:, mu+1])
                value += float(face_value(values)[:, 0].mean())/8
            error = max(error, abs(value-eigenvalue*base_value))
            gap_action += base_value-value
        assert error < 6e-16
        assert abs(gap_action-1.5*base_value) < 2e-15
        rows.append(dict(trial=trial, plaquette_value=base_value,
                         update_eigenvalue_error=error,
                         gap_three_halves_error=abs(gap_action-1.5*base_value)))
    return rows


def response_checks():
    sites, edges, faces, _ = geometry(4)
    center = np.zeros((len(edges), 4))
    for (x, mu), e in edges.items():
        center[e, 0] = (-1)**(x[mu]*sum(x[nu] for nu in range(4) if nu != mu))
    hol, _, grad = gradients(center, faces)
    assert np.max(abs(grad)) == 0
    outgoing, incoming = star(edges, (1, 0, 0, 0))
    cut = outgoing+incoming
    orientation = np.array([1, 1, -1, -1])
    epsilon = (np.isin(faces, cut)*orientation).sum(axis=1)//2
    active = epsilon != 0
    assert np.sum(active) == 12 and np.sum(hol[active, 0]) == 0
    planes = list(itertools.combinations(range(4), 2))
    def face_index(x, plane):
        return 6*sites.index(x)+planes.index(plane)
    p = face_index((0, 0, 0, 0), (0, 1))
    q = face_index((1, 0, 0, 3), (1, 3))
    p0 = face_index((0, 0, 0, 0), (0, 2))
    e, f = edges[(0, 1, 0, 0), 0], edges[(1, 0, 0, 3), 1]
    assert (epsilon[p], epsilon[q], hol[p, 0], hol[q, 0]) == (1, -1, 1, -1)
    assert e not in cut and f not in cut and e not in faces[p0] and f not in faces[p0]
    assert not np.any(np.any(faces == e, axis=1) & np.any(faces == f, axis=1))
    # Twenty-four faces touch the star; the six sink-corner faces cancel,
    # so only eighteen can depend on the flow.
    relevant = np.any(np.isin(faces, cut), axis=1)
    selected_faces = faces[relevant]
    e_faces = faces[np.any(faces == e, axis=1)]
    angles = math.pi*np.arange(128)/128
    rows = []
    for beta in [1., 16., 256., 4096., 65536.]:
        t = beta**(-.75)
        field = center.copy()
        field[[e, f]] = qmul(field[[e, f]], qexp(np.array([0., 0., -t])))
        _, _, force = gradients(field, faces)
        maximum_force = float(np.linalg.norm(force, axis=1).max())
        assert maximum_force <= 2*t
        assert np.max(abs(force[[e, f]])) < 2e-15
        orbit = np.broadcast_to(field, (len(angles), len(edges), 4)).copy()
        orbit[:, cut] = qmul(orbit[:, cut], qexp(angles[:, None]*np.array([0., 0., 1.]))[:, None])
        energy = np.sum(1-face_value(orbit[:, selected_faces])[:, :, 0], axis=1)
        observable = face_value(orbit[:, faces[p0]])[:, 0]
        assert np.ptp(energy) < 3e-14
        assert np.max(abs(observable-np.cos(2*angles))) < 5e-16
        score = []
        for value in orbit:
            _, _, g = gradients(value, e_faces)
            # Everything here is in the k torus, so left and right k derivatives agree.
            score.append(g[e, 2])
        score = np.array(score)
        predicted_score = -np.sin(2*angles+t)
        score_error = float(np.ptp(score-predicted_score))
        covariance = float(np.mean(observable*score)-np.mean(observable)*np.mean(score))
        response = -beta*covariance
        exact = .5*beta*math.sin(t)
        assert score_error < 3e-15
        assert abs(response-exact) < 2e-11
        # Directly recompute the true conditional expectation after changing e
        # alone. Action differences avoid cancellation of the extensive constant.
        # A fourth-order symmetric difference avoids a sub-nanoradian step
        # at large beta without retaining the quadratic step-size error.
        h = .02/beta
        differences = []
        for scale in [1., .5]:
            values = []
            for shift in [-scale*h, scale*h]:
                # Wilson plaquette traces are linear in a single link and
                # its conjugate. Evaluate their differences with delta U,
                # avoiding subtraction of nearly equal O(1) traces.
                delta_q = np.array([-2*math.sin(shift/2)**2, 0., 0., math.sin(shift)])
                delta_link = qmul(orbit[:, e], delta_q)
                difference_faces = orbit[:, e_faces].copy()
                for slot in range(4):
                    mask = e_faces[:, slot] == e
                    difference_faces[:, mask, slot] = delta_link[:, None]
                difference = -np.sum(face_value(difference_faces)[:, :, 0], axis=1)
                weight = np.exp(-beta*difference)
                values.append(float(np.dot(weight, observable)/weight.sum()))
            differences.append((values[1]-values[0])/(2*scale*h))
        numerical = (4*differences[1]-differences[0])/3
        assert abs(numerical-exact) < 1e-6*max(1., exact), (beta, numerical, exact)
        assert exact >= beta**.25/4
        rows.append(dict(beta=beta, t=t, maximum_action_force=maximum_force,
                         beta_times_maximum_force_squared=beta*maximum_force**2,
                         orbit_action_range=float(np.ptp(energy)),
                         exact_response=exact, covariance_response=response,
                         direct_conditional_finite_difference=numerical,
                         finite_difference_error=abs(numerical-exact),
                         score_identity_error=score_error))
    return dict(plaquettes=[p, q, p0], exterior_links=[e, f], cases=rows)


def central_axis_density_checks():
    sites, edges, faces, _ = geometry(4)
    outgoing, _ = star(edges, (1, 0, 0, 0))
    selected = faces[np.any(np.isin(faces, outgoing), axis=1)]
    field = np.zeros((len(edges), 4))
    for (x, mu), e in edges.items():
        field[e, 0] = (-1)**(x[mu]*sum(x[nu] for nu in range(4) if nu != mu))
    rng = np.random.default_rng(2026111462)
    axes = rng.normal(size=(100, 5, 3))
    axes /= np.linalg.norm(axes, axis=2)[:, :, None]
    energies = []
    for alpha in [0., math.pi/2, math.pi/4]:
        q = qexp(alpha*axes)
        values = np.broadcast_to(field[selected], (len(axes), 18, 4, 4)).copy()
        for slot in range(4):
            for mu, e in enumerate(outgoing):
                mask = selected[:, slot] == e
                values[:, mask, slot] = qmul(qmul(q[:, 0, None], values[:, mask, slot]),
                                             q[:, mu+1, None])
        energies.append(np.sum(1-face_value(values)[:, :, 0], axis=1))
    cosine = (energies[0]-energies[1])/2
    sine = energies[2]-(energies[0]+energies[1])/2
    h = -3*axes[:, 1]+axes[:, 2]+axes[:, 3]+axes[:, 4]
    predicted = .5*np.sum(axes[:, 0]*h, axis=1)
    signs = [-1, 1, 1, 1]
    for i, j in itertools.combinations(range(4), 2):
        predicted += .5*signs[i]*signs[j]*np.sum(axes[:, i+1]*axes[:, j+1], axis=1)
    projection = 3-np.sum(axes[:, 1, None]*axes[:, 2:], axis=(1, 2))
    assert np.min(np.linalg.norm(h, axis=1)-projection) >= -2e-15
    cosine_error = float(np.max(abs(predicted-cosine)))
    sine_error = float(np.max(abs(sine)))
    assert cosine_error < 1e-13 and sine_error < 1e-13, (cosine_error, sine_error)
    exact = 9/4*math.log(3)-3*math.log(2)
    integral = quad(lambda t: (t*t-3*max(t-2, 0)**2+3*max(t-4, 0)**2)/(16*t),
                    0, 6, points=[2, 4], epsabs=1e-13)[0]
    assert abs(integral-exact) < 8e-16
    return dict(exact_Wilson_coefficient_cases=len(axes), cosine_coefficient_error=cosine_error,
                vanishing_sine_error=sine_error, proven_density_bound=exact,
                independent_density_integral=integral,
                uniform_absolute_response_bound_at_center=2*exact,
                neighborhood_uniformity_proved=False)


def main():
    result = dict(status='passed', outgoing_curve=curve_checks(),
                  character_spectrum=character_checks(),
                  cycle_geometry=cycle_geometry_checks(),
                  haar_plaquette_eigenfunction=plaquette_eigenfunction_checks(),
                  actual_Wilson_response=response_checks(),
                  central_gauge_average=central_axis_density_checks(),
                  exact_Haar_GI_star_gap='3/2',
                  block_conditional_lower_bound='(1/2) exp(-36 beta)',
                  interacting_volume_uniform_star_gap_proved=False,
                  gauge_averaged_response_obstruction_proved=False,
                  actual_low_eigenstates_computed=False,
                  physical_mass_gap_proved=False, lean_verified=False)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
