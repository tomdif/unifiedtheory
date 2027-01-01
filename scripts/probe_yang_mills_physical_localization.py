#!/usr/bin/env python3
"""Diagnostics for direct physical-band conditional localization.

The Wilson probability and operator theorems are analytical, in
PhysicalLowBandConditionalLocalization.txt. Finite spin transfer spectra
below are comparison checks, not computations of a Yang--Mills mass gap.
"""
from fractions import Fraction as F
import itertools
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from scipy.integrate import quad
from threadpoolctl import threadpool_limits

from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_reflection_critical import lattice, hessian_blocks

ROOT = Path(__file__).resolve().parents[1]


def exact_checks():
    c, s, w = sp.symbols('c s w', real=True)
    t = c/96
    lowering = sp.expand(c*t*t/2-16*t**3)
    assert lowering == c**3/27648
    r2 = w*w-s*s
    for p in range(9):
        divergence = -r2*sp.diff(r2**p, s)+3*s*r2**p
        assert sp.expand(divergence-(2*p+3)*s*r2**p) == 0
        product = sp.prod(6*(2*j+3) for j in range(p))
        assert sp.simplify(product-12**p*sp.rf(sp.Rational(3, 2), p)) == 0
    assert 4*6 == 24 and 16*6 == 96
    assert F(2)*F(5, 6)**2/3 == F(25, 54)
    # Chernoff optimizer for a six-color conditional moment estimate.
    p, rho = sp.symbols('p rho', positive=True)
    z = rho*(1-p)/(p*(1-rho))  # z=exp(6t).
    assert sp.factor(p*z/(1-p+p*z)-rho) == 0
    return dict(exact_force_divergence_cases=9,
        exact_moment_coefficient_cases=9, action_lowering=str(lowering),
        word_derivative_bounds=[24, 96], Haar_ball_coefficient='25/(54pi)',
        exact_six_color_Chernoff_stationarity=True)


def transfer_checks():
    states = np.array(list(itertools.product((-1., 1.), repeat=2)))
    lookup = {tuple(v): i for i, v in enumerate(states)}
    triples = np.array(list(itertools.product(range(4), repeat=3)))
    target = (states[:, 0] < 0).astype(float)
    rows = []
    for jt in (.15, .45, .9, 1.4):
        local = .23*states[:, 0]*states[:, 1]+1.2*states[:, 0]+.31*states[:, 1]
        K = np.exp(jt*(states@states.T)+(local[:, None]+local[None, :])/2)
        values, vectors = np.linalg.eigh(K)
        assert values[0] > 0
        T = K/values[-1]
        h = vectors[:, -1]
        if h[0] < 0:
            h = -h
        assert np.min(h) > 0
        pi = h*h
        P = T*h[None, :]/h[:, None]
        assert np.max(abs(P.sum(axis=1)-1)) < 3e-14
        probability, alternative = [], []
        groups = {}
        for i, (x, y, z) in enumerate(triples):
            probability.append(h[x]*T[x, y]*T[y, z]*h[z])
            alternative.append(pi[x]*P[x, y]*P[y, z])
            groups.setdefault((x, states[y, 1], z), []).append(i)
        probability = np.array(probability)
        assert abs(probability.sum()-1) < 3e-14
        cylinder_error = float(np.max(abs(probability-alternative)))
        assert cylinder_error < 2e-15
        J0, J1 = np.zeros((64, 4)), np.zeros((64, 4))
        for i, (_, y, z) in enumerate(triples):
            J0[i, y] = math.sqrt(probability[i])/h[y]
            J1[i, z] = math.sqrt(probability[i])/h[z]
        Q = np.zeros((64, 64))
        b = 0.
        path_event = (target[triples[:, 1]]*(states[triples[:, 0], 1] > 0))
        b_path = 0.
        conditional_error = 0.
        for indices in groups.values():
            mass = probability[indices].sum()
            root = np.sqrt(probability[indices]/mass)
            Q[np.ix_(indices, indices)] = np.outer(root, root)
            x, y, z = triples[indices[0]]
            changed = states[y].copy(); changed[0] *= -1
            y_other = lookup[tuple(changed)]
            raw = K[x, y]*K[y, z]
            raw_other = K[x, y_other]*K[y_other, z]
            conditional_error = max(conditional_error,
                abs(probability[indices[0]]/mass-raw/(raw+raw_other)))
            b = max(b, float(probability[indices]@target[triples[indices, 1]]/mass))
            b_path = max(b_path, float(probability[indices]@path_event[indices]/mass))
        assert conditional_error < 3e-15
        assert np.linalg.norm(Q@Q-Q) < 3e-14
        assert np.linalg.norm(Q@J1-J1) < 3e-14
        assert np.linalg.norm(J0.T@J0-np.eye(4)) < 3e-14
        shift_error = float(np.linalg.norm((J1-J0).T@(J1-J0)-2*(np.eye(4)-T)))
        assert shift_error < 3e-14
        assert np.max(P@target) <= b+3e-14
        transfer_norm = float(np.linalg.norm(target[:, None]*T, 2)**2)
        assert transfer_norm <= b+3e-14
        spectrum, basis = np.linalg.eigh(T)
        for delta in (.01, .1, .4, .8, .99):
            V = basis[:, spectrum >= 1-delta-1e-14]
            Pi = V@V.T
            event_norm = float(np.linalg.norm(target[:, None]*Pi, 2)**2)
            assert event_norm <= min(1., b/(1-delta)**2)+3e-14
            conditional_defect = float(np.linalg.norm((np.eye(64)-Q)@J0@Pi, 2)**2)
            assert conditional_defect <= 2*delta+3e-14
            path_norm = float(np.linalg.norm(path_event[:, None]*J0@Pi, 2)**2)
            assert path_norm <= min(1., (math.sqrt(b_path)+math.sqrt(2*delta))**2)+3e-14
            for steps in (1, 2, 3):
                powered = np.linalg.matrix_power(T, steps)
                assert np.linalg.norm(target[:, None]*powered, 2)**2 <= b+3e-14
            rows.append(dict(comparison='two-spin Ising transfer, not Wilson spectrum',
                temporal_coupling=jt, delta=delta, band_dimension=V.shape[1],
                conditional_event_bound=b, actual_event_band_norm_squared=event_norm,
                conditional_defect_squared=conditional_defect,
                path_event_band_norm_squared=path_norm, cylinder_error=cylinder_error,
                conditional_Gibbs_identity_error=conditional_error,
                time_shift_identity_error=shift_error))
    return rows


def force_quadrature_checks():
    rows = []
    for beta in (.2, 1., 10., 100., 500.):
        for w in (0., .2, 2., 6.):
            def integral(fn):
                return quad(lambda x: math.sin(x)**2*math.exp(beta*w*(math.cos(x)-1))*fn(x),
                            0., math.pi, epsabs=2e-14, epsrel=2e-12, limit=250)[0]
            norm = integral(lambda x: 1.)
            # Combine exponents before exponentiating: separate factors can
            # overflow although their product is bounded throughout the domain.
            mgf = quad(lambda x: math.sin(x)**2*math.exp(
                beta*w*(math.cos(x)-1)+beta*w*w*math.sin(x)**2/24),
                0., math.pi, epsabs=2e-14, epsrel=2e-12, limit=250)[0]/norm
            assert mgf <= 2*math.sqrt(2)+2e-10
            max_error = 0.
            for p in range(4):
                moment = integral(lambda x: (w*w*math.sin(x)**2)**(p+1))/norm
                signed = integral(lambda x: w*math.cos(x)*(w*w*math.sin(x)**2)**p)/norm
                error = abs(beta*moment-(2*p+3)*signed)/(1+abs(beta*moment))
                max_error = max(max_error, error)
                assert error < 3e-9
                bound = (12/beta)**(p+1)*float(sp.rf(sp.Rational(3, 2), p+1))
                assert moment <= bound*(1+3e-9)+1e-13
            rows.append(dict(beta=beta, staple_norm=w, exponential_moment=mgf,
                maximum_relative_recurrence_error=max_error))
    return rows


def wilson_checks():
    rng = np.random.default_rng(2026111519)
    rows = []
    for n in (4, 5):
        sites, edges, faces, _, _ = lattice(n, 4)
        spatial_faces = np.all(faces % 4 != 3, axis=1)
        B = [edges[((0, 0, 0, 0), mu)] for mu in range(3)]
        B.append(edges[((1, 0, 0, 0), 1)])
        index = {e: j for j, e in enumerate(B)}
        incident_B = np.any(np.isin(faces, B), axis=1)
        for family in ('random', 'near_flat', 'frustrated', 'near_frustrated'):
            if 'frustrated' in family:
                if n % 2:
                    continue  # The exactly periodic frustrated field needs even n.
                field = np.zeros((len(edges), 4)); field[:, 0] = 1
                for (x, mu), e in edges.items():
                    if mu < 3:
                        field[e, 0] = (-1)**sum(x[:mu])
                temporal = np.arange(len(edges)) % 4 == 3
                field[temporal] = qexp(rng.normal(size=(int(temporal.sum()), 3)))
                if family == 'near_frustrated':
                    field = qmul(qexp(.015*rng.normal(size=(len(edges), 3))), field)
            else:
                field = qexp((.02 if family == 'near_flat' else 1.)*
                             rng.normal(size=(len(edges), 3)))
            hol, force, blocks = hessian_blocks(field, faces)
            full, spatial = np.zeros((12, 12)), np.zeros((12, 12))
            temporal_sums = np.zeros(4)
            for p in np.flatnonzero(incident_B):
                for i, e in enumerate(faces[p]):
                    if e not in index:
                        continue
                    a = index[e]
                    if not spatial_faces[p]:
                        temporal_sums[a] += hol[p, 0]
                    for j, other in enumerate(faces[p]):
                        if other not in index:
                            continue
                        b = index[other]
                        full[3*a:3*a+3, 3*b:3*b+3] += blocks[p, i, j]
                        if spatial_faces[p]:
                            spatial[3*a:3*a+3, 3*b:3*b+3] += blocks[p, i, j]
            decomposition_error = float(np.max(abs(full-spatial-np.diag(np.repeat(temporal_sums, 3)))))
            assert decomposition_error < 4e-14
            assert np.max(abs(temporal_sums)) <= 2+2e-14
            assert np.linalg.norm(full, 2) <= 24+1e-12
            spectrum, vectors = np.linalg.eigh(full)
            lowering_observed = None
            if spectrum[0] < -.1:
                c = -float(spectrum[0]); t = c/96
                tangent = np.zeros((len(edges), 3))
                tangent[B] = vectors[:, 0].reshape(4, 3)
                base_action = float(np.sum(1-hol[incident_B, 0]))
                plus = gradients(qmul(qexp(t*tangent), field), faces[incident_B])[0]
                minus = gradients(qmul(qexp(-t*tangent), field), faces[incident_B])[0]
                lowering_observed = base_action-min(float(np.sum(1-plus[:, 0])),
                                                   float(np.sum(1-minus[:, 0])))
                assert lowering_observed >= c**3/27648-3e-12
            for e in B:
                incident = np.flatnonzero(np.any(faces == e, axis=1))
                mask = spatial_faces[incident]
                assert len(incident) == 6 and int(mask.sum()) == 4
                ss = float(np.sum(hol[incident[mask], 0]))
                st = float(np.sum(hol[incident[~mask], 0]))
                assert ss+st <= ss+2+2e-14
                W = []
                for axis in range(4):
                    changed = field.copy(); changed[e] = np.eye(4)[axis]
                    W.append(float(np.sum(gradients(changed, faces[incident])[0][:, 0])))
                W = np.array(W)
                assert np.linalg.norm(W) <= 6+2e-14
                linear_error = abs(float(field[e]@W)-(ss+st))
                force_error = abs(float(force[e]@force[e])-(float(W@W)-(ss+st)**2))
                assert linear_error < 3e-14 and force_error < 2e-13
                if family == 'frustrated':
                    assert ss == -4 and ss+st <= -2+2e-14
                rows.append(dict(side=n, field_family=family, target_link=e,
                    spatial_plaquette_sum=ss, temporal_plaquette_sum=st,
                    conditional_staple_identity_error=linear_error,
                    conditional_force_identity_error=force_error,
                    temporal_Hessian_decomposition_error=decomposition_error,
                    block_minimum_Hessian_eigenvalue=float(spectrum[0]),
                    actual_action_lowering=lowering_observed))
    return rows


def color_checks():
    rows = []
    for n in (4, 6, 8):
        _, edges, faces, _, _ = lattice(n, 3)
        colors = np.array([2*mu+sum(x[nu] for nu in range(3) if nu != mu) % 2
                           for x, mu in edges])
        assert all(len(set(colors[face])) == 4 for face in faces)
        rows.append(dict(side=n, links=len(edges), spatial_faces=len(faces),
            color_counts=np.bincount(colors, minlength=6).tolist(),
            every_plaquette_has_four_distinct_colors=True))
    return rows


def slow_mode_checks():
    rows = []
    for p in (.1, .001, .000001):
        rare_h = np.sqrt([1-p, p])
        fast = np.outer(rare_h, rare_h)
        for q in (.5, .9, .99, .9999):
            slow = np.array([[1+q, 1-q], [1-q, 1+q]])/2
            T = np.kron(slow, fast)
            h = np.kron(np.ones(2)/math.sqrt(2), rare_h)
            psi = np.kron(np.array([1., -1.])/math.sqrt(2), rare_h)
            A = np.diag([0., 1., 0., 1.]); G = np.eye(4)-A
            R = T-np.outer(h, h)
            assert np.linalg.norm(T@psi-q*psi) < 3e-15
            assert abs(np.linalg.norm(A@T, 2)**2-p) < 3e-15
            assert abs(float(psi@A@psi)-p) < 3e-15
            good_norm = float(np.linalg.norm(G@R@G, 2))
            assert abs(good_norm-(1-p)*q) < 3e-15
            assert good_norm <= q+3e-15 and q <= good_norm+2*math.sqrt(p)+3e-15
            P = T*h[None, :]/h[:, None]
            assert np.max(abs(P@np.diag(A)-p)) < 3e-15
            # Actual middle-time conditional probability, all exterior pairs.
            for x, z in itertools.product(range(4), repeat=2):
                weight = T[x]*T[:, z]
                assert abs(float(weight@np.diag(A)/weight.sum())-p) < 3e-15
            rows.append(dict(comparison='independent slow and rare coordinates',
                rare_probability=p, transfer_excited_eigenvalue=q,
                excited_state_rare_weight=float(psi@A@psi),
                energy_at_unit_time_spacing=-math.log(q),
                exact_good_compression_norm=good_norm))
    return rows


def main():
    with threadpool_limits(limits=1):
        data = dict(status='PASS', exact=exact_checks(),
            comparison_transfer_cases=transfer_checks(),
            conditional_force_quadrature=force_quadrature_checks(),
            full_Wilson_geometry_cases=wilson_checks(),
            exact_coloring_cases=color_checks(),
            independent_slow_mode_cases=slow_mode_checks(),
            limitations=['No Wilson transfer eigenvalues computed.',
                'Numerical diagnostics do not replace the analytical operator proof.',
                'Stable-sector physical contraction and continuum mass gap unproved.',
                'No Lean changes or verification.'])
    target = ROOT/'tmp/ym-physical-localization-diagnostic.json'
    target.parent.mkdir(exist_ok=True)
    target.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status=data['status'], output=str(target),
        comparison_transfer_cases=len(data['comparison_transfer_cases']),
        force_quadrature_cases=len(data['conditional_force_quadrature']),
        full_Wilson_geometry_cases=len(data['full_Wilson_geometry_cases']),
        exact_coloring_cases=len(data['exact_coloring_cases']),
        independent_slow_mode_cases=len(data['independent_slow_mode_cases']))))


if __name__ == '__main__':
    main()
