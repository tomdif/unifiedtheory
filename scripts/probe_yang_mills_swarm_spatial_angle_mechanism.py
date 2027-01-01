#!/usr/bin/env python3
"""Original-word checks of the full-tile spatial-angle mechanisms.

These are finite algebra/geometry diagnostics, not an operator-norm upper
estimate or a numerical continuum mass-gap certificate.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
import json
from pathlib import Path
import numpy as np
import sympy as sp

from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_reflection_critical import lattice

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])
N = 4
SITES, EDGES, FACES, TARGETS, _ = lattice(N)
ROOTS = [(0, 0, 0), (1, 0, 0)]
FREE_EDGES = [EDGES[root, mu] for root in ROOTS for mu in range(3)]
RNG = np.random.default_rng(2026111614)


def maxerr(a, b):
    return float(np.max(np.abs(np.asarray(a)-np.asarray(b))))


def haar(shape):
    x = RNG.normal(size=tuple(shape)+(4,))
    return x/np.linalg.norm(x, axis=-1, keepdims=True)


def face_values(field, faces):
    u = field[faces]
    return qmul(qmul(qmul(u[:, 0], u[:, 1]), qinv(u[:, 2])), qinv(u[:, 3]))


def geometry(shift):
    keys = [(t+2*shift*block, FREE_EDGES[3*block+mu])
            for block in range(2) for t in range(3) for mu in range(3)]
    positions = {key: j for j, key in enumerate(keys)}
    sf, tf = [], []
    for t in sorted({key[0] for key in keys}):
        for face in FACES:
            word = [positions.get((t, int(e)), 18) for e in face]
            if min(word) < 18:
                sf.append(word)
    for block in range(2):
        for mu in range(3):
            edge = FREE_EDGES[3*block+mu]
            first = 2*shift*block
            for t in range(first-1, first+3):
                tf.append([positions.get((t, edge), 18),
                           positions.get((t+1, edge), 18)])
    return np.array(sf), np.array(tf)


def original_action(q, sf, tf):
    padded = np.concatenate([q, ONE[None, :]])
    spatial = np.sum(1-face_values(padded, sf)[:, 0])
    temporal = np.sum(1-np.sum(padded[tf[:, 0]]*padded[tf[:, 1]], axis=1))
    return float(spatial+temporal)


def exact_hessian(shift):
    a = 5*sp.eye(3)-sp.ones(3)
    b = sp.Matrix([[0, 1, 1], [0, -1, 0], [0, 0, -1]])
    lt = sp.Matrix([[2, -1, 0], [-1, 2, -1], [0, -1, 2]])
    d = sp.kronecker_product(sp.eye(3), a)+sp.kronecker_product(lt, sp.eye(3))
    time = sp.eye(3) if shift == 0 else sp.zeros(3)
    if shift:
        time[2, 0] = 1
    c = sp.kronecker_product(time, b)
    return d.row_join(c).col_join(c.T.row_join(d))


def hessian_checks():
    rows = []
    for shift in (0, 1):
        sf, tf = geometry(shift)
        incidence = []
        for word in sf:
            row = np.zeros(18, dtype=int)
            for e, sign in zip(word, (1, 1, -1, -1)):
                if e != 18:
                    row[e] += sign
            incidence.append(row)
        for pair in tf:
            row = np.zeros(18, dtype=int)
            for e, sign in zip(pair, (1, -1)):
                if e != 18:
                    row[e] += sign
            incidence.append(row)
        incidence = np.array(incidence)
        expected = np.array(exact_hessian(shift)).astype(float)
        error = maxerr(incidence.T@incidence, expected)
        assert error == 0
        assert len(sf) == (48 if shift == 0 else 52)
        assert len(tf) == 24
        finite_errors, cubic_ratios, coercivity_margins = [], [], []
        for _ in range(8):
            v = RNG.normal(size=(18, 3))
            v /= np.linalg.norm(v)
            eps = .0008
            quadratic = float(np.sum(v*(expected@v)))
            symmetric = (original_action(qexp(eps*v), sf, tf)
                         +original_action(qexp(-eps*v), sf, tf))/eps**2
            finite_errors.append(abs(symmetric-quadratic))
            for eps2 in (.01, .1):
                value = original_action(qexp(eps2*v), sf, tf)
                cubic_ratios.append(abs(value-eps2**2*quadratic/2)/eps2**3)
            q = haar((18,))
            bound = (2-np.sqrt(2))*np.sum(1-q[:, 0])
            coercivity_margins.append(original_action(q, sf, tf)-bound)
        assert max(finite_errors) < 5e-7
        assert max(cubic_ratios) < 12
        assert min(coercivity_margins) >= 0
        rows.append(dict(kind='original_full_union_hessian', window_shift=shift,
                         free_links=18, spatial_faces=len(sf), temporal_faces=len(tf),
                         exact_incidence_error=error,
                         nested_second_variation_tests=len(finite_errors),
                         maximum_second_variation_error=max(finite_errors),
                         maximum_cubic_remainder_ratio=max(cubic_ratios),
                         minimum_global_temporal_coercivity_margin=min(coercivity_margins)))
    return rows


def rational_covariance_checks():
    targets = [(sp.Rational(6198, 6041), sp.Rational(3356, 6041),
                -sp.Rational(1614, 6041), sp.Rational(217083, 1733374)),
               (sp.Rational(94752, 97477), sp.Rational(98371, 194954),
                -sp.Rational(21528, 97477), sp.Rational(10764, 108241))]
    rows, correlations = [], []
    for shift in (0, 1):
        covariance = exact_hessian(shift).inv()
        v, w = sp.zeros(18, 1), sp.zeros(18, 1)
        tx, tz = (1, 1) if shift == 0 else (2, 0)
        for mu, value in enumerate((2, -1, -1)):
            v[3*tx+mu] = value
        for mu, value in enumerate((0, 1, 1)):
            w[9+3*tz+mu] = value
        alpha, zeta, chi = [(left.T*covariance*right)[0]
                            for left, right in ((v, v), (w, w), (v, w))]
        corr = chi**2/(alpha*zeta)
        assert (alpha, zeta, chi, corr) == targets[shift]
        correlations.append(corr)
        rows.append(dict(kind='exact_rational_covariance', window_shift=shift,
                         alpha=str(alpha), zeta=str(zeta), chi=str(chi),
                         gauge_invariant_quadratic_correlation=str(corr),
                         correlation_decimal=float(corr)))
    total = 6*(correlations[0]+2*correlations[1])
    assert total == sp.Rational(182440069425, 93811067567)
    assert total > 1
    rows[-1]['axis_only_row_lower_bound'] = str(total)
    rows[-1]['axis_only_row_decimal'] = float(total)
    return rows


def step(x, direction, amount):
    y = list(x)
    y[direction] = (y[direction]+amount) % N
    return tuple(y)


def loops(field):
    values = []
    for root in ROOTS:
        for mu, nu in enumerate((1, 2, 1)):
            back = step(root, nu, -1)
            other = step(back, mu, 1)
            word = [(EDGES[root, mu], 1), (EDGES[other, nu], -1),
                    (EDGES[back, mu], -1), (EDGES[back, nu], 1)]
            assert all(edge not in FREE_EDGES for edge, _ in word[1:])
            value = ONE.copy()
            for edge, sign in word:
                value = qmul(value, field[edge] if sign == 1 else qinv(field[edge]))
            values.append(value)
    return np.array(values)


def observables(w):
    return np.array([np.sum((2*w[0, 1:]-w[1, 1:]-w[2, 1:])**2),
                     np.sum((w[4, 1:]+w[5, 1:])**2),
                     qmul(qinv(w[0]), w[1])[0], w[3, 0]])


def gauge_checks():
    rows = []
    source = np.repeat(np.arange(len(SITES)), 3)
    site_index = {x: j for j, x in enumerate(SITES)}
    for trial in range(4):
        field, gauge = haar((len(EDGES),)), haar((len(SITES),))
        transformed = qmul(qmul(gauge[source], field), qinv(gauge[TARGETS]))
        before, after = loops(field), loops(transformed)
        root_gauge = np.array([gauge[site_index[root]] for root in ROOTS for _ in range(3)])
        expected = qmul(qmul(root_gauge, before), qinv(root_gauge))
        covariance_error = maxerr(after, expected)
        invariant_error = maxerr(observables(before), observables(after))
        assert max(covariance_error, invariant_error) < 2e-13
        flat = np.tile(ONE, (len(EDGES), 1))
        flat[FREE_EDGES] = haar((6,))
        flat_error = maxerr(loops(flat), flat[FREE_EDGES])
        assert flat_error == 0
        rows.append(dict(kind='exclusive_original_loop_gauge_invariance', trial=trial,
                         loop_conjugacy_error=covariance_error,
                         physical_observable_error=invariant_error,
                         identity_collar_loop_error=flat_error,
                         all_return_edges_exterior_to_both_tiles=True))
    return rows


TOUCHING = FACES[np.any(np.isin(FACES, FREE_EDGES), axis=1)]
assert len(TOUCHING) == 16


def residual_action(spins):
    a, b1, b2, b3 = spins
    return float(2-a[0]-b2[0]+sum(1-np.dot(x, y) for x, y in
                 ((a, b3), (b1, b2), (b1, b3), (b2, b3))))


def six_terms(q):
    q1, q2, q3, r1, r2, r3 = q
    return float(qmul(qmul(q1, r2), qinv(q2))[0]
                 +qmul(qmul(q1, r3), qinv(q3))[0]
                 +np.dot(q2, q3)+np.dot(r1, r2)+np.dot(r1, r3)+np.dot(r2, r3))


def collar_cancellation_checks():
    rows = []
    walls = np.tile(-ONE, (6, 2, 1))
    for edge in (4, 5):
        walls[edge, 0] = [-.5, np.sqrt(3)/2, 0, 0]
        walls[edge, 1] = [-.5, -np.sqrt(3)/2, 0, 0]
    assert maxerr(np.sum(walls**2, axis=2), 1) < 1e-15
    for trial in range(4):
        q = haar((6,))
        field = np.tile(ONE, (len(EDGES), 1))
        field[FREE_EDGES] = q
        spatial = np.sum(face_values(field, TOUCHING)[:, 0])
        temporal = np.sum(q[:, None, :]*walls)
        linear = 2*np.sum(q[:4, 0])+np.sum(q[4:, 0])
        error = max(abs(spatial-six_terms(q)-linear),
                    abs(spatial+temporal-six_terms(q)))
        assert error < 1e-13
        t, g, a, b1, b2, b3 = haar((6,))
        mapped = np.array([qmul(t, qinv(g)), t, qmul(t, a),
                           qmul(g, b1), qmul(g, b2), qmul(g, b3)])
        mapped_error = abs(six_terms(mapped)-(6-residual_action([a, b1, b2, b3])))
        field[FREE_EDGES] = mapped
        obs = observables(loops(field))
        trace_error = max(abs(obs[2]-g[0]), abs(obs[3]-qmul(g, b1)[0]))
        assert max(mapped_error, trace_error) < 1e-13
        rows.append(dict(kind='full_six_link_original_collar_cancellation', trial=trial,
                         spatial_faces=16, temporal_faces=12,
                         original_word_cancellation_error=error,
                         exact_haar_change_action_error=mapped_error,
                         gauge_invariant_shared_trace_error=trace_error))
    return rows


def haar_covariance_checks():
    nodes = np.concatenate([np.eye(4), -np.eye(4)])
    rows = []
    for trial in range(4):
        b1 = haar(())
        x = nodes[:, 0]
        z = qmul(nodes, np.broadcast_to(b1, nodes.shape))[:, 0]
        quantities = [np.mean(x), np.mean(z), np.mean(x*x),
                      np.mean(z*z), np.mean(x*z)]
        target = [0, 0, .25, .25, b1[0]/4]
        error = maxerr(quantities, target)
        assert error < 1e-14
        rows.append(dict(kind='exact_degree_two_haar_shared_covariance', trial=trial,
                         cubature_nodes=8, exact_polynomial_cubature=True,
                         moment_error=error, conditional_correlation=float(b1[0])))
    return rows


J = sp.Matrix([[2, 0, 0, -1], [0, 2, -1, -1],
               [0, -1, 3, -1], [-1, -1, -1, 3]])


def global_residual_checks():
    rows = []
    j = np.array(J).astype(float)
    for trial in range(4):
        spins = haar((4,))
        v = spins-ONE
        chord = .5*np.sum(v*(j@v))
        actual = residual_action(spins)
        error = abs(actual-chord)
        lower = np.sum(1-spins[:, 0])/3
        assert error < 1e-13 and actual >= lower
        path_margin = 2*actual-(1-spins[1, 0])
        assert path_margin >= 0
        rows.append(dict(kind='global_original_residual_chord_coercivity', trial=trial,
                         original_chord_identity_error=error,
                         coercivity_margin=float(actual-lower),
                         shared_variable_path_margin=float(path_margin)))
    inverse = J.inv()
    minors = [(J-sp.eye(4)/3)[:k, :k].det() for k in range(1, 5)]
    assert minors == [sp.Rational(5, 3), sp.Rational(25, 9),
                      sp.Rational(155, 27), sp.Rational(106, 81)]
    assert inverse[1, 1] == sp.Rational(13, 11)
    coefficient = sp.Rational(3, 2)*inverse[1, 1]
    assert coefficient == sp.Rational(39, 22)
    rows.append(dict(kind='exact_residual_precision_and_laplace_coefficient',
                     inverse=[[str(x) for x in inverse.row(i)] for i in range(4)],
                     positive_shifted_leading_minors=[str(x) for x in minors],
                     coefficient=str(coefficient)))
    # Exact S3 polar cap integral, plus original energy on points inside each cap.
    cap_rows = []
    for beta in (1., 10., 100., 10000.):
        r = 1/np.sqrt(beta)
        theta = 2*np.arcsin(r/2)
        cap = (theta-.5*np.sin(2*theta))/np.pi
        assert cap >= r**3/12
        dirs = RNG.normal(size=(4, 3))
        dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
        spins = qexp(dirs*theta*RNG.random((4, 1)))
        action = residual_action(spins)
        assert action <= 9*r*r+1e-14
        cap_rows.append(dict(beta=beta, exact_haar_cap=float(cap),
                             cap_lower_bound=float(r**3/12),
                             cap_action=float(action), cap_action_bound=float(9*r*r),
                             shared_correlation_lower_bound=float(
                                 1-(12*np.log(beta)+8*np.log(12)+20)/beta)))
    rows.append(dict(kind='global_cap_partition_and_energy_bound', nested_cases=cap_rows))
    return rows


def main():
    rows = (hessian_checks()+rational_covariance_checks()+gauge_checks()
            +collar_cancellation_checks()+haar_covariance_checks()+global_residual_checks())
    assert len(rows) == 22
    result = dict(status='PASS', high_level_checks=len(rows), checks=rows,
                  scope='Original finite full-tile algebra and lower-angle witnesses; no normalized-kernel upper estimate.',
                  physical_continuum_mass_gap_proved=False)
    path = ROOT/'tmp/ym-swarm-spatial-angle-mechanism-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], high_level_checks=len(rows), output=str(path))))


if __name__ == '__main__':
    main()
