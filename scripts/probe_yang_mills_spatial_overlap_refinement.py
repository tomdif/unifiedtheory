#!/usr/bin/env python3
"""Original-strip, normalized-regret, Gaussian and Markov diagnostics.

Finite Markov cubatures test identities only. The continuous nonlinear
upper estimate and its global normalizers are proved in the companion note.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
from itertools import product
from pathlib import Path
import json
import numpy as np
from scipy import linalg, special
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_reflection_critical import lattice

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])
RNG = np.random.default_rng(2026111615)
D0 = 7*np.eye(3)-np.ones((3, 3))
B0 = np.array([[0., 1, 1], [0, -1, 0], [0, 0, -1]])


def haar(shape):
    x = RNG.normal(size=tuple(shape)+(4,))
    return x/np.linalg.norm(x, axis=-1, keepdims=True)


def cap(shape, eta):
    x = RNG.normal(size=tuple(shape)+(3,))
    x /= np.linalg.norm(x, axis=-1, keepdims=True)
    return qexp(x*RNG.random(tuple(shape)+(1,))*eta)


def face_values(field, faces):
    u = field[faces]
    return qmul(qmul(qmul(u[:, 0], u[:, 1]), qinv(u[:, 2])), qinv(u[:, 3]))


def strip_geometry(length):
    period = max(4, length+2)
    sites, edges, faces, _, _ = lattice(period)
    free = np.array([edges[(x, 0, 0), mu] for x in range(length) for mu in range(3)])
    touching = faces[np.any(np.isin(faces, free), axis=1)]
    assert len(touching) == 7*length+2
    return len(edges), free, touching


def original_action(q, geometry, spatial_collar=None, walls=None):
    count, free, faces = geometry
    field = np.tile(ONE, (count, 1)) if spatial_collar is None else spatial_collar.copy()
    field[free] = q.reshape(-1, 4)
    if walls is None:
        walls = np.tile(ONE, (len(free), 2, 1))
    spatial = np.sum(1-face_values(field, faces)[:, 0])
    temporal = np.sum(1-np.sum(q.reshape(-1, 1, 4)*walls, axis=-1))
    return float(spatial+temporal)


def column_action(q):
    return (4*(1-q[..., 0, 0])+3*(1-q[..., 1, 0])+3*(1-q[..., 2, 0])
            +1-np.sum(q[..., 1, :]*q[..., 2, :], axis=-1))


def cross_action(q, r):
    result = 0.
    for j in (1, 2):
        result = result+1-qmul(qmul(q[..., 0, :], r[..., j, :]), qinv(q[..., j, :]))[..., 0]
    return result


def strip_formula(q):
    value = np.sum(column_action(q))
    if len(q) > 1:
        value += np.sum(cross_action(q[:-1], q[1:]))
    value += 2-q[0, 1, 0]-q[0, 2, 0]
    value += sum(1-np.dot(q[-1, 0], q[-1, j]) for j in (1, 2))
    return float(value)


def precision(length):
    h = np.kron(np.eye(length), D0)
    for x in range(length-1):
        h[3*x:3*x+3, 3*x+3:3*x+6] = B0
        h[3*x+3:3*x+6, 3*x:3*x+3] = B0.T
    return h


def original_word_checks():
    rows = []
    for length in (1, 2, 3, 5, 8):
        geometry = strip_geometry(length)
        count, free, faces = geometry
        index = {int(e): j for j, e in enumerate(free)}
        incidence = []
        for face in faces:
            row = np.zeros(3*length)
            for edge, sign in zip(face, (1, 1, -1, -1)):
                if int(edge) in index:
                    row[index[int(edge)]] += sign
            incidence.append(row)
        h = np.array(incidence).T@np.array(incidence)+2*np.eye(3*length)
        h_error = float(np.max(np.abs(h-precision(length))))
        assert h_error == 0
        errors, pin_margins, variations = [], [], []
        for _ in range(4):
            q = haar((length, 3))
            actual = original_action(q, geometry)
            errors.append(abs(actual-strip_formula(q)))
            pin_margins.append(actual-3*np.sum(1-q[..., 0]))
            v = RNG.normal(size=(length, 3, 3)); v /= np.linalg.norm(v)
            eps = .0008
            second = (original_action(qexp(eps*v), geometry)
                      +original_action(qexp(-eps*v), geometry))/eps**2
            exact = np.sum(v.reshape(-1, 3)*(h@v.reshape(-1, 3)))
            variations.append(abs(second-exact))
        assert max(errors) < 2e-12 and min(pin_margins) >= 0
        assert max(variations) < 1e-6
        rows.append(dict(kind='complete_original_strip_words_and_hessian', length=length,
                         free_links=3*length, spatial_faces=len(faces), temporal_faces=6*length,
                         maximum_action_identity_error=max(errors), exact_incidence_error=h_error,
                         maximum_original_second_variation_error=max(variations),
                         minimum_global_pin_margin=min(pin_margins)))
    return rows


def regret_checks():
    rows = []
    for length in (2, 3, 5, 8):
        geometry = strip_geometry(length)
        count, free, _ = geometry
        errors, flat_margins, near_margins, mixed_margins = [], [], [], []
        for cut in range(1, length):
            eta = .003
            exterior, walls = cap((count,), eta), cap((3*length, 2), eta)
            for local in (False, True):
                q = cap((length, 3), 2*eta) if local else haar((length, 3))
                left, right = q.copy(), q.copy()
                left[cut:] = ONE; right[:cut] = ONE
                deficit = np.sum(1-q[..., 0])
                g0 = 2*original_action(q, geometry)-original_action(left, geometry)-original_action(right, geometry)
                gb = (2*original_action(q, geometry, exterior, walls)
                      -original_action(left, geometry, exterior, walls)
                      -original_action(right, geometry, exterior, walls))
                flat_margins.append(g0-4*deficit/3)
                near_margins.append(gb-2*deficit/3+441*length*eta*eta)
                mixed_bound = 14*eta*np.sum(np.linalg.norm(q-ONE, axis=-1))
                mixed_margins.append(mixed_bound-abs(gb-g0))
                # Independently verify the two-face Young inequality and its budget.
                ql, qr = q[cut-1], q[cut]
                lower = 0.
                for j in (1, 2):
                    u = qmul(qinv(ql[j]), ql[0])
                    p, r = 1-u[0], 1-qr[j, 0]
                    c = 1-qmul(u, qr[j])[0]
                    assert 2*c-p-r >= -p/2-5*r/3-1e-13
                    lower += -p/2-5*r/3
                assert lower >= -(2*(1-ql[0, 0])+(1-ql[1, 0])+(1-ql[2, 0])
                                    +5/3*(2-qr[1, 0]-qr[2, 0]))-1e-13
        assert min(flat_margins) >= -2e-12
        assert min(near_margins) >= -2e-12
        assert min(mixed_margins) >= -2e-12
        rows.append(dict(kind='global_conditional_regret_and_nearflat_original_collar', length=length,
                         adjacent_cuts=length-1, fields_per_cut=2,
                         minimum_flat_comparison_margin=min(flat_margins),
                         minimum_nearflat_comparison_margin=min(near_margins),
                         minimum_mixed_collar_telescope_margin=min(mixed_margins),
                         comparison_uses_original_conditional_test_values=True,
                         actual_conditional_regret_is_at_least_test_comparison=True))
    return rows


def invsqrt(a):
    e, u = linalg.eigh(a)
    return (u/np.sqrt(e))@u.T


def gaussian_checks():
    rows = []
    for length in (2, 3, 5, 9, 25):
        h = precision(length)
        covariance = linalg.inv(h)
        assert linalg.eigvalsh(h)[0] >= 3-1e-12
        assert linalg.eigvalsh(h)[-1] <= 20
        edges = []
        hs_norms = []
        for cut in range(1, length):
            n = 3*cut
            k = invsqrt(h[:n, :n])@h[:n, n:]@invsqrt(h[n:, n:])
            singular = linalg.svdvals(k)
            corr = float(singular[0])
            assert corr <= 1/np.sqrt(3)+2e-13
            assert np.sum(singular > 1e-10) <= 2
            # Three independent colors: each scalar canonical factor repeats3 times.
            hs = float(np.exp(-1.5*np.sum(np.log1p(-singular**2))))
            assert hs <= 27/8+1e-12
            hs_norms.append(hs)
            x, z = slice(3*cut-3, 3*cut), slice(3*cut, 3*cut+3)
            adjacent = invsqrt(covariance[x, x])@covariance[x, z]@invsqrt(covariance[z, z])
            assert abs(linalg.svdvals(adjacent)[0]-corr) < 2e-12
            edges.append(corr)
        # Integrating complete intermediate columns must preserve Markov multiplication.
        left, right = slice(0, 3), slice(3*length-3, 3*length)
        endpoint = invsqrt(covariance[left, left])@covariance[left, right]@invsqrt(covariance[right, right])
        endpoint_corr = float(linalg.svdvals(endpoint)[0])
        product_bound = float(np.prod(edges))
        assert endpoint_corr <= product_bound+2e-12
        assert product_bound <= (1/np.sqrt(3))**(length-1)+2e-12
        rows.append(dict(kind='full_gaussian_channel_and_overlap', length=length,
                         minimum_precision_eigenvalue=float(linalg.eigvalsh(h)[0]),
                         maximum_whole_cut_canonical_correlation=max(edges),
                         maximum_full_three_color_HS_norm=max(hs_norms),
                         endpoint_correlation=endpoint_corr,
                         genuine_overlap_columns=length-2, actual_edge_product_bound=product_bound))
    return rows


def quantitative_checks():
    rows = []
    for length, m0, logbeta in ((2, 0., 690.), (5, 0., 1500.),
                                (2, .1, 1000.), (2, 1., 5000.)):
        d = 9*length; c = 3/np.pi**2; b = 4/(3*np.pi**2)
        v = 14*np.sqrt(3*length)*m0
        r2 = logbeta/b
        u2 = (392*length*m0*m0+d*np.log(40/c)+20*r2+2*v*np.sqrt(r2)+4*logbeta)/c
        assert np.log(u2) <= logbeta
        log_t = special.logsumexp([np.log(9*m0*u2+12*u2**1.5)-logbeta/2,
                                   np.log(u2)-logbeta])
        # Here t is tiny; exp(t)-1 lies between t and t/(1-t).
        assert log_t < -20
        log_expm1_upper = log_t-np.log1p(-np.exp(log_t))
        log_nu_upper = special.logsumexp([log_expm1_upper, np.log(2)-2*logbeta])
        assert log_nu_upper < 0
        log_b = (1.5*length*np.log(12*np.exp(10)/(2*np.pi**2))
                 +(441/2)*length*m0*m0+(d/4)*np.log(2*np.pi/b))
        assert log_b < (24+221*m0*m0)*length
        assert length <= logbeta/(8*(24+221*m0*m0))
        log_error = special.logsumexp([
            np.log(27/4)+log_nu_upper-np.log1p(-np.exp(log_nu_upper)),
            np.log(2)+log_b-logbeta/4])
        threshold = 2/3-1/np.sqrt(3)
        assert log_error < np.log(threshold)
        rows.append(dict(kind='explicit_continuous_kernel_error_bound_in_log_arithmetic',
                         length=length, nearflat_radius_coefficient=m0, log_beta=logbeta,
                         U_squared=float(u2), log_nu_upper=float(log_nu_upper),
                         log_HS_tail_prefactor=float(log_b),
                         log_operator_error_upper=float(log_error),
                         required_error_margin=float(threshold),
                         full_nonlinear_error_not_a_cubature_claim=True))
    return rows


def column_nodes(count):
    axes = np.array([[0., 0., 0.], [.7, 0, 0], [0, 1., 0]])[:count]
    nodes = qexp(axes)
    return np.array([nodes[list(indices)] for indices in product(range(count), repeat=3)])


def finite_chain(length, beta, count):
    states = column_nodes(count); size = len(states)
    site = np.tile(column_action(states), (length, 1))
    site[0] += 2-states[:, 1, 0]-states[:, 2, 0]
    site[-1] += sum(1-np.sum(states[:, 0]*states[:, j], axis=1) for j in (1, 2))
    pair = cross_action(states[:, None, :, :], states[None, :, :, :])
    weights = np.exp(-beta*site)
    coupling = np.exp(-beta*pair)
    backward = [None]*length; backward[-1] = np.ones(size)
    transitions = [None]*(length-1)
    for i in range(length-2, -1, -1):
        raw = coupling*(weights[i+1]*backward[i+1])[None, :]
        transitions[i] = raw/raw.sum(axis=1)[:, None]
        backward[i] = raw.sum(axis=1)
        backward[i] /= np.max(backward[i])
    marginals = [weights[0]*backward[0]]
    marginals[0] /= marginals[0].sum()
    for p in transitions:
        marginals.append(marginals[-1]@p)
    kernels = [np.sqrt(marginals[i])[:, None]*p/np.sqrt(marginals[i+1])[None, :]
               for i, p in enumerate(transitions)]
    return states, weights, coupling, marginals, transitions, kernels


def markov_isometry_checks():
    rows = []
    for beta in (.2, 1., 5.):
        states, weights, coupling, marginals, transitions, kernels = finite_chain(4, beta, 2)
        size = len(states)
        joint = (weights[0][:, None, None, None]*weights[1][None, :, None, None]
                 *weights[2][None, None, :, None]*weights[3][None, None, None, :]
                 *coupling[:, :, None, None]*coupling[None, :, :, None]
                 *coupling[None, None, :, :])
        joint /= joint.sum()
        flat = joint.reshape(size*size, size*size)
        pl, pr = flat.sum(axis=1), flat.sum(axis=0)
        whole = flat/np.sqrt(pl[:, None]*pr[None, :])
        adjacent = joint.sum(axis=(0, 3))
        pa, pb = adjacent.sum(axis=1), adjacent.sum(axis=0)
        edge = adjacent/np.sqrt(pa[:, None]*pb[None, :])
        il = np.zeros((size*size, size)); ir = np.zeros_like(il)
        for a in range(size):
            for b in range(size):
                il[a*size+b, b] = np.sqrt(pl[a*size+b]/pa[b])
                ir[a*size+b, a] = np.sqrt(pr[a*size+b]/pb[a])
        error = float(np.max(np.abs(whole-il@edge@ir.T)))
        assert error < 2e-13
        assert np.max(np.abs(il.T@il-np.eye(size))) < 2e-13
        assert np.max(np.abs(ir.T@ir-np.eye(size))) < 2e-13
        assert abs(linalg.svdvals(whole)[1]-linalg.svdvals(edge)[1]) < 3e-13
        for _ in range(4):
            indices = RNG.integers(size, size=4)
            q = states[indices]
            assembled = sum(-np.log(weights[i, indices[i]])/beta for i in range(4))
            assembled += sum(-np.log(coupling[indices[i], indices[i+1]])/beta for i in range(3))
            assert abs(assembled-strip_formula(q)) < 1e-12
        rows.append(dict(kind='exact_markov_cut_isometries_original_word_cubature', beta=beta,
                         complete_columns=4, states_per_column=size,
                         whole_cut_matrix_dimension=size*size, isometry_factorization_error=error,
                         whole_cut_centered_norm=float(linalg.svdvals(whole)[1]),
                         adjacent_column_centered_norm=float(linalg.svdvals(edge)[1]),
                         finite_cubature_does_not_replace_continuous_theorem=True))
    for beta in (.5, 5.):
        states, weights, coupling, marginals, transitions, kernels = finite_chain(7, beta, 3)
        product_kernel = np.eye(len(states))
        transition = np.eye(len(states))
        product_norm = 1.
        for k, p in zip(kernels, transitions):
            product_kernel = product_kernel@k
            transition = transition@p
            product_norm *= linalg.svdvals(k)[1]
        direct = np.sqrt(marginals[0])[:, None]*transition/np.sqrt(marginals[-1])[None, :]
        error = float(np.max(np.abs(direct-product_kernel)))
        centered = direct-np.sqrt(marginals[0])[:, None]*np.sqrt(marginals[-1])[None, :]
        actual = float(linalg.norm(centered, 2))
        assert error < 2e-13 and actual <= product_norm+3e-13
        rows.append(dict(kind='genuine_overlap_original_markov_composition', beta=beta,
                         complete_columns=7, states_per_column=len(states),
                         integrated_overlap_columns=5, normalized_composition_error=error,
                         actual_endpoint_centered_norm=actual,
                         actual_adjacent_channel_product_bound=float(product_norm),
                         finite_cubature_does_not_replace_continuous_theorem=True))
    return rows


def slab_action(q, geometry, collars=None, walls=None):
    times, length = q.shape[:2]
    count, free, faces = geometry
    value = 0.
    for t in range(times):
        field = np.tile(ONE, (count, 1)) if collars is None else collars[t].copy()
        field[free] = q[t].reshape(-1, 4)
        value += np.sum(1-face_values(field, faces)[:, 0])
    if walls is None:
        walls = np.tile(ONE, (2, length, 3, 1))
    value += np.sum(1-np.sum(q[0]*walls[0], axis=-1))
    value += np.sum(1-np.sum(q[-1]*walls[1], axis=-1))
    value += np.sum(1-np.sum(q[:-1]*q[1:], axis=-1))
    return float(value)


def slab_precision(length, times):
    lt = 2*np.eye(times)-np.eye(times, k=1)-np.eye(times, k=-1)
    spatial = precision(length)-2*np.eye(3*length)
    return np.kron(np.eye(times), spatial)+np.kron(lt, np.eye(3*length))


def slab_extension_checks():
    rows = []
    for length, times in ((2, 2), (3, 2), (2, 3), (4, 3)):
        geometry = strip_geometry(length)
        count, free, faces = geometry
        lam = 2-2*np.cos(np.pi/(times+1)); f = lam-.5
        assert f > 1/12
        precision0 = slab_precision(length, times)
        differences, margins, near_margins, variations = [], [], [], []
        for local in (False, True):
            eta = .002
            q = cap((times, length, 3), eta*2) if local else haar((times, length, 3))
            collars, walls = cap((times, count), eta), cap((2, length, 3), eta)
            a = np.sum(1-q[..., 0])
            spatial_formula = sum(strip_formula(q[t])-2*np.sum(1-q[t, ..., 0]) for t in range(times))
            temporal = np.sum(1-q[0, ..., 0])+np.sum(1-q[-1, ..., 0])
            temporal += np.sum(1-np.sum(q[:-1]*q[1:], axis=-1))
            differences.append(abs(slab_action(q, geometry)-spatial_formula-temporal))
            assert temporal >= lam*a-2e-12
            for cut in range(1, length):
                left, right = q.copy(), q.copy()
                left[:, cut:] = ONE; right[:, :cut] = ONE
                j0 = (2*slab_action(q, geometry)-slab_action(left, geometry)
                      -slab_action(right, geometry))
                jb = (2*slab_action(q, geometry, collars, walls)
                      -slab_action(left, geometry, collars, walls)
                      -slab_action(right, geometry, collars, walls))
                margins.append(j0-f*a)
                near_margins.append(jb-f*a/2+(588*length*times/f)*eta**2)
                for t in range(times):
                    for j in (1, 2):
                        u = qmul(qinv(q[t, cut-1, j]), q[t, cut-1, 0])
                        r = q[t, cut, j]
                        p, deficit_r = 1-u[0], 1-r[0]
                        c = 1-qmul(u, r)[0]
                        assert 2*c-p-deficit_r >= -3*p/5-3*deficit_r/2-2e-13
            v = RNG.normal(size=(times, length, 3, 3)); v /= np.linalg.norm(v)
            eps = .0008
            second = (slab_action(qexp(eps*v), geometry)+slab_action(qexp(-eps*v), geometry))/eps**2
            quadratic = np.sum(v.reshape(-1, 3)*(precision0@v.reshape(-1, 3)))
            variations.append(abs(second-quadratic))
        assert max(differences) < 2e-12 and min(margins) >= -2e-12
        assert min(near_margins) >= -2e-12 and max(variations) < 2e-6
        rows.append(dict(kind='complete_T2_T3_original_action_and_global_regret', length=length,
                         free_times=times, free_links=3*length*times,
                         temporal_Dirichlet_eigenvalue=float(lam), global_regret_coefficient=float(f),
                         original_action_identity_error=max(differences),
                         original_second_variation_error=max(variations),
                         minimum_global_regret_margin=min(margins),
                         minimum_nearflat_global_regret_margin=min(near_margins)))
    for length, times in ((3, 2), (6, 3)):
        h = slab_precision(length, times)
        lam = 2-2*np.cos(np.pi/(times+1)); f = lam-.5
        cut_values, comparisons = [], []
        for cut in range(1, length):
            x = np.array([t*3*length+3*i+mu for t in range(times) for i in range(cut) for mu in range(3)])
            z = np.array([i for i in range(len(h)) if i not in set(x)])
            ax, az, cross = h[np.ix_(x, x)], h[np.ix_(z, z)], h[np.ix_(x, z)]
            regret = np.block([[ax, 2*cross], [2*cross.T, az]])
            minimum = float(linalg.eigvalsh(regret)[0])
            assert minimum >= f-2e-12
            singular = linalg.svdvals(invsqrt(ax)@cross@invsqrt(az))
            assert singular[0] <= .5-f/40+2e-12
            assert np.sum(singular > 1e-10) <= 2*times
            hs = float(np.exp(-1.5*np.sum(np.log1p(-singular**2))))
            assert hs <= (4/3)**(3*times)+2e-12
            cut_values.append(float(singular[0])); comparisons.append(minimum)
        rows.append(dict(kind='T2_T3_full_gaussian_comparison_not_only_radial', length=length,
                         free_times=times, maximum_canonical_correlation=max(cut_values),
                         sharp_uniform_upper=float(.5-f/40),
                         minimum_comparison_hessian_eigenvalue=min(comparisons),
                         complete_color_cross_rank_bound=6*times,
                         full_HS_upper_bound=float((4/3)**(3*times))))
    for length, times, m0, logbeta in ((2, 3, 0., 4000.), (2, 3, .1, 20000.)):
        n = length*times; d = 9*n
        lam = 2-2*np.cos(np.pi/(times+1)); f = lam-.5; kappa = 1+lam
        c, b = kappa/np.pi**2, f/np.pi**2
        v = 14*np.sqrt(3*n)*m0; r2 = logbeta/b
        u2 = ((1176*n/kappa)*m0*m0+d*np.log(40/c)+20*r2+2*v*np.sqrt(r2)+4*logbeta)/c
        log_t = special.logsumexp([np.log(9*m0*u2+12*u2**1.5)-logbeta/2,
                                   np.log(u2)-logbeta])
        assert log_t < -20 and np.log(u2) <= logbeta
        log_nu = special.logsumexp([log_t-np.log1p(-np.exp(log_t)), np.log(2)-2*logbeta])
        log_prefactor = (1.5*n*np.log(12*np.exp(10)/(2*np.pi**2))
                         +(294*n/f)*m0*m0+(d/4)*np.log(2*np.pi/b))
        assert log_prefactor < (31+3528*m0*m0)*n
        assert n <= logbeta/(8*(31+3528*m0*m0))
        log_error = special.logsumexp([
            np.log(2)+3*times*np.log(4/3)+log_nu-np.log1p(-np.exp(log_nu)),
            np.log(2)+log_prefactor-logbeta/4])
        assert log_error < np.log(1/6)
        rows.append(dict(kind='T3_explicit_full_kernel_error_in_growing_window', length=length,
                         free_times=times, nearflat_radius_coefficient=m0, log_beta=logbeta,
                         log_operator_error_upper=float(log_error),
                         log_nonlinear_tail_prefactor=float(log_prefactor),
                         actual_R2_time_thickness_retained=True))
    return rows


def main():
    rows = (original_word_checks()+regret_checks()+gaussian_checks()
            +quantitative_checks()+markov_isometry_checks()+slab_extension_checks())
    assert len(rows) == 31
    result = dict(status='PASS', high_level_checks=len(rows), checks=rows,
                  continuous_nonlinear_theorem_proved_in_companion_note=True,
                  all_collar_or_arbitrary_length_uniformity_claimed=False,
                  physical_continuum_mass_gap_proved=False)
    path = ROOT/'tmp/ym-spatial-overlap-refinement-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=len(rows), output=str(path))))


if __name__ == '__main__':
    main()
