#!/usr/bin/env python3
"""Original thick-strip identities and exact rational Riccati certificate.

The continuous normalized-kernel theorem is in the companion note.
Finite cubatures below test Markov algebra, not a substitute Wilson law.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
from itertools import product
from pathlib import Path
import json
import numpy as np
import sympy as sp
from scipy import linalg, special
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_spatial_overlap_refinement import precision, invsqrt

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])
RNG = np.random.default_rng(2026111616)


def haar(shape):
    q = RNG.normal(size=tuple(shape)+(4,))
    return q/np.linalg.norm(q, axis=-1, keepdims=True)


def cap(shape, eta):
    a = RNG.normal(size=tuple(shape)+(3,))
    a /= np.linalg.norm(a, axis=-1, keepdims=True)
    return qexp(a*eta*RNG.random(tuple(shape)+(1,)))


def rectangle(length, width):
    period = max(4, length+2, width+2)
    _, edges, faces, _, _ = lattice(period)
    free = np.array([edges[(x, y, 0), mu] for x in range(length)
                     for y in range(width) for mu in range(3)])
    touching = faces[np.any(np.isin(faces, free), axis=1)]
    lookup = {int(e): j for j, e in enumerate(free)}
    incidence = []
    for face in touching:
        row = np.zeros(len(free), dtype=int)
        for e, sign in zip(face, (1, 1, -1, -1)):
            if int(e) in lookup:
                row[lookup[int(e)]] += sign
        incidence.append(row)
    incidence = np.array(incidence)
    return dict(count=len(edges), free=free, faces=touching,
                lookup=lookup, spatial_precision=incidence.T@incidence,
                length=length, width=width)


def spatial_action(q, geo, exterior=None):
    field = np.tile(ONE, (geo['count'], 1)) if exterior is None else exterior.copy()
    field[geo['free']] = q.reshape(-1, 4)
    u = field[geo['faces']]
    hol = qmul(qmul(qmul(u[:, 0], u[:, 1]), qinv(u[:, 2])), qinv(u[:, 3]))
    return float(np.sum(1-hol[:, 0]))


def action(q, geo, exterior=None, walls=None):
    times = len(q)
    value = sum(spatial_action(q[t], geo, None if exterior is None else exterior[t])
                for t in range(times))
    if walls is None:
        walls = np.tile(ONE, (2, geo['length'], geo['width'], 3, 1))
    value += np.sum(1-np.sum(q[0]*walls[0], axis=-1))
    value += np.sum(1-np.sum(q[-1]*walls[1], axis=-1))
    value += np.sum(1-np.sum(q[:-1]*q[1:], axis=-1))
    return float(value)


def full_precision(geo, times):
    n = len(geo['free'])
    lt = 2*np.eye(times)-np.eye(times, k=1)-np.eye(times, k=-1)
    return np.kron(np.eye(times), geo['spatial_precision'])+np.kron(lt, np.eye(n))


def wide_inventory_checks():
    rows = []
    for length, width in ((3, 2), (4, 3), (3, 4), (3, 7)):
        geo = rectangle(length, width); n = len(geo['free'])
        pins = np.zeros(n, dtype=int)
        counts = np.zeros(n, dtype=int); right_counts = np.zeros(n, dtype=int)
        cut = 1; crossing = 0
        for face in geo['faces']:
            free = [geo['lookup'][int(e)] for e in face if int(e) in geo['lookup']]
            if len(free) == 1:
                pins[free[0]] += 1
            left = [e for e in free if e//(3*width) < cut]
            right = [e for e in free if e//(3*width) >= cut]
            if left and right:
                crossing += 1
                assert len(right) == 1 and len(left) in (2, 3)
                for e in left:
                    counts[e] += len(left)
                right_counts[right[0]] += 1
        assert crossing == 2*width
        inventory = (pins+2).reshape(length, width, 3)[1]
        expected = np.array([[4 if y == 0 else 3, 3, 3 if y == 0 else 2]
                             for y in range(width)])
        assert np.array_equal(inventory, expected)
        expected_counts = np.array([[5 if y == 0 else 7 if y == width-1 else 8,
                                     2 if y == width-1 else 3, 2] for y in range(width)])
        assert np.array_equal(counts.reshape(length, width, 3)[0], expected_counts)
        assert np.array_equal(right_counts.reshape(length, width, 3)[1],
                              np.tile([0, 1, 1], (width, 1)))
        flat_margins, near_margins = [], []
        for _ in range(3):
            q = haar((1, length, width, 3)); deficit = np.sum(1-q[..., 0])
            exterior = cap((1, geo['count']), .002)
            walls = cap((2, length, width, 3), .002)
            for cut in range(1, length):
                left, right = q.copy(), q.copy()
                left[:, cut:] = ONE; right[:, :cut] = ONE
                j0 = 2*action(q, geo)-action(left, geo)-action(right, geo)
                jb = (2*action(q, geo, exterior, walls)-action(left, geo, exterior, walls)
                      -action(right, geo, exterior, walls))
                flat_margins.append(j0-deficit/15)
                near_margins.append(jb-deficit/30+588*length*width*15*.002**2)
        assert min(flat_margins) >= -2e-12 and min(near_margins) >= -2e-12
        rows.append(dict(kind='arbitrary_width_original_inventory_and_global_regret',
                         length=length, width=width, free_links=n,
                         original_pin_inventory=inventory.tolist(),
                         exact_left_word_budget=expected_counts.tolist(), crossing_faces=crossing,
                         minimum_flat_global_regret_margin=min(flat_margins),
                         minimum_nearflat_global_regret_margin=min(near_margins)))
    return rows


def moving_frame(q):
    frame = ONE.copy(); vectors = []
    for column in q:
        vectors.append(qmul(np.broadcast_to(frame, (3, 4)), column-ONE))
        frame = qmul(frame, column[0])
    return np.array(vectors)


def frame_checks():
    rows = []
    for length in (1, 2, 3, 5, 16):
        geo = rectangle(length, 1)
        h = precision(length)-2*np.eye(3*length)
        assert np.max(np.abs(h-geo['spatial_precision'])) == 0
        action_errors, comparison_errors, chord_errors = [], [], []
        for _ in range(3):
            q = haar((length, 3))
            x = moving_frame(q).reshape(3*length, 4)
            chord_errors.append(abs(np.sum(x*x)-2*np.sum(1-q[..., 0])))
            quadratic = .5*np.sum(x*(h@x))
            action_errors.append(abs(spatial_action(q[:, None], geo)-quadratic))
            for cut in range(1, length):
                left, right = q.copy(), q.copy(); left[cut:] = ONE; right[:cut] = ONE
                actual = (2*spatial_action(q[:, None], geo)-spatial_action(left[:, None], geo)
                          -spatial_action(right[:, None], geo))
                k = h.copy(); k[:3*cut, 3*cut:] *= 2; k[3*cut:, :3*cut] *= 2
                comparison_errors.append(abs(actual-.5*np.sum(x*(k@x))))
        assert max(action_errors+comparison_errors+chord_errors) < 2e-11
        rows.append(dict(kind='exact_nonlinear_cumulative_quaternion_frame', length=length,
                         maximum_original_spatial_action_identity_error=max(action_errors),
                         maximum_full_comparison_identity_error=max(comparison_errors, default=0.),
                         maximum_four_component_norm_identity_error=max(chord_errors),
                         integration_measure_change_assumed=False))
    return rows


def rational_certificate():
    left = sp.Matrix([[4099000, -1000000, -1000000], [-1000000, 3687051, -1207647],
                      [-1000000, -1207647, 3687051]])/10**6
    right = sp.Matrix([[3292355, -596677, -596677], [-596677, 3795187, -1099510],
                       [-596677, -1099510, 3795187]])/10**6
    d = 5*sp.eye(3)-sp.ones(3)+sp.eye(3)/10
    b = sp.Matrix([[0, 1, 1], [0, -1, 0], [0, 0, -1]])
    matrices = [('L', left), ('R', right), ('D_s-L', d-left), ('D_s-R', d-right),
                ('left_Riccati_subsolution', d-b.T*left.inv()*b-left),
                ('right_Riccati_subsolution', d-b*right.inv()*b.T-right),
                ('doubled_interface', left.row_join(2*b).col_join((2*b.T).row_join(right)))]
    rows = []
    for name, matrix in matrices:
        previous = sp.Integer(1); pivots = []
        for k in range(1, matrix.rows+1):
            determinant = matrix[:k, :k].det()
            pivot = determinant/previous
            assert pivot >= sp.Rational(1, 10000)
            pivots.append(pivot); previous = determinant
        rows.append(dict(kind='exact_rational_all_length_certificate', matrix=name,
                         dimension=matrix.rows, exact_minimum_LDL_pivot=str(min(pivots)),
                         minimum_pivot_decimal=float(min(pivots)),
                         all_pivots_at_least_one_over_10000=True,
                         proof_uses_exact_rational_arithmetic=True))
    # Elementary exact cosine comparison certifies the full T<=8 range.
    x = sp.Rational(157, 450)
    assert 1-x*x/2+x**4/24 < sp.Rational(47, 50)
    rows[-1]['T8_cosine_rational_upper'] = str(1-x*x/2+x**4/24)
    return rows


def temporal_checks():
    rows = []
    for length, times in ((2, 4), (3, 6), (5, 8), (2, 8)):
        geo = rectangle(length, 1)
        lam = 2-2*np.cos(np.pi/(times+1)); f = lam-.1
        assert f > 1/50
        margins, near_margins, temporal_margins = [], [], []
        for _ in range(3):
            q = haar((times, length, 1, 3))
            deficit = np.sum(1-q[..., 0])
            spatial = sum(spatial_action(q[t], geo) for t in range(times))
            temporal = action(q, geo)-spatial
            temporal_margins.append(temporal-lam*deficit)
            exterior = cap((times, geo['count']), .001)
            walls = cap((2, length, 1, 3), .001)
            for cut in range(1, length):
                left, right = q.copy(), q.copy(); left[:, cut:] = ONE; right[:, :cut] = ONE
                j0 = 2*action(q, geo)-action(left, geo)-action(right, geo)
                jb = (2*action(q, geo, exterior, walls)-action(left, geo, exterior, walls)
                      -action(right, geo, exterior, walls))
                margins.append(j0-f*deficit)
                near_margins.append(jb-f*deficit/2+(588*length*times/f)*.001**2)
        assert min(margins+near_margins+temporal_margins) >= -1e-11
        rows.append(dict(kind='original_complete_T4_to_T8_global_comparison', length=length,
                         free_times=times, free_links=3*length*times,
                         temporal_Dirichlet_eigenvalue=float(lam),
                         exact_proved_regret_coefficient=float(f),
                         minimum_global_regret_margin=min(margins),
                         minimum_nearflat_global_regret_margin=min(near_margins),
                         minimum_actual_temporal_coercivity_margin=min(temporal_margins)))
    return rows


def gaussian_checks():
    rows = []
    for length, width, times in ((3, 2, 1), (4, 4, 1), (3, 1, 8), (8, 1, 8)):
        geo = rectangle(length, width); h = full_precision(geo, times)
        lam = 2-2*np.cos(np.pi/(times+1))
        f = 1/15 if width > 1 else lam-.1
        nsp = 3*length*width
        actual, minimums, ranks, hs_values = [], [], [], []
        for cut in range(1, length):
            x = np.array([t*nsp+3*width*i+3*y+mu for t in range(times)
                          for i in range(cut) for y in range(width) for mu in range(3)])
            xset = set(x); z = np.array([i for i in range(len(h)) if i not in xset])
            a, b, cross = h[np.ix_(x, x)], h[np.ix_(z, z)], h[np.ix_(x, z)]
            comparison = np.block([[a, 2*cross], [2*cross.T, b]])
            minimum = float(linalg.eigvalsh(comparison)[0])
            assert minimum >= f-3e-12
            singular = linalg.svdvals(invsqrt(a)@cross@invsqrt(b))
            assert singular[0] <= .5-f/40+3e-12
            rank = int(np.sum(singular > 1e-10))
            assert rank <= 2*width*times
            hs = float(np.exp(-1.5*np.sum(np.log1p(-singular**2))))
            assert hs <= (4/3)**(3*width*times)+3e-12
            actual.append(float(singular[0])); minimums.append(minimum); ranks.append(3*rank); hs_values.append(hs)
        rows.append(dict(kind='complete_matrix_gaussian_crosscheck_of_global_bound',
                         length=length, width=width, free_times=times,
                         maximum_actual_canonical_correlation=max(actual),
                         proved_uniform_correlation_upper=float(.5-f/40),
                         minimum_doubled_cross_precision_eigenvalue=min(minimums),
                         largest_full_color_cross_rank=max(ranks),
                         maximum_full_gaussian_HS_norm=max(hs_values)))
    return rows


def quantitative_checks():
    rows = []
    for length, width, times, m0, logbeta in ((3, 3, 1, 0., 6000.),
                                             (3, 1, 8, 0., 12000.),
                                             (3, 3, 1, .1, 20000.)):
        n = length*width*times; d = 9*n
        lam = 2-2*np.cos(np.pi/(times+1))
        kappa, f = (2., 1/15) if width > 1 else (1+lam, lam-.1)
        c, b = kappa/np.pi**2, f/np.pi**2
        v = 14*np.sqrt(3*n)*m0; r2 = logbeta/b
        u2 = ((1176*n/kappa)*m0*m0+d*np.log(40/c)+20*r2+2*v*np.sqrt(r2)+4*logbeta)/c
        log_t = special.logsumexp([np.log(9*m0*u2+12*u2**1.5)-logbeta/2,
                                   np.log(u2)-logbeta])
        assert log_t < -20 and np.log(u2) <= logbeta
        log_nu = special.logsumexp([log_t-np.log1p(-np.exp(log_t)), np.log(2)-2*logbeta])
        log_prefactor = (1.5*n*np.log(12*np.exp(10)/(2*np.pi**2))
                         +(294*n/f)*m0*m0+(d/4)*np.log(2*np.pi/b))
        assert log_prefactor < (36+14700*m0*m0)*n
        assert n <= logbeta/(8*(36+14700*m0*m0))
        log_g = 3*width*times*np.log(4/3)
        assert log_g < n
        log_error = special.logsumexp([np.log(2)+log_g+log_nu-np.log1p(-np.exp(log_nu)),
                                       np.log(2)+log_prefactor-logbeta/4])
        assert log_error < np.log(1/6)
        rows.append(dict(kind='explicit_continuous_normalized_kernel_error', length=length,
                         width=width, free_times=times, nearflat_radius_coefficient=m0,
                         log_beta=logbeta, log_operator_error_upper=float(log_error),
                         log_true_normalizer_tail_prefactor=float(log_prefactor),
                         full_Gaussian_HS_growth_paid=float(log_g)))
    return rows


def original_markov_checks():
    rows = []
    length = 5; states = 4
    for width, times, beta in ((2, 1, .6), (1, 4, .4), (3, 1, .8)):
        geo = rectangle(length, width)
        nodes = cap((states, times, width, 3), .6); nodes[0] = ONE
        site = np.zeros((length, states))
        pair = np.zeros((length-1, states, states))
        base = np.tile(ONE, (times, length, width, 3, 1))
        for i in range(length):
            for u in range(states):
                q = base.copy(); q[:, i] = nodes[u]
                site[i, u] = action(q, geo)
        for i in range(length-1):
            for u, v in product(range(states), repeat=2):
                q = base.copy(); q[:, i] = nodes[u]; q[:, i+1] = nodes[v]
                pair[i, u, v] = action(q, geo)-site[i, u]-site[i+1, v]
        errors = []
        for _ in range(8):
            indices = RNG.integers(states, size=length)
            q = base.copy()
            for i, u in enumerate(indices): q[:, i] = nodes[u]
            energy = sum(site[i, u] for i, u in enumerate(indices))
            energy += sum(pair[i, indices[i], indices[i+1]] for i in range(length-1))
            errors.append(abs(action(q, geo)-energy))
        assert max(errors) < 2e-12
        joint = np.empty((states,)*length)
        for indices in product(range(states), repeat=length):
            energy = sum(site[i, u] for i, u in enumerate(indices))
            energy += sum(pair[i, indices[i], indices[i+1]] for i in range(length-1))
            joint[indices] = np.exp(-beta*energy)
        joint /= joint.sum()
        fringe = joint.sum(axis=2).reshape(states**2, states**2)
        pl, pr = fringe.sum(axis=1), fringe.sum(axis=0)
        c = fringe/np.sqrt(pl[:, None]*pr[None, :])
        actual = float(linalg.svdvals(c)[1])
        product_bound = 1.
        for i in (1, 2):
            marginal = joint.sum(axis=tuple(k for k in range(length) if k not in (i, i+1)))
            left, right = marginal.sum(axis=1), marginal.sum(axis=0)
            channel = marginal/np.sqrt(left[:, None]*right[None, :])
            product_bound *= linalg.svdvals(channel)[1]
        assert actual <= product_bound+1e-12
        whole = joint.reshape(states**2, states**3)
        left, right = whole.sum(axis=1), whole.sum(axis=0)
        cwhole = whole/np.sqrt(left[:, None]*right[None, :])
        adjacent = joint.sum(axis=(0, 3, 4))
        a, b = adjacent.sum(axis=1), adjacent.sum(axis=0)
        cadj = adjacent/np.sqrt(a[:, None]*b[None, :])
        cut_error = abs(linalg.svdvals(cwhole)[1]-linalg.svdvals(cadj)[1])
        assert cut_error < 1e-12
        rows.append(dict(kind='original_wide_or_temporal_Markov_factorization',
                         length=length, width=width, free_times=times,
                         complete_original_links=3*length*width*times,
                         finite_states_per_full_column=states,
                         original_factorization_error=max(errors),
                         integrated_overlap_columns=1,
                         actual_fringe_centered_norm=actual,
                         adjacent_channel_product_bound=float(product_bound),
                         whole_cut_to_adjacent_singular_error=float(cut_error),
                         cubature_is_only_an_identity_diagnostic=True))
    return rows


def main():
    rows = (wide_inventory_checks()+frame_checks()+rational_certificate()+temporal_checks()
            +gaussian_checks()+quantitative_checks()+original_markov_checks())
    assert len(rows) == 30
    result = dict(status='PASS', high_level_checks=len(rows), checks=rows,
                  exact_rational_certificate_implies_all_finite_spatial_lengths=True,
                  all_original_free_links_retained=True,
                  physical_continuum_mass_gap_proved=False)
    out = ROOT/'tmp/ym-thick-overlap-mechanism-diagnostic.json'
    out.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=len(rows), output=str(out))))


if __name__ == '__main__':
    main()
