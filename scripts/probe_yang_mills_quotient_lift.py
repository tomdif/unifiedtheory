#!/usr/bin/env python3
"""Check a new frozen inverse on block-forest quotient coordinates.

The predictor is the original full-alias predictor. This auxiliary inverse
differs from projecting the old frozen inverse. The universal inequalities
are analytic arguments in external/yang_mills/README.md; samples only check
their algebra. No mass gap, typical-field coverage, or new Lean proof.
"""
import functools
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np

from probe_yang_mills_lift_volume import alias_matrices

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
ENERGY_CONSTANT = 3/(16*math.pi**2*math.log(1024)*64**3)


@functools.lru_cache(None)
def forest(length):
    vertices = np.array(list(itertools.product(range(length), repeat=4)))
    mask = np.zeros((length,)*4+(4,), bool)
    for axis in range(4):
        at = (0,)*axis+(slice(0, length-1),)+(slice(None),)*(3-axis)+(axis,)
        mask[at] = True
    return vertices, mask.reshape(-1), np.flatnonzero(~mask.reshape(-1))


def integrate_tree(links, length):
    field = links.reshape((length,)*4+(4, -1))
    potential = np.zeros((length,)*4+(links.shape[-1],), complex)
    for axis in reversed(range(4)):
        for n in range(1, length):
            parent = (0,)*axis+(n-1,)+(slice(None),)*(3-axis)
            child = (0,)*axis+(n,)+(slice(None),)*(3-axis)
            potential[child] = potential[parent]+field[parent+(axis, slice(None))]
    return potential


def gradient(potential, k, length):
    result = []
    for axis in range(4):
        value = np.roll(potential, -1, axis=axis).copy()
        at = (slice(None),)*axis+(length-1,)+(slice(None),)*(3-axis)
        value[at] *= np.exp(1j*k[axis])
        result.append(value-potential)
    return np.stack(result, axis=-2).reshape(4*length**4, -1)


def to_cell(alias_rows, k, length):
    vertices = forest(length)[0]
    phase = np.exp(-1j*(vertices@np.asarray(k))/length).reshape((length,)*4)
    raw = alias_rows.reshape((len(alias_rows),)+(length,)*4+(4,))
    return (np.fft.fftn(raw, axes=(1, 2, 3, 4), norm='ortho')
            * phase[None, ..., None]).reshape(len(alias_rows), -1)


def geometry(k, length, depth):
    vertices, _, off = forest(length)
    _, x, xp, xpp, *_ = alias_matrices(np.asarray(k)[None, :], length, depth)
    b, first, second = [to_cell(v[0], k, length) for v in (x, xp, xpp)]
    position = np.repeat(vertices[:, 0], 4)
    c = (position+np.tile([1., 0., 0., 0.], length**4))[off]
    a = b[:, off]
    ap = (first-1j*b*position)[:, off]  # L partial_k0, including the cell basis
    app = (second-2j*first*position-b*position**2)[:, off]
    u, singular, rows = np.linalg.svd(a, full_matrices=False)
    inverse = (rows.conj().T/singular)@u.conj().T
    horizontal = (u.conj().T@ap)/singular[:, None]
    horizontal -= (horizontal@rows.conj().T)@rows
    commutator_half = rows*c
    commutator_half -= (commutator_half@rows.conj().T)@rows
    surplus = 8*(np.sum(abs(horizontal)**2)
                 + np.sum(horizontal*commutator_half.conj()).imag)
    p1, p2 = ap@inverse, app@inverse
    curvature = -8*np.trace(p2-p1@p1+1j*((ap*c)@inverse-p1@((a*c)@inverse))).real
    gp = ap@a.conj().T+a@ap.conj().T
    gpp = app@a.conj().T+2*ap@ap.conj().T+a@app.conj().T
    whiten = lambda v: (u.conj().T@v@u)/singular[:, None]/singular[None, :]
    h1, h2 = whiten(gp), whiten(gpp)
    determinant = -4*np.trace(h2-h1@h1).real
    return dict(b=b, a=a, ap=ap, app=app, inverse=inverse, rows=rows, c=c,
                curvature=float(curvature), surplus=float(surplus),
                determinant=float(determinant),
                projector_energy=float(2*np.sum(abs(horizontal)**2)))


def algebra_checks():
    rng = np.random.default_rng(2026111415)
    results = []
    for (length, depth), k in itertools.product(
            [(3, 4), (3, 8), (5, 4)], [[0., 0., 0., 0.], [.3, .5, -.7, .9], [2.9, .02, -.01, .04]]):
        data = geometry(k, length, depth)
        _, tree, off = forest(length)
        links = rng.normal(size=(4*length**4, 3))+1j*rng.normal(size=(4*length**4, 3))
        potential = integrate_tree(links, length)
        grad = gradient(potential, k, length)
        projected = links-grad
        errors = dict(tree_zero=float(abs(projected[tree]).max()),
                      tree_left_inverse=float(abs(integrate_tree(grad, length)-potential).max()),
                      original_ward=float(abs(data['b']@grad).max()),
                      quotient_factorization=float(abs(data['b']@links-data['a']@projected[off]).max()),
                      quotient_right_inverse=float(abs(data['a']@data['inverse']-np.eye(4)).max()))
        assert sum(tree) == length**4-1 and len(off) == 3*length**4+1
        assert max(errors.values()) < 1e-9
        scale = 1+abs(data['curvature'])+abs(data['determinant'])+abs(data['surplus'])
        identity = abs(data['curvature']-data['determinant']-data['surplus'])/scale
        assert identity < 1e-9
        def divergence(angle):
            shifted = np.asarray(k)+np.array([2*length*angle, 0., 0., 0.])
            d = geometry(shifted, length, depth)
            inverse = data['inverse']@np.linalg.inv(d['a']@data['inverse'])
            return -4*np.trace((d['ap']+1j*d['a']*d['c'])@inverse).real
        h = 1e-5
        d1 = (divergence(h)-divergence(-h))/(2*h)
        d2 = (divergence(h/2)-divergence(-h/2))/h
        fd = (4*d2-d1)/3
        fd_error = abs(fd-data['curvature'])/(1+abs(data['curvature']))
        assert fd_error < 2e-6
        periodic = geometry(np.asarray(k)+np.array([2*np.pi, 0., 0., 0.]), length, depth)
        periodic_error = float(np.linalg.norm(data['a']-periodic['a'])/(1+np.linalg.norm(data['a'])))
        assert periodic_error < 1e-11
        assert data['surplus'] >= 2*data['projector_energy']-4*length**2-1e-7*scale
        results.append(dict(block_length=length, rolls=depth, mode=list(k), errors=errors,
                            curvature=data['curvature'], surplus=data['surplus'],
                            determinant_derivative=data['determinant'],
                            decomposition_relative_error=identity, divergence_fd_relative_error=fd_error,
                            periodic_symbol_relative_error=periodic_error,
                            all_fine_aliases_retained=True))
    return results


def fourier_sum(rows, c, length):
    """FFT the projector in row chunks, avoiding a full points x links^2 tensor."""
    count, _, links = rows.shape
    n = np.rint(np.fft.fftfreq(count)*count).astype(int)
    total = 0.
    minimum = math.inf
    for start in range(0, links, 8):
        end = min(start+8, links)
        projector = rows[:, :, start:end].conj().transpose(0, 2, 1)@rows
        coefficients = np.fft.fft(projector, axis=0)/count
        ln = length*n[:, None, None]
        weight = 4*ln*(ln-(c[start:end, None]-c[None, :]))
        minimum = min(minimum, float(weight.min()))
        total += float(np.sum(weight*abs(coefficients)**2))
    assert minimum >= 0
    return total


def periodic_checks():
    results = []
    for depth, transverse in itertools.product([4, 8], [[.5, -.7, .9], [0., 0., 0.]]):
        refinements = []
        for count in [128, 256, 512]:
            values = [geometry([k0, *transverse], 3, depth) for k0 in 2*np.pi*np.arange(count)/count]
            spectral = fourier_sum(np.array([v['rows'] for v in values]), values[0]['c'], 3)
            direct = float(np.mean([v['surplus'] for v in values]))
            determinant = float(np.mean([v['determinant'] for v in values]))
            refinements.append(dict(points=count, nonnegative_fourier_sum=spectral,
                                    surplus_integral_estimate=direct,
                                    determinant_derivative_integral_estimate=determinant,
                                    parseval_relative_error=abs(direct-spectral)/(1+abs(direct))))
        assert refinements[-1]['parseval_relative_error'] < 2e-7
        assert abs(refinements[-1]['determinant_derivative_integral_estimate']) < 2e-6
        results.append(dict(block_length=3, rolls=depth, transverse_mode=transverse,
                            refinements=refinements, finite_sampling_not_a_universal_certificate=True))
    return results


def rational_checks():
    far = 2*Fraction(4, 7)**64*(1+Fraction(11, 8*63))
    transverse = 2*Fraction(11, 21)**64*(1+Fraction(3, 4*63))
    mass = (1+Fraction(1, 2**20)+Fraction(1, 2**24))*(1+Fraction(1, 2**24))**3-1
    contrast = 3-Fraction(3, 256)-Fraction(3, 100)-(1+Fraction(1, 3)+Fraction(3, 100))
    assert far < Fraction(1, 2**24) and transverse < Fraction(1, 2**24)
    assert mass < Fraction(1, 2**19) and 3*mass < Fraction(1, 400**2)
    assert Fraction(3, 397) < Fraction(1, 100) and contrast > Fraction(3, 2)
    # h < 1/100 from pi < 22/7, log(1024)=10 log(2) < 7 and J >= 4096.
    assert Fraction(22, 4096) < Fraction(1, 100)
    assert Fraction(10*9, 40**2*7*3) < Fraction(1, 16**2)
    assert Fraction(2, 7)+Fraction(1, 50) < Fraction(1, 3)
    return dict(far_tail_rational=str(far), transverse_tail_rational=str(transverse),
                total_relative_alias_mass_rational=str(mass),
                endpoint_trace_contrast_lower_bound_rational=str(contrast),
                projector_energy_constant=ENERGY_CONSTANT,
                sufficient_roll_threshold=max(4096, math.ceil(4/ENERGY_CONSTANT)),
                threshold_is_conservative_not_a_practical_onset=True)


def physical_endpoint(k, length, depth):
    """Stable three-row calculation, never invert an underflowed deep-J Gram.

    The original frame term is killed by the three output rows orthogonal
    to the coarse gradient. The fourth row is allowed arbitrary orientation
    in the analytic contrast estimate; it is not numerically approximated.
    """
    vertices, _, off = forest(length)
    aliases = vertices
    q = (np.asarray(k)+2*np.pi*aliases)/length
    q = (q+np.pi) % (2*np.pi)-np.pi
    dc = np.expm1(1j*np.asarray(k))
    transverse = np.linalg.svd(dc[:, None], full_matrices=True)[0][:, 1:].conj().T
    centers = np.arange(length)-(length-1)/2
    roll = np.mean(np.cos(q[:, :, None]*centers), axis=-1)
    log_weight = depth*np.log(np.maximum(abs(roll), 1e-300)).sum(axis=1)
    main = int(np.argmax(log_weight))
    relative = np.prod(np.sign(roll), axis=1)**depth*np.exp(log_weight-log_weight[main])
    segments = np.exp(1j*q[:, :, None]*np.arange(length)).sum(axis=-1)/length
    physical = transverse[:, None, :]*segments[None, :, :]*relative[None, :, None]
    main_only = np.zeros_like(physical)
    main_only[:, main] = physical[:, main]
    actual = to_cell(physical.reshape(3, -1), k, length)[:, off]
    leading = to_cell(main_only.reshape(3, -1), k, length)[:, off]
    rows = np.linalg.svd(actual, full_matrices=False)[2]
    lead_singular = np.linalg.svd(leading, compute_uv=False)
    tail = float(np.linalg.norm(actual-leading))
    assert lead_singular[-1] > 1/3 and tail < 1/400
    return rows, dict(minimum_main_singular_value=float(lead_singular[-1]),
                      tail_frobenius_norm=tail, relative_alias_mass=float(np.sum(np.delete(relative, main)**2)),
                      dominant_alias=aliases[main].tolist())


def endpoint_checks():
    results = []
    for (length, depth), transverse in itertools.product(
            [(3, 4096), (3, 4097), (5, 4096), (11, 8192)], [[0., 0., 0.], [np.pi/64]*3]):
        vertices, _, off = forest(length)
        h = np.pi*np.log(1024)/depth
        kminus = np.array([np.pi-h, *transverse])
        carrier = np.exp(-1j*(vertices@kminus)/length)
        test = np.zeros((3, 4*length**4), complex)
        for axis in range(1, 4):
            test[axis-1, axis::4] = carrier
        test = test[:, off]
        test /= np.linalg.norm(test, axis=1)[:, None]
        endpoints = []
        traces = []
        for sign in [-1, 1]:
            rows, detail = physical_endpoint([np.pi+sign*h, *transverse], length, depth)
            trace = float(np.sum(abs(test@rows.conj().T)**2))
            traces.append(trace)
            endpoints.append(dict(sign=sign, test_physical_projector_trace=trace, **detail))
        contrast = traces[0]-traces[1]-1  # Worst possible contribution of the fourth row.
        assert contrast > 1.5
        results.append(dict(block_length=length, rolls=depth, transverse_mode=list(transverse),
                            half_transition_width=h, endpoints=endpoints,
                            rank_one_robust_trace_contrast=contrast,
                            deep_full_gram_not_numerically_inverted=True,
                            exact_physical_rows_of_original_predictor=True))
    return results


def main():
    groups = dict(quotient_algebra=algebra_checks(), periodic_fourier_identity=periodic_checks(),
                  rational_constants=[rational_checks()], deep_alias_endpoints=endpoint_checks())
    local = ['scripts/probe_yang_mills_quotient_lift.py', 'scripts/probe_yang_mills_lift_volume.py',
             'scripts/probe_yang_mills_volume_growth.py', 'scripts/probe_yang_mills_calendar_lift.py',
             'scripts/probe_yang_mills_pointwise_lift.py', 'scripts/probe_yang_mills_gauge_selection.py']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/History.lean', 'YM/RG/Block.lean', 'YM/Branch/Predict.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='quotient_lift_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  new_auxiliary_inverse_uses_original_predictor=True,
                  original_lift_definitions_preserved=True,
                  integrated_quotient_volume_nonnegative_analytic=True,
                  eventual_quotient_volume_lower_bound_analytic=True,
                  actual_quotient_posterior_change_of_variables_analytic=True,
                  projected_original_frozen_inverse_sign_proved=False,
                  typical_retained_background_coverage_proved=False,
                  original_selected_history_constructed=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_quotient_lift_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()}, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
