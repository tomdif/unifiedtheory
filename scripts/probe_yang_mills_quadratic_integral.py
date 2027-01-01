#!/usr/bin/env python3
"""Explore a comparison Gaussian squared-kernel integral with importance QMC.

This is numerical integration, not an interval proof, finite-volume uniform
bound, or actual Yang--Mills-law estimate. Original route/roll coefficients
are retained. Concentrated proposals include coordinate-plane resonances.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path

import mpmath as mp
import numpy as np
from scipy.stats import qmc

from probe_yang_mills_quadratic_kernel import bilinear_kernel

ROOT = Path(__file__).resolve().parents[1]
MASKS = np.array(list(itertools.product([0, 1], repeat=4)), dtype=int)
FACES = list(itertools.combinations(range(4), 2))


def wrap(x):
    return (x+np.pi) % (2*np.pi)-np.pi


def uniform_characteristic(x, length):
    x = wrap(x)
    return np.sinc(length*x/(2*np.pi))/np.sinc(x/(2*np.pi))


def coefficients(p, length, depth):
    radius = (depth+3)*length
    box = uniform_characteristic(p, 2*radius+1)
    denominator = np.expm1(1j*p)
    assert np.min(np.abs(denominator)) > 0
    out = np.empty((len(p), 4, 16), dtype=complex)
    for axis in range(4):
        others = [i for i in range(4) if i != axis]
        for s, mask in enumerate(MASKS):
            before = [i for i in others if not mask[i]]
            c = np.prod(box[:, before], axis=1)/(4*math.comb(3, len(before)))
            c = -c if mask[axis] else c*box[:, axis]
            out[:, axis, s] = c/denominator[:, axis]
    return out


def batch_kernel(p, q, length, depth):
    cp, cq = coefficients(p, length, depth), coefficients(q, length, depth)
    fp, fq = p[:, None, :]*MASKS[None], q[:, None, :]*MASKS[None]
    pm = np.prod(uniform_characteristic(fp, length)**depth, axis=-1)
    qm = np.prod(uniform_characteristic(fq, length)**depth, axis=-1)
    joint = np.prod(uniform_characteristic(fp[:, :, None, :]+fq[:, None, :, :], length)**depth, axis=-1)
    cov = joint-pm[:, :, None]*qm[:, None, :]
    frame_cov = np.einsum('bms,bst,bnt->bmn', cp, cov, cq, optimize=True)
    p_plane = np.einsum('bms,bs->bm', cp, cov[:, :, -1])
    q_plane = np.einsum('bnt,bt->bn', cq, cov[:, -1, :])
    pp, qq = np.exp(1j*length*p), np.exp(1j*length*q)
    sp = length*uniform_characteristic(p, length)*np.exp(1j*(length-1)*p/2)
    sq = length*uniform_characteristic(q, length)*np.exp(1j*(length-1)*q/2)
    bond = (pp-qq)[:, :, None, None]*frame_cov[:, None]
    for axis in range(4):
        bond[:, axis, :, axis] -= (1+pp[:, axis, None])*sq[:, axis, None]*p_plane
        bond[:, axis, axis, :] += (1+qq[:, axis, None])*sp[:, axis, None]*q_plane
    derivative = np.expm1(1j*length*(p+q))
    return np.stack([derivative[:, i, None, None]*bond[:, j]
                     -derivative[:, j, None, None]*bond[:, i] for i, j in FACES], axis=1)


def high_precision_norm(p, q, length, depth, precision=60):
    """Generic nonzero frequencies; zero coordinates use the older jet code.

    Importance samples have nonzero coordinates almost surely. Arbitrarily
    small nonzero frequencies are recomputed with high precision.
    """
    with mp.workdps(precision):
        p, q = [list(map(mp.mpf, v)) for v in [p, q]]
        radius = (depth+3)*length

        def char(x, width):
            if x == 0:
                return mp.mpf(1)
            return mp.sin(width*x/2)/(width*mp.sin(x/2))

        def weights(v):
            return [mp.fprod(char(v[i]*int(mask[i]), length)**depth for i in range(4)) for mask in MASKS]

        def coeff(v):
            box = [char(x, 2*radius+1) for x in v]
            result = mp.matrix(4, 16)
            for axis in range(4):
                assert v[axis] != 0
                for s, mask in enumerate(MASKS):
                    before = [i for i in range(4) if i != axis and not mask[i]]
                    c = mp.fprod(box[i] for i in before)/(4*math.comb(3, len(before)))
                    c *= -1 if mask[axis] else box[axis]
                    result[axis, s] = c/mp.expm1(1j*v[axis])
            return result

        cp, cq = coeff(p), coeff(q)
        pm, qm = weights(p), weights(q)
        cov = mp.matrix(16, 16)
        for s, first in enumerate(MASKS):
            for t, second in enumerate(MASKS):
                cov[s, t] = mp.fprod(char(p[i]*int(first[i])+q[i]*int(second[i]), length)**depth
                                     for i in range(4))-pm[s]*qm[t]
        c = cp*cov*cq.T
        pe = cp*cov[:, 15]
        qe = cq*cov[15, :].T
        pp, qq = [[mp.exp(1j*length*x) for x in v] for v in [p, q]]
        sp, sq = [[mp.expm1(1j*length*x)/mp.expm1(1j*x) for x in v] for v in [p, q]]
        bond = []
        for axis in range(4):
            k = (pp[axis]-qq[axis])*c
            for m in range(4):
                k[m, axis] -= (1+pp[axis])*sq[axis]*pe[m]
                k[axis, m] += (1+qq[axis])*sp[axis]*qe[m]
            bond.append(k)
        derivative = [mp.expm1(1j*length*(p[i]+q[i])) for i in range(4)]
        return float(sum(abs(derivative[i]*bond[j][m, n]-derivative[j]*bond[i][m, n])**2
                         for i, j in FACES for m in range(4) for n in range(4)))


def kernel_integrand(p, q, length, depth):
    value = np.empty(len(p))
    for start in range(0, len(p), 128):
        stop = min(start+128, len(p))
        d = batch_kernel(p[start:stop], q[start:stop], length, depth)
        value[start:stop] = np.sum(np.abs(d)**2, axis=(1, 2, 3))
    radius = (depth+3)*length
    delicate = np.flatnonzero(np.min(np.abs(np.c_[p, q]), axis=1)*radius < 1e-4)
    for i in delicate:
        value[i] = high_precision_norm(p[i], q[i], length, depth)
    laplace_p = 4*np.sum(np.sin(p/2)**2, axis=1)
    laplace_q = 4*np.sum(np.sin(q/2)**2, axis=1)
    assert np.min(laplace_p*laplace_q) > 0
    return value/(laplace_p*laplace_q), len(delicate)


def cauchy_draw(u, scale):
    return 2*np.arctan(np.tanh(scale/2)*np.tan(np.pi*(u-.5)))


def cauchy_density(x, scale):
    # Density relative to normalized circular Haar measure, not dtheta.
    return np.sinh(scale)/(2*(np.sinh(scale/2)**2+np.sin(x/2)**2))


def proposals(length, depth):
    radius = (depth+3)*length
    small, roll, coarse = 1/radius, 1/(length*np.sqrt(depth)), 1/length
    out = [('uniform',)]
    out += [('infrared', s) for s in [coarse, roll, small]]
    out += [('axis', axis, s, trans) for axis in range(4)
            for s in [small, roll] for trans in [None, coarse]]
    return out


def proposal_draw(u, proposal, length, depth):
    if proposal[0] == 'uniform':
        return (2*np.pi*(u-.5))[:, :4], (2*np.pi*(u-.5))[:, 4:]
    if proposal[0] == 'infrared':
        v = cauchy_draw(u, proposal[1])
        return v[:, :4], v[:, 4:]
    _, axis, scale, trans = proposal
    p = 2*np.pi*(u[:, :4]-.5) if trans is None else cauchy_draw(u[:, :4], trans)
    p[:, axis] = cauchy_draw(u[:, axis], scale)
    beat = cauchy_draw(u[:, 4:], 1/(length*np.sqrt(depth)))
    q = wrap(beat-p)
    q[:, axis] = cauchy_draw(u[:, axis+4], scale)
    return p, q


def proposal_density(p, q, proposal, length, depth):
    if proposal[0] == 'uniform':
        return np.ones(len(p))
    if proposal[0] == 'infrared':
        return np.prod(cauchy_density(np.c_[p, q], proposal[1]), axis=1)
    _, axis, scale, trans = proposal
    other = [i for i in range(4) if i != axis]
    density = cauchy_density(p[:, axis], scale)*cauchy_density(q[:, axis], scale)
    density *= np.prod(cauchy_density(p[:, other]+q[:, other], 1/(length*np.sqrt(depth))), axis=1)
    if trans is not None:
        density *= np.prod(cauchy_density(p[:, other], trans), axis=1)
    return density


def estimate(length, depth, power, seed):
    choices = proposals(length, depth)
    ps, qs = [], []
    for i, choice in enumerate(choices):
        u = qmc.Sobol(8, scramble=True, seed=seed+1009*i).random_base2(power)
        p, q = proposal_draw(u, choice, length, depth)
        ps.append(p); qs.append(q)
    p, q = np.concatenate(ps), np.concatenate(qs)
    density = np.mean([proposal_density(p, q, choice, length, depth) for choice in choices], axis=0)
    integrand, delicate = kernel_integrand(p, q, length, depth)
    contributions = integrand/density
    return dict(integral=float(np.mean(contributions)),
                beta_squared_local_color_summed_second_moment=float(3*np.mean(contributions)),
                proposal_means=np.mean(contributions.reshape(len(choices), -1), axis=1).tolist(),
                maximum_weighted_sample=float(np.max(contributions)),
                high_precision_recomputations=delicate, samples=len(p))


def coefficient_checks():
    rng = np.random.default_rng(2026111326)
    rows = []
    for length, depth in [(3, 4), (5, 8), (15, 16)]:
        p, q = rng.uniform(-2, 2, size=(2, 5, 4))
        result = batch_kernel(p, q, length, depth)
        error = 0.
        for i in range(len(p)):
            _, direct, _ = bilinear_kernel(p[i], q[i], length, depth)
            error = max(error, float(np.max(np.abs(result[i]-direct))))
        assert error < 2e-9
        rows.append(dict(block_length=length, rolls=depth, cases=len(p), coefficient_error=error))
    precision = []
    for factor in [1e-2, 1e-3, 1e-4, 1e-7]:
        length, depth = 3, 16
        radius = (depth+3)*length
        p = np.array([factor/radius, .34, -.47, .61])
        q = np.array([-.7*factor/radius, -.33, .49, -.63])
        high = high_precision_norm(p, q, length, depth)
        low = float(np.sum(np.abs(batch_kernel(p[None], q[None], length, depth))**2))
        relative = abs(high-low)/max(1., abs(high))
        if factor >= 1e-4:
            assert relative < 2e-5
        precision.append(dict(radius_scaled_small_component=factor,
                              high_precision_squared_kernel=high,
                              double_squared_kernel=low, relative_error=relative,
                              fallback_selected=factor < 1e-4))
    return rows, precision


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--power', type=int, default=7)
    parser.add_argument('--replicates', type=int, default=4)
    args = parser.parse_args()
    checked, precision = coefficient_checks()
    results = []
    for length, depth in [(3, 4), (3, 16), (3, 64), (7, 4), (7, 16), (7, 64), (15, 4), (15, 16)]:
        runs = [estimate(length, depth, args.power, 2026111327+100003*k) for k in range(args.replicates)]
        values = [r['integral'] for r in runs]
        row = dict(block_length=length, rolls=depth, runs=runs,
                   integral_mean=float(np.mean(values)),
                   replicate_standard_deviation=float(np.std(values, ddof=1)),
                   replicate_minimum=min(values), replicate_maximum=max(values))
        results.append(row)
        print(json.dumps({k:row[k] for k in ['block_length','rolls','integral_mean','replicate_standard_deviation']}), flush=True)
    paths = ['scripts/probe_yang_mills_quadratic_integral.py',
             'scripts/probe_yang_mills_quadratic_kernel.py',
             'scripts/probe_yang_mills_quadratic_symbol.py']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='completed_numerical_estimates_not_a_bound', power=args.power,
                  replicates=args.replicates, coefficient_checks=checked,
                  small_frequency_precision_checks=precision, estimates=results,
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  uniform_integral_bound_proved=False,
                  finite_volume_uniformity_proved=False,
                  actual_evolving_law_bound_proved=False, mass_gap_proved=False,
                  limitations=[
                      'Replicate variation is a numerical stability diagnostic, not a rigorous confidence interval or quadrature enclosure.',
                      'The estimate is a continuous momentum integral for a Gaussian comparison law, not a bound on every finite compatible torus or on the actual evolved law.',
                      'Only the frame correction is included. Raw-predictor quadratic terms, cross terms, higher orders, and branch probabilities remain outside this calculation.',
                      'Growing deterministic examples are not disproved by a small averaged integral.'])
    (ROOT/'data/yang_mills_quadratic_integral_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')


if __name__ == '__main__':
    main()
