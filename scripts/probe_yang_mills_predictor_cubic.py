#!/usr/bin/env python3
"""Test signed cubic terms of the original predictor on a transverse triad.

Keeps original roll and first-frame coefficients. An independent position
calculation uses quaternion jets on the two-active-coordinate reduction.
This is not a sample of a Wilson/evolved law or a mass-gap assertion.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_prediction_quadratic import coefficients, geometry, additive_prefixes
from probe_yang_mills_quadratic_kernel import bilinear_kernel, FACES
from probe_yang_mills_raw_quadratic import segment, roll_symbol, segment_area
from probe_yang_mills_quadratic_symbol import signed_segment
from probe_yang_mills_predictor_branch import roll_marginal

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def raw_kernel(p, q, length, depth):
    lp = segment(p, length)*roll_symbol(p, length, depth)
    lq = segment(q, length)*roll_symbol(q, length, depth)
    pp, qq = np.exp(1j*length*p), np.exp(1j*length*q)
    k, out = p+q, []
    w = roll_symbol(k, length, depth)
    for i, j in FACES:
        xp, xq = np.zeros((4, 4), complex), np.zeros((4, 4), complex)
        xp[0, i], xp[1, j], xp[2, i], xp[3, j] = lp[i], pp[i]*lp[j], -pp[j]*lp[i], -lp[j]
        xq[0, i], xq[1, j], xq[2, i], xq[3, j] = lq[i], qq[i]*lq[j], -qq[j]*lq[i], -lq[j]
        value = sum(np.outer(xp[a], xq[b])-np.outer(xp[b], xq[a])
                    for a in range(4) for b in range(a+1, 4))
        value[i, i] -= np.expm1(1j*length*k[j])*w*segment_area(np.array(p[i]), np.array(q[i]), length)
        value[j, j] += np.expm1(1j*length*k[i])*w*segment_area(np.array(p[j]), np.array(q[j]), length)
        out.append(value)
    return np.array(out)


def leading(p, polarization, length, depth):
    bond = segment(p, length)*roll_symbol(p, length, depth)*polarization
    derivative = np.expm1(1j*length*p)
    return np.array([derivative[i]*bond[j]-derivative[j]*bond[i] for i, j in FACES])


def tree_generator(p, polarization, points, radius):
    """First tree gauge on [-R,R+L]^2, normalized at face root zero."""
    def value(z):
        return (polarization[0]*np.exp(-1j*radius*(p[0]+p[1]))*signed_segment(p[0], z[:, 0]+radius)
                +polarization[1]*np.exp(1j*(p[0]*z[:, 0]-radius*p[1]))
                *signed_segment(p[1], z[:, 1]+radius))
    return value(points)-value(np.zeros((1, 2)))[0]


def triad(length=3, depth=4, coarse=4):
    modes = 2*np.pi/(length*coarse)*np.array([[1, 0, 0, 0], [0, 1, 0, 0], [-1, -1, 0, 0]])
    polarizations = []
    for p in modes:
        d = np.expm1(1j*p)
        v = np.array([-np.conj(d[1]), np.conj(d[0]), 0., 0.])
        assert abs(np.vdot(d, v)) < 1e-14
        polarizations.append(v)
    return modes, np.array(polarizations)


def transform(modes, polarizations, permutation, signs):
    """Exact signed pull of positive fine links, including inverse-edge shift."""
    p, v = modes.copy(), polarizations.copy()
    for axis in range(2):
        old, sign = permutation[axis], signs[axis]
        p[:, axis] = sign*modes[:, old]
        v[:, axis] = sign*polarizations[:, old]*np.exp(-1j*modes[:, old]*(sign < 0))
    return p, v


def spectral_cubic(modes, polarizations, length=3, depth=4):
    locations, marginal = roll_marginal(length, depth)
    points, weights = [], []
    for x, wx in zip(locations, marginal):
        for y, wy in zip(locations, marginal):
            for i, j in itertools.product(range(length), repeat=2):
                points.append((x+i, y+j)); weights.append(wx*wy)
    points, weights = np.array(points), np.array(weights)
    radius = (depth+3)*length
    tree = [tree_generator(p, v, points, radius) for p, v in zip(modes, polarizations)]
    fine_first = [(np.expm1(1j*p[0])*v[1]-np.expm1(1j*p[1])*v[0])
                  *np.exp(1j*(points@p[:2])) for p, v in zip(modes, polarizations)]
    terms = dict(output=0j, raw_output=0j, frame=0j, common_remainder=0j, tree_remainder=0j)
    for a in range(3):
        b, c = (a+1) % 3, (a+2) % 3
        p, q, k = modes[b], modes[c], modes[b]+modes[c]
        raw, fine = raw_kernel(p, q, length, depth), raw_kernel(p, q, 1, 0)
        _, frame, _ = bilinear_kernel(p, q, length, depth)
        transport = np.array([roll_symbol(k, length, depth)*segment(k[i], length)*segment(k[j], length)
                              for i, j in FACES])
        contract = lambda kernel:np.einsum('fmn,m,n->f', kernel, polarizations[b], polarizations[c])
        f = leading(modes[a], polarizations[a], length, depth)
        terms['output'] += f@contract(raw+frame)/4
        terms['raw_output'] += f@contract(raw)/4
        terms['frame'] += f@contract(frame)/4
        common = f@contract(raw+frame-transport[:, None, None]*fine)/4
        correction = 2*weights@(tree[b]*fine_first[c]-tree[c]*fine_first[b])
        terms['common_remainder'] += common
        terms['tree_remainder'] += common-f[0]*correction/4
    return {name:dict(real=float(value.real), imaginary=float(value.imag)) for name, value in terms.items()}


def position_cubic(modes, polarizations, length=3, depth=4, coarse=4):
    g = geometry(length, depth)
    radius, n = g['radius'], g['n']
    xx, yy = np.meshgrid(np.arange(n)-radius, np.arange(n)-radius, indexing='ij')
    total = np.zeros(3)
    max_error = 0.
    for x, y in itertools.product(range(coarse), repeat=2):
        field = np.empty((n, n, 2, 3))
        for color, (p, v) in enumerate(zip(modes, polarizations)):
            phase = np.exp(1j*(p[0]*(xx+length*x)+p[1]*(yy+length*y)))
            field[:, :, :, color] = np.real(phase[:, :, None]*v[:2])
        result = coefficients(field, g)
        h, v = additive_prefixes(field)
        tree = h[:, 0][:, None]+v
        tree -= tree[radius, radius].copy()
        correction = np.zeros(3)
        for (sx, sy), weight in zip(g['samples']+radius, g['weights']):
            for i, j in itertools.product(range(length), repeat=2):
                z = (sx+i, sy+j)
                f = (field[z][0]+field[z[0]+1, z[1], 1]
                     -field[z[0], z[1]+1, 0]-field[z][1])
                correction += 2*weight*np.cross(tree[z], f)
        first = result['first']
        total += [first@result['second'][1:], first@result['remainder'][1:],
                  first@(result['remainder'][1:]-correction)]
        max_error = max(max_error, result['jet_error'], result['centered_frame_curl_error'])
    values = total/coarse**2
    return dict(output=float(values[0]), common_remainder=float(values[1]), tree_remainder=float(values[2]),
                coarse_roots=coarse**2, maximum_internal_jet_error=float(max_error))


def main():
    modes, polarizations = triad()
    base = spectral_cubic(modes, polarizations)
    direct = position_cubic(modes, polarizations)
    for key in ['output', 'common_remainder', 'tree_remainder']:
        assert abs(base[key]['real']-direct[key]) < 2e-10
    variants = []
    for permutation in [(0, 1), (1, 0)]:
        for signs in itertools.product([-1, 1], repeat=2):
            p, v = transform(modes, polarizations, permutation, signs)
            assert np.max(np.abs(np.sum(np.conj(np.expm1(1j*p))*v, axis=1))) < 1e-14
            value = spectral_cubic(p, v)
            assert abs(value['output']['real']-base['output']['real']) < 2e-10
            variants.append(dict(permutation=list(permutation), signs=list(signs), cubic=value))
    symmetrized = {key:float(np.mean([v['cubic'][key]['real'] for v in variants])) for key in base}
    paths = ['scripts/probe_yang_mills_predictor_cubic.py',
             'scripts/probe_yang_mills_prediction_quadratic.py',
             'scripts/probe_yang_mills_quadratic_kernel.py',
             'scripts/probe_yang_mills_raw_quadratic.py',
             'scripts/probe_yang_mills_quadratic_symbol.py',
             'scripts/probe_yang_mills_predictor_branch.py']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='predictor_cubic_checks_passed', block_length=3, rolls=4,
                  fine_period=12, coarse_period=4, active_coordinates=2,
                  mode_indices=[[1,0],[0,1],[-1,-1]], base_spectral_cubic=base,
                  independent_position_cubic=direct, signed_coordinate_variants=variants,
                  signed_coordinate_average=symmetrized,
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  upstream_source_sha256={p:sha(PIN/p) for p in ['YM/RG/Patch.lean','YM/RG/Block.lean','YM/Lattice/Path.lean']},
                  exact_nonzero_certificate=False, actual_wilson_law=False,
                  new_argument_lean_verified=False, mass_gap_proved=False,
                  limitations=[
                      'These are coefficients at the flat field; no numerical global selected-frame minimization is claimed.',
                      'The frame coefficient is the original minimizing-branch first response and the original roll law is retained.',
                      'Position calculations use the exact two-active-coordinate reduction of the original four-dimensional score.',
                      'The periodic transverse triad is a test field, not a Wilson or evolved-law sample.',
                      'A nonzero numerical coefficient is not promoted to an exact algebraic certificate.'])
    (ROOT/'data/yang_mills_predictor_cubic_diagnostic.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], base=base, direct=direct, signed_coordinate_average=symmetrized,
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
