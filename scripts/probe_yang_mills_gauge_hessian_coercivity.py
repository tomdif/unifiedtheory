#!/usr/bin/env python3
"""Audit the gauge Ward Hessian identity and its coercive consequence.

Uses full multivariate quaternion jets in product normal coordinates.
Finite checks audit the analytic proof; they do not establish a continuum gap.
"""
import itertools
import json
import math

import numpy as np

from probe_yang_mills_linearized_blocking import qmul, qinv, qexp
from probe_yang_mills_covariant_noise import adjoint


def shifted(x, axis):
    y = list(x)
    y[axis] += 1
    return tuple(y)


def face(x, a, b):
    return [((x, a), 1), ((shifted(x, a), b), 1),
            ((shifted(x, b), a), -1), ((x, b), -1)]


def cross_matrix(v):
    x, y, z = v
    return np.array([[0., -z, y], [z, 0., -x], [-y, x, 0.]])


def qjet_mul(a, b):
    av, ad, ah = a
    bv, bd, bh = b
    return (qmul(av, bv), qmul(ad, bv)+qmul(av, bd),
            qmul(ah, bv)+qmul(av, bh)
            +qmul(ad[:, None, :], bd[None, :, :])
            +qmul(ad[None, :, :], bd[:, None, :]))


def scalar_mul(a, b):
    av, ad, ah = a
    bv, bd, bh = b
    return (av*bv, ad*bv+av*bd,
            ah*bv+av*bh+np.outer(ad, bd)+np.outer(bd, ad))


def make_observable(field, edge_index, words):
    dim = 3*len(field)
    jets = {}
    for edge, i in edge_index.items():
        value = field[i]
        first = np.zeros((dim, 4))
        second = np.zeros((dim, dim, 4))
        for axis in range(3):
            k = 3*i+axis
            first[k] = qmul(np.eye(4)[axis+1], value)
            second[k, k] = -value
        jets[edge] = (value, first, second)
    values = []
    for word in words:
        out = (np.array([1., 0., 0., 0.]),
               np.zeros((dim, 4)), np.zeros((dim, dim, 4)))
        for edge, sign in word:
            j = jets[edge]
            if sign < 0:
                j = tuple(qinv(x) for x in j)
            out = qjet_mul(out, j)
        values.append(tuple(x[..., 0] for x in out))
    a, b, c = values
    ab, cc = scalar_mul(a, b), scalar_mul(c, c)
    return tuple(a[i]+.3*b[i]+.2*ab[i]+.17*cc[i] for i in range(3))


def main():
    origin = (0, 0, 0, 0)
    words = [face(origin, 0, 1), face(shifted(origin, 0), 0, 1),
             face(origin, 0, 2)]
    edges = sorted({edge for word in words for edge, _ in word})
    edge_index = {e: i for i, e in enumerate(edges)}
    sites = sorted({v for x, axis in edges for v in (x, shifted(x, axis))})
    site_index = {v: i for i, v in enumerate(sites)}
    rng = np.random.default_rng(2026111461)
    rows = []
    max_error = 0.
    for scale, trial in itertools.product((.03, .3, 1., 3.), range(6)):
        field = qexp(scale*rng.normal(size=(len(edges), 3)))
        _, gradient, hessian = make_observable(field, edge_index, words)
        d = np.zeros((3*len(edges), 3*len(sites)))
        b = np.zeros_like(d)
        for (x, axis), i in edge_index.items():
            y = shifted(x, axis)
            row = slice(3*i, 3*i+3)
            source = slice(3*site_index[x], 3*site_index[x]+3)
            target = slice(3*site_index[y], 3*site_index[y]+3)
            r = adjoint(field[i])
            g_cross = cross_matrix(gradient[row])
            d[row, source] = np.eye(3)
            d[row, target] = -r
            b[row, source] = -g_cross
            b[row, target] = -g_cross@r
        c = d.T@b
        g2 = float(gradient@gradient)
        h2 = float(np.sum(hessian*hessian))
        errors = [float(abs(d.T@gradient).max()),
                  float(abs(hessian@d-b).max()),
                  float(abs(c-c.T).max()),
                  abs(float(np.sum(b*b))-4*g2),
                  abs(float(np.sum(c*c))-4*g2)]
        # Positivity of H (I-DD*/s) H (I-DD*/s), s=16, yields
        # ||H||^2 >= (2/s)||HD||^2 - ||D*HD||^2/s^2.
        a = np.eye(len(gradient))-d@d.T/16
        trace_remainder = float(np.trace(hessian@a@hessian@a))
        expanded = h2 - (2/16)*float(np.sum(b*b)) + float(np.sum(c*c))/256
        errors.append(abs(trace_remainder-expanded))
        max_error = max(max_error, *errors)
        assert max(errors) < 4e-12
        assert np.linalg.eigvalsh(a).min() >= -2e-14
        assert trace_remainder >= -2e-12
        assert h2 >= (31/64)*g2-2e-12
        rows.append({'scale': scale, 'trial': trial,
                     'hessian_to_gradient_squared_ratio': h2/g2,
                     'ward_error': errors[1]})
    print(json.dumps({
        'status': 'passed', 'configurations': len(rows),
        'supported_links': len(edges), 'max_identity_error': max_error,
        'min_sampled_hessian_ratio': min(r['hessian_to_gradient_squared_ratio'] for r in rows),
        'proved_pointwise_coefficient': '31/64',
        'strong_coupling_alpha': '159/64 - 24 beta',
        'positive_window': '0 <= beta < 53/512',
        'beta_1_over_12_alpha': '31/64',
        'beta_1_over_12_bridge_rate': math.asinh(math.sqrt(31/192)),
        'continuum_gap_proved': False, 'lean_verified': False,
    }, indent=2))


if __name__ == '__main__':
    main()
