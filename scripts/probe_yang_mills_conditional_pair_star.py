#!/usr/bin/env python3
"""Check actual pair control and an actual conditional star barrier.

Analytic proofs: external/yang_mills/ConditionalPairAndStar.txt.
Ritz values and quadratures are diagnostics, not spectral lower proofs.
"""
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.linalg import eigvalsh
from scipy.special import ive, roots_legendre
import sympy as sp

from probe_yang_mills_diamond_resummation import haar_rule, log_z
from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qinv, qmul
from probe_yang_mills_strip_response import radial


def symbolic_checks():
    x = sp.symbols('x', real=True)
    phi = sp.Function('phi')(x)
    s = 1-x*x
    h = sp.exp(-phi/2)
    bh = (-s*sp.diff(h, x, 2)+(4*x-s*sp.diff(phi, x))*sp.diff(h, x)
          +(2+2*x*sp.diff(phi, x)-s*sp.diff(phi, x, 2))*h)/h
    target = 2-s*sp.diff(phi, x, 2)/2+s*sp.diff(phi, x)**2/4
    assert sp.simplify(bh-target) == 0
    b = sp.symbols('beta', nonnegative=True)
    assert sp.simplify(1/(sp.Rational(2, 3)+b/(2*sp.sqrt(3))+b*b/24)
                       -24/(b*b+4*sp.sqrt(3)*b+16)) == 0
    x1, x2 = sp.symbols('x1 x2', real=True)
    v = sp.Matrix([x1, x2]); ident = sp.eye(2)
    metric = ident+v*v.T/(1-(v.T*v)[0])
    assert sp.simplify(metric.inv()-(ident-v*v.T)) == sp.zeros(2)
    assert sp.simplify(metric.det()*(1-(v.T*v)[0])-1) == 0
    # Certificate for the beta=4096 star witness, with only rationals.
    assert 12**4 < 2**15 and 3**6 < 2**10
    assert 4096**3 == 2**36 and 8193 < 2**14
    assert 15+10+18+63-192 == -86
    p = Fraction(1, 2**86)
    gap = Fraction(10)*p/(1-p)
    assert gap < Fraction(1, 2**81)
    assert Fraction(22, 7)**2 < 10
    assert Fraction(8, 3)/Fraction(22, 7)**3 > Fraction(1, 12)
    assert 4096**2+8*4096+16 < 2*4096**2
    assert Fraction(4, 4096**2) == Fraction(1, 2**22)
    assert Fraction(1, 2**22)/Fraction(1, 2**81) == 2**59
    return dict(needle_comparison_exact=True, disk_metric_exact=True,
                pair_constant_exact=True, star_band_certificate=str(p),
                star_conditional_gap_upper=str(gap),
                star_conditional_gap_upper_float=float(gap),
                below_two_to_minus81=True,
                actual_star_pair_tensorization_constant_exceeds=str(2**59))


def disk_rule(order=56, angles=128):
    u, w = roots_legendre(order)
    radius = np.sqrt((u+1)/2)
    theta = 2*np.pi*np.arange(angles)/angles
    points = np.stack((radius[:, None]*np.cos(theta),
                       radius[:, None]*np.sin(theta)), axis=-1).reshape(-1, 2)
    weights = np.repeat(w/2/angles, angles)
    return points, weights


def weighted_ritz(points, weights, logarithm, metric):
    probability = weights*np.exp(logarithm-np.max(logarithm))
    probability /= np.sum(probability)
    powers = [(a, degree-a) for degree in range(1, 5) for a in range(degree+1)]
    basis, gradients = [], []
    x, y = points.T
    for a, b in powers:
        basis.append(x**a*y**b)
        gradients.append(np.stack((a*x**(a-1)*y**b if a else np.zeros_like(x),
                                   b*x**a*y**(b-1) if b else np.zeros_like(y)), axis=-1))
    basis = np.array(basis).T
    basis -= probability@basis
    gradients = np.array(gradients).transpose(1, 0, 2)
    scales = np.sqrt(probability@(basis*basis))
    basis /= scales
    gradients /= scales[None, :, None]
    covariance = basis.T@(probability[:, None]*basis)
    energy = np.einsum('n,nia,nab,njb->ij', probability, gradients, metric, gradients)
    values = eigvalsh(energy, covariance)
    return float(values[0]), float(np.linalg.cond(covariance))


def disk_checks():
    points, weights = disk_rule()
    x, y = points.T
    s = 1-np.sum(points*points, axis=1)
    scalar_metric = s[:, None, None]*np.eye(2)[None]
    projected_metric = np.eye(2)[None]-points[:, :, None]*points[:, None, :]
    cases = [dict(name='uniform', log=np.zeros(len(points))),
             dict(name='linear', log=8*x-5*y),
             dict(name='concentrated_circle', log=-48*(x*x+y*y)),
             dict(name='thin_chord', log=-64*(x-.35)**2),
             dict(name='boundary_tilt', log=32*x-24*y-3*(x+y)**2)]
    for beta, a, b, angle in [(1., 3., 2., .7), (8., 8., 5., 1.8),
                               (32., 16., 48., 2.4)]:
        cases.append(dict(name=f'actual_pair_marginal_beta{beta:g}',
                          log=b*(math.cos(angle)*x+math.sin(angle)*y)
                          +log_z(np.sqrt(np.maximum(0., a*a+beta*beta+2*a*beta*x)))))
    rows = []
    for case in cases:
        weak, cond = weighted_ritz(points, weights, case['log'], scalar_metric)
        strong, _ = weighted_ritz(points, weights, case['log'], projected_metric)
        assert weak >= 2-3e-7 and strong >= 2-3e-7
        rows.append(dict(name=case['name'], scalar_weight_Ritz_upper=weak,
                         projected_metric_Ritz_upper=strong, covariance_condition=cond))
    return rows


def circle_limit_checks():
    rows = []
    for k in [4., 16., 64., 256.]:
        radius_second = 1/k-1/math.expm1(k)
        coordinate_second = (1-radius_second)/2
        quotient = (1-coordinate_second)/coordinate_second
        assert quotient > 1
        rows.append(dict(k=k, sphere_coordinate_Rayleigh=quotient))
    assert rows[-1]['sphere_coordinate_Rayleigh'] < 1.008
    return rows


def pair_checks():
    disk, dw = disk_rule(64, 128)
    phis = 2*np.pi*np.arange(8)/8
    r = np.empty((len(disk), len(phis), 4))
    r[:, :, :2] = disk[:, None, :]
    rad = np.sqrt(1-np.sum(disk*disk, axis=1))
    r[:, :, 2] = rad[:, None]*np.cos(phis)
    r[:, :, 3] = rad[:, None]*np.sin(phis)
    r = r.reshape(-1, 4)
    hw = np.repeat(dw/len(phis), len(phis))
    rows = []
    for beta, a, b, angle in [(0., 0., 0., 0.), (.3, 1., 2., 1.),
                               (2., 2., 2., math.pi), (8., 8., 8., math.pi),
                               (16., 8., 24., 1.2), (32., 32., 1., 2.1)]:
        avec = np.array([a, 0., 0., 0.])
        bvec = np.array([b*math.cos(angle), b*math.sin(angle), 0., 0.])
        fields = avec[None]+beta*r
        lengths = np.linalg.norm(fields, axis=1)
        axis = fields/np.maximum(lengths[:, None], 1e-100)
        transverse, _ = radial(lengths)
        means = transverse[:, None]*fields
        second = (transverse[:, None, None]*np.eye(4)[None]
                  +(1-4*transverse)[:, None, None]*axis[:, :, None]*axis[:, None, :])
        logs = r@bvec+log_z(lengths)
        p = hw*np.exp(logs-np.max(logs)); p /= np.sum(p)
        eq, er = p@means, p@r
        qq = np.einsum('n,nij->ij', p, second)
        rr = r.T@(p[:, None]*r)
        qr = means.T@(p[:, None]*r)
        mean = np.concatenate((eq, er))
        cov = np.block([[qq, qr], [qr.T, rr]])-np.outer(mean, mean)
        energy = np.block([[np.eye(4)-qq, np.zeros((4, 4))],
                           [np.zeros((4, 4)), np.eye(4)-rr]])
        ritz = float(eigvalsh(energy, cov)[0])
        lower = 24/(beta*beta+4*math.sqrt(3)*beta+16)
        assert ritz >= lower*(1-1e-10)
        rows.append(dict(beta=beta, field_lengths=[a, b], field_angle=angle,
                         analytic_pair_gap_lower=lower, linear_Ritz_upper=ritz))
    return rows


def word_trace(field, face):
    return float(qmul(qmul(qmul(field[face[0]], field[face[1]]),
                          qinv(field[face[2]])), qinv(field[face[3]]))[0])


def original_geometry_checks():
    sides = (6, 6, 6, 6)
    sites, edges, faces, _ = lattice(sides)
    zero = (0, 0, 0, 0)
    def pos(**kwargs):
        z = [0]*4
        for k, v in kwargs.items():
            z[int(k)] = v % 6
        return tuple(z)
    center = edges[zero, 0]
    leaves = [edges[pos(**{str(j): 1}), 0] for j in range(1, 4)]
    free = [center]+leaves
    counts = np.isin(faces, free).sum(axis=1)
    active = faces[counts > 0]
    assert np.sum(counts == 2) == 3 and np.sum(counts == 1) == 18
    assert len(active) == 21 and np.max(counts) == 2
    rng = np.random.default_rng(202611150531)
    star_rows = []
    for beta in [1., 4., 16., 64., 4096.]:
        field = np.zeros((len(edges), 4)); field[:, 0] = 1
        for j, k in itertools.combinations(range(1, 4), 2):
            field[edges[pos(**{str(j): 1, str(k): 1}), 0]] = [1., 0., 0., 0.]
        for j, k in itertools.permutations(range(1, 4), 2):
            field[edges[pos(**{str(j): 1, str(k): -1}), 0]] = [-1., 0., 0., 0.]
        for j in range(1, 4):
            field[edges[pos(**{str(j): 2}), 0]] = np.eye(4)[j]
        kappa = math.sqrt(2)*beta
        c = float(ive(2, kappa)/ive(1, kappa)/math.sqrt(2))
        target = np.array([0., -c, -c, -c])
        e1 = np.array([1., 0., 0., 0.])
        e2 = np.array([0., 1., -1., 0.])/math.sqrt(2)
        amp = math.sqrt(1-np.dot(target, target)/9)
        ps = [target/3+amp*(math.cos(2*math.pi*j/3)*e1
                           +math.sin(2*math.pi*j/3)*e2) for j in range(3)]
        assert np.max(abs(np.sum(ps, axis=0)-target)) < 2e-15
        assert max(abs(np.dot(p, p)-1) for p in ps) < 2e-15
        for j, p in enumerate(ps, 1):
            field[edges[pos(**{str(j): -1}), 0]] = p
        errors = []; loop_errors = []
        for _ in range(5):
            spins = rng.normal(size=(4, 4)); spins /= np.linalg.norm(spins, axis=1)[:, None]
            field[free] = spins
            actual = sum(word_trace(field, face) for face in active)
            q, us = spins[0], spins[1:]
            expected = sum(np.dot(q, u)+u[j] for j, u in enumerate(us, 1))+np.dot(target, q)
            errors.append(abs(actual-expected))
            # Oriented six-link loop: central+, transverse- twice,
            # direction0-, transverse+ twice. Its other links are identity.
            path = [(zero, 0, 1), ((1, 5, 0, 0), 1, -1),
                    ((1, 4, 0, 0), 1, -1), ((0, 4, 0, 0), 0, -1),
                    ((0, 4, 0, 0), 1, 1), ((0, 5, 0, 0), 1, 1)]
            product = np.array([1., 0., 0., 0.])
            gauged_product = product.copy()
            vertices = {x for x, _, _ in path}
            for x, mu, _ in path:
                y = list(x); y[mu] = (y[mu]+1) % 6; vertices.add(tuple(y))
            gauges = {}
            for x in vertices:
                g = rng.normal(size=4); gauges[x] = g/np.linalg.norm(g)
            for x, mu, sign in path:
                u = field[edges[x, mu]]
                y = list(x); y[mu] = (y[mu]+1) % 6
                ug = qmul(qmul(gauges[x], u), qinv(gauges[tuple(y)]))
                product = qmul(product, u if sign == 1 else qinv(u))
                gauged_product = qmul(gauged_product, ug if sign == 1 else qinv(ug))
            loop_errors.extend([abs(product[0]-q[0]), abs(product[0]-gauged_product[0])])
        assert max(errors) < 3e-14 and max(loop_errors) < 3e-14
        star_rows.append(dict(beta=beta, outside_field_norm=float(np.linalg.norm(target)),
                              complete_action_error=max(errors), invariant_loop_error=max(loop_errors)))
    # Independently extract a pair in arbitrary noncentral exterior fields.
    pair = [center, leaves[0]]
    pair_count = np.isin(faces, pair).sum(axis=1)
    shared = faces[pair_count == 2]
    assert len(shared) == 1 and np.sum(pair_count == 1) == 10
    field = rng.normal(size=(len(edges), 4)); field /= np.linalg.norm(field, axis=1)[:, None]
    one = [faces[(pair_count == 1) & np.any(faces == e, axis=1)] for e in pair]
    ab = np.zeros((2, 4)); matrix = np.zeros((4, 4))
    for i in range(4):
        for t, e in enumerate(pair):
            field[e] = np.eye(4)[i]
            ab[t, i] = sum(word_trace(field, face) for face in one[t])
        for j in range(4):
            field[pair] = [np.eye(4)[i], np.eye(4)[j]]
            matrix[i, j] = word_trace(field, shared[0])
    orthogonal_error = float(np.max(abs(matrix@matrix.T-np.eye(4))))
    pair_errors = []
    for _ in range(12):
        qr = rng.normal(size=(2, 4)); qr /= np.linalg.norm(qr, axis=1)[:, None]
        field[pair] = qr
        actual = sum(word_trace(field, face) for face in faces[pair_count > 0])
        expected = ab[0]@qr[0]+ab[1]@qr[1]+qr[0]@matrix@qr[1]
        pair_errors.append(abs(actual-expected))
    assert orthogonal_error < 3e-14 and max(pair_errors) < 3e-14
    return dict(sides=sides, free_star_links=4, internal_star_faces=3,
                exterior_star_faces=18, star_cases=star_rows,
                pair_shared_faces=1, pair_exterior_faces=10,
                pair_action_error=max(pair_errors), pair_transport_isometry_error=orthogonal_error)


def star_integrals():
    nz, wz = roots_legendre(40)
    phi = 2*np.pi*np.arange(96)/96
    directions = np.stack((np.broadcast_to(nz[:, None], (len(nz), len(phi))),
                           np.sqrt(1-nz*nz)[:, None]*np.cos(phi),
                           np.sqrt(1-nz*nz)[:, None]*np.sin(phi)), axis=-1).reshape(-1, 3)
    sphere_w = np.repeat(wz/2/len(phi), len(phi))
    gx, gw = roots_legendre(160)
    rows = []
    for beta in [4., 16., 64., 256.]:
        k = math.sqrt(2)*beta
        c = float(ive(2, k)/ive(1, k)/math.sqrt(2))
        height = float(3*log_z(np.array([k]))[0])
        totals = np.zeros(4)  # normalization, middle mass, chi^2, energy
        for lo, hi, middle in [(-1., -.5, False), (-.5, .5, True), (.5, 1., False)]:
            xs = (lo+hi)/2+(hi-lo)*gx/2
            ws = (hi-lo)*gw/2*(2/math.pi)*np.sqrt(1-xs*xs)
            for x, w in zip(xs, ws):
                ys = math.sqrt(1-x*x)*directions
                args = beta*np.sqrt(np.maximum(0., 2+2*ys))
                logs = -beta*c*ys.sum(axis=1)+log_z(args).sum(axis=1)
                assert np.max(logs-height) < 2e-11
                value = float(sphere_w@np.exp(logs-height))*w
                chi = math.sin(math.pi*x) if middle else math.copysign(1., x)
                energy = (1-x*x)*(math.pi*math.cos(math.pi*x))**2 if middle else 0.
                totals += value*np.array([1., float(middle), chi*chi, energy])
        p = totals[1]/totals[0]
        var = totals[2]/totals[0]
        energy = totals[3]/totals[0]
        log_bound = (4*math.log(12)+2+2*math.sqrt(3)+1.5*math.log(beta)
                     +4.5*math.log1p(2*beta)-3*beta/64)
        assert var >= 1-p-2e-12 and energy <= math.pi**2*p*(1+2e-11)
        assert math.log(p) <= log_bound+1e-10
        rows.append(dict(beta=beta, band_probability_quadrature=float(p),
                         conditional_test_Rayleigh=float(energy/var),
                         analytic_log_band_upper=log_bound))
    x, w = haar_rule(1024)
    partition_errors = []
    for k in [0., .1, 1., 4., 32., 512.]:
        calculated = k+math.log(float(w@np.exp(k*(x-1))))
        partition_errors.append(abs(calculated-float(log_z(np.array([k]))[0])))
    assert max(partition_errors) < 2e-11
    return dict(cases=rows, one_spin_log_partition_error=max(partition_errors),
                angular_and_radial_integrals_are_finite_quadratures=True)


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  full_four_dimensional_dependence_controlled=False,
                  auxiliary_gap_window_extended=False,
                  actual_pair_polynomial_gap_proved_analytically=True,
                  coupling_independent_star_conditional_gap_refuted=True,
                  symbolic=symbolic_checks(), disk_ritz=disk_checks(),
                  sharp_circle_limit=circle_limit_checks(),
                  pair_ritz=pair_checks(), actual_geometry=original_geometry_checks(),
                  star=star_integrals())
    destination = Path('tmp/ym-conditional-pair-star-diagnostic.json')
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], diagnostic=str(destination),
                         disk_cases=len(result['disk_ritz']), pair_cases=len(result['pair_ritz']),
                         actual_star_boundary_cases=len(result['actual_geometry']['star_cases']),
                         star_certificate_upper=result['symbolic']['star_conditional_gap_upper_float'],
                         physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
