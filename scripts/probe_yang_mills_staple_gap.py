#!/usr/bin/env python3
"""Check local-field gap comparisons and a zero-staple Wilson saddle.

The conditional comparisons and counterexample have analytic proofs.
This does not calculate the full Yang--Mills spectrum or refute a gap.
"""
import itertools
import json
import math
from fractions import Fraction

import numpy as np
import sympy as s

from probe_yang_mills_action_lyapunov import action_data
from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_gauge_hessian_coercivity import qjet_mul
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul


def conditional_comparisons():
    y, kappa, p = s.symbols('y kappa p', positive=True)
    x = y-1
    ratio = 3+kappa*x-(5*x-kappa*(1-x*x))*p/y
    ratio -= (1-x*x)*p*(p+1)/(y*y)
    angular = s.simplify(ratio.subs(p, 1))
    radial = s.simplify(ratio.subs(p, s.Rational(3, 2))+kappa*x)
    assert s.simplify(angular-kappa-1/y) == 0
    assert s.simplify(radial+s.Rational(3, 4)-kappa*(y+2)/2) == 0
    return dict(angular='kappa + 1/(1+cos(theta))',
                radial='-3/4 + kappa*(3+cos(theta))/2',
                proved_gap_lower_bound='max(3, kappa-3/4)')


def plaquette_jet(values):
    dim = 12
    zero1, zero2 = np.zeros((dim, 4)), np.zeros((dim, dim, 4))
    out = (np.array([1., 0., 0., 0.]), zero1, zero2)
    for slot, (value, sign) in enumerate(zip(values, (1, 1, -1, -1))):
        first, second = zero1.copy(), zero2.copy()
        for color in range(3):
            k = 3*slot+color
            first[k] = qmul(np.eye(4)[color+1], value)
            second[k, k] = -value
        j = value, first, second
        if sign < 0:
            j = tuple(qinv(a) for a in j)
        out = qjet_mul(out, j)
    return tuple(a[..., 0] for a in out)


def configuration_checks(n):
    sites, edges, faces, _ = geometry(n)
    center = np.zeros((len(edges), 4))
    for (x, axis), e in edges.items():
        parity = x[axis]*sum(x[j] for j in range(4) if j != axis)
        center[e, 0] = (-1)**parity
    hol0, _, force0 = gradients(center, faces)
    expected = np.array([(-1)**(x[a]+x[b]) for x in sites
                         for a, b in itertools.combinations(range(4), 2)])
    assert np.array_equal(hol0[:, 0], expected)
    assert np.max(np.abs(force0)) == 0
    diag0 = np.zeros(len(edges))
    np.add.at(diag0, faces.ravel(), np.repeat(hol0[:, 0], 4))
    assert np.max(np.abs(diag0)) == 0
    assert np.sum(1-hol0[:, 0]) == 6*n**4
    p = 6*sites.index((1, 0, 0, 0))
    assert hol0[p, 0] == -1
    tangent = np.zeros((len(edges), 3))
    tangent[faces[p], 0] = [1, 1, -1, -1]
    rows = []
    for t in (0., .001, .01, .1):
        field = qmul(qexp(t*tangent), center)
        hol, _, force = gradients(field, faces)
        diagonal = np.zeros(len(edges))
        np.add.at(diagonal, faces.ravel(), np.repeat(hol[:, 0], 4))
        _, _, energy_gradient = gradients(field, faces[[p]])
        grad_f = -energy_gradient
        expected_g = math.sin(4*t)*tangent
        assert np.max(np.abs(grad_f-expected_g)) < 3e-14
        norms = np.sqrt(diagonal**2+np.sum(force*force, axis=1))
        predicted = 2*abs(math.sin(3*t/2))
        assert np.max(np.abs(norms[faces[p]]-predicted)) < 3e-14
        direct = action_data(field, faces, tangent)['second_variation']
        exact = 4*math.cos(t)-16*math.cos(4*t)
        assert abs(direct-exact) < 3e-12
        off_ratio = direct/4-float(diagonal[faces[p]].mean())
        assert abs(off_ratio+3*math.cos(4*t)) < 3e-12
        if t:
            value, gradient, hessian = plaquette_jet(field[faces[p]])
            assert abs(value+math.cos(4*t)) < 3e-14
            assert np.max(np.abs(gradient.reshape(4, 3)-grad_f[faces[p]])) < 3e-14
            for j in range(4):
                hessian[3*j:3*j+3, 3*j:3*j+3] = 0
            mixed_ratio = float(np.sum(hessian*hessian)/np.sum(gradient*gradient))
            expected_ratio = 3*(2+math.cos(4*t)**2)/math.sin(4*t)**2
            assert abs(mixed_ratio/expected_ratio-1) < 3e-12
            beta = 2.
            kappa = beta*predicted
            reduced_upper = 3*math.exp(2*kappa)+4/7+beta*off_ratio
            if t == .001:
                assert reduced_upper < -2
            rows.append(dict(side=n, t=t, selected_link_kappa_at_beta_2=kappa,
                             off_diagonal_hessian_ratio=off_ratio,
                             mixed_observable_hessian_ratio=mixed_ratio,
                             reduced_pointwise_upper_bound_at_beta_2=reduced_upper))
    return dict(side=n, negative_plaquettes=int(np.sum(expected < 0)),
                all_center_staples_exactly_zero=True, perturbations=rows)


def main():
    comparisons = conditional_comparisons()
    rows = [configuration_checks(n) for n in (4, 6, 8)]
    # beta=2,t=1/1000: 2kappa<=3/250, exp(x)<=1/(1-x),
    # cos(4t)>=1-1/125000. This is an exact rational negative certificate.
    upper = 3*Fraction(250, 247)+Fraction(4, 7)-6*(1-Fraction(1, 125000))
    assert upper < -2
    print(json.dumps(dict(
        status='passed', conditional_comparisons=comparisons,
        full_lattice_cases=rows, rational_negative_certificate=str(upper),
        rational_upper_bound_float=float(upper),
        claim_refuted='positive pointwise matrix from exact single-link gaps plus only the 4/7 mixed Ward bound',
        integrated_coercivity_refuted=False, physical_mass_gap_refuted=False,
        global_gap_window_extended=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
