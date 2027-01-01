#!/usr/bin/env python3
"""Diagnostic for the analytical refined mixed-link Wilson gap bound.

Checks local identities and finite lattice Hessian estimates. It does not
compute an infinite-volume spectrum or verify the continuum mass gap.
"""
import json
import math
from fractions import Fraction

import numpy as np
import sympy as s

from probe_yang_mills_action_lyapunov import action_data
from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_staple_gap import plaquette_jet


def symbolic_checks():
    x, k = s.symbols('x k', real=True)
    rows = []
    for a, b, radial in [(-s.Rational(1, 5), s.Rational(1, 75), False),
                         (-s.Rational(2, 5), s.Rational(1, 50), True)]:
        v = a*k+2*b*k*k*x
        ratio = 3+k*x+(5*x-k*(1-x*x))*v
        ratio -= (1-x*x)*(2*b*k*k+v*v)
        if radial:
            ratio += k*x
            expected = 3+k*k/5-k**3*x*(1-x*x)/125
            expected -= k**4*x*x*(1-x*x)/625
        else:
            expected = 3+2*k*k/15-2*k**3*x*(1-x*x)/125
            expected -= 4*k**4*x*x*(1-x*x)/5625
        assert s.expand(ratio-expected) == 0
        rows.append(str(s.factor(expected)))
    r, v, z = s.symbols('r v z', real=True)
    matrix = s.Matrix(4, 4, lambda i, j: 0 if i == j else
                      r+(s.I*v if i < j else -s.I*v))
    target = z**4-6*z*z-8*r*z+1-4*r*r
    characteristic = matrix.charpoly(z)
    expression = characteristic.as_expr().subs(characteristic.gen, z)
    difference = s.expand(expression-target)
    assert s.rem(difference, v*v+r*r-1, v) == 0
    return rows


def plaquette_checks(rng):
    errors = []
    examples = []
    fields = []
    for r in (-1., -.99, -.8, 0., .8, .99, 1.):
        field = np.tile([1., 0., 0., 0.], (4, 1))
        field[0] = [r, math.sqrt(max(0., 1-r*r)), 0., 0.]
        fields.append(field)
    for _ in range(64):
        field = rng.normal(size=(4, 4))
        fields.append(field/np.linalg.norm(field, axis=1)[:, None])
    for field in fields:
        r, _, hessian = plaquette_jet(field)
        hessian = -hessian
        for j in range(4):
            assert np.max(np.abs(hessian[3*j:3*j+3, 3*j:3*j+3]
                                 -r*np.eye(3))) < 3e-14
            hessian[3*j:3*j+3, 3*j:3*j+3] = 0
        minimum = float(np.linalg.eigvalsh(hessian)[0])
        predicted = -1-math.sqrt(max(0., 2*(1-r)))
        error = abs(minimum-predicted)
        assert error < 2e-13
        errors.append(error)
        if len(examples) < 7:
            examples.append(dict(real_holonomy=float(r), minimum=minimum,
                                 predicted=predicted))
    return dict(cases=len(fields), maximum_error=max(errors), examples=examples)


def lattice_checks(rng):
    rows = []
    for n in (4, 6, 8):
        _, edges, faces, _ = geometry(n)
        for width in (.05, .2, 1., 2.):
            field = qexp(width*rng.normal(size=(len(edges), 3)))
            tangent = rng.normal(size=(len(edges), 3))
            hol, _, _ = gradients(field, faces)
            diagonal = np.zeros(len(edges))
            np.add.at(diagonal, faces.ravel(), np.repeat(hol[:, 0], 4))
            tangent_sq = np.sum(tangent*tangent, axis=1)
            second = action_data(field, faces, tangent)['second_variation']
            off_diagonal = second-float(diagonal@tangent_sq)
            lower = -float((6+np.sqrt(np.maximum(0., 72-12*diagonal)))@tangent_sq)
            assert off_diagonal >= lower-1e-8
            rows.append(dict(side=n, width=width,
                             off_diagonal_ratio=off_diagonal/float(tangent_sq.sum()),
                             certified_lower_ratio=lower/float(tangent_sq.sum())))
    return rows


def delta(k):
    return Fraction(2, 15)*k*k-k**3/125-k**4/2500


def alpha(beta):
    return Fraction(25, 7)+delta(6*beta)-18*beta


def main():
    rng = np.random.default_rng(20261114)
    symbolic = symbolic_checks()
    plaquettes = plaquette_checks(rng)
    lattices = lattice_checks(rng)
    endpoint = alpha(Fraction(5, 24))
    assert endpoint == Fraction(283, 21504)
    left, right = Fraction(209, 1000), Fraction(21, 100)
    assert alpha(left) > 0 and alpha(right) < 0
    for _ in range(45):
        mid = (left+right)/2
        if alpha(mid) > 0:
            left = mid
        else:
            right = mid
    print(json.dumps(dict(
        status='passed', symbolic_conditional_identities=symbolic,
        plaquette_characteristic_polynomial_verified_symbolically=True,
        plaquette_spectral_checks=plaquettes, full_lattice_checks=lattices,
        endpoint_beta='5/24', endpoint_gap_lower_bound=str(endpoint),
        positive_root_bracket=[float(left), float(right)],
        proof_source='external/yang_mills/RefinedMixedWardGap.txt',
        global_gap_window_extended=True,
        continuum_mass_gap_proved=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
