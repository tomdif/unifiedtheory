#!/usr/bin/env python3
"""Independent checks of the low-eigenstate force-tail proof, not a gap test."""
import json
import math
from collections import defaultdict

import numpy as np
import sympy as s
from scipy.integrate import quad

from probe_yang_mills_action_lyapunov import action_data
from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_staple_gap import plaquette_jet


def cross_link_square_checks():
    rows = []
    for k in (0., .1, 1., 3., 10., 100., 1000.):
        def weight(t):
            return math.exp(k*(math.cos(t)-1))*math.sin(t)**2
        norm = quad(weight, 0, math.pi, epsabs=1e-13, epsrel=1e-12)[0]
        def avg(f):
            return quad(lambda t: f(math.cos(t))*weight(t), 0, math.pi,
                        epsabs=1e-13, epsrel=1e-12)[0]/norm
        for kind in ('x', 'y'):
            square = (lambda x: x*x) if kind == 'x' else (lambda x: (1-x*x)/3)
            energy = (lambda x: 1-x*x) if kind == 'x' else (lambda x: (2+x*x)/3)
            cross = (lambda x: x*(1-x*x)) if kind == 'x' else (lambda x: -x*(1-x*x)/3)
            direct = avg(lambda x: energy(x)+k*cross(x)+k*k*(1-x*x)*square(x)/4)
            integrated = avg(lambda x: energy(x)-k*k*(1-x*x)*square(x)/4
                             +1.5*k*x*square(x))
            error = abs(direct-integrated)
            assert direct >= -1e-10 and error < 5e-8
            rows.append(dict(kappa=k, scalar_multiplier=kind, error=error))
    return rows


def lattice_checks():
    rng = np.random.default_rng(2026111452)
    rows = []
    for n in (4, 6):
        _, edges, faces, _ = geometry(n)
        incidence = [[] for _ in edges]
        neighbors = [set() for _ in edges]
        for p, face in enumerate(faces):
            for e in face:
                incidence[e].append(p)
                neighbors[e].update(int(f) for f in face if f != e)
        assert all(len(v) == 18 for v in neighbors)
        assert all(len(v) == 6 for v in incidence)
        for width in (.02, .2, 1., 3.):
            field = qexp(width*rng.normal(size=(len(edges), 3)))
            hol, _, force = gradients(field, faces)
            diagonal = np.zeros(len(edges))
            np.add.at(diagonal, faces.ravel(), np.repeat(hol[:, 0], 4))
            tangent = rng.normal(size=(len(edges), 3))
            tangent /= np.linalg.norm(tangent)
            norms = np.sum(tangent*tangent, axis=1)
            select = rng.integers(len(edges), size=len(edges))
            select[::3] = np.arange(len(edges))[::3]
            extra = np.where(select == np.arange(len(edges)), 0., diagonal[select])
            actual = action_data(field, faces, tangent)['second_variation']
            budget = actual-1.5*float((diagonal+extra)@norms)
            assert budget >= -24-1e-10

            target = int(rng.integers(len(edges)))
            blocks = defaultdict(lambda: np.zeros((3, 3)))
            for p in incidence[target]:
                _, _, hess = plaquette_jet(field[faces[p]])
                i = list(faces[p]).index(target)
                for j, other in enumerate(faces[p]):
                    blocks[int(other)] -= hess[3*i:3*i+3, 3*j:3*j+3]
            assert np.max(np.abs(blocks[target]-diagonal[target]*np.eye(3))) < 2e-13
            assert all(np.linalg.norm(block, 2) <= 1+2e-13
                       for other, block in blocks.items() if other != target)
            unit_force = force[target]/np.linalg.norm(force[target])
            dr = {other: block.T@unit_force for other, block in blocks.items()}
            norm_dr = sum(float(v@v) for v in dr.values())
            assert norm_dr <= 54+1e-10
            expected = sum(float(v@tangent[other]) for other, v in dr.items())
            eps = 1e-5
            plus = gradients(qmul(qexp(eps*tangent), field), faces)[2][target]
            minus = gradients(qmul(qexp(-eps*tangent), field), faces)[2][target]
            difference = (np.linalg.norm(plus)-np.linalg.norm(minus))/(2*eps)
            error = abs(difference-expected)
            assert error < 2e-7
            rows.append(dict(side=n, width=width, selected_link_curvature_budget=budget,
                             force_norm_derivative_squared=norm_dr,
                             force_derivative_finite_difference_error=error))
    return rows


def matrix_identity_checks():
    rng = np.random.default_rng(2026111453)
    rows = []
    for count in (2, 5, 19):
        v = rng.normal(size=(3*count, 3*count))
        v = (v+v.T)/2
        omega = rng.normal(size=(count, 3))
        h = rng.uniform(0., 3., size=count)
        flattened = omega.ravel()
        weighted = (h[:, None]*omega).ravel()
        direct = float(weighted@v@weighted-flattened@v@(h[:, None]**2*omega).ravel())
        correction = 0.
        for e in range(count):
            for f in range(count):
                correction -= .5*(h[e]-h[f])**2*float(omega[e]@v[3*e:3*e+3, 3*f:3*f+3]@omega[f])
        error = abs(direct-correction)
        assert error < 2e-11
        rows.append(dict(components=count, exact_matrix_identity_error=error))
    return rows


def exact_induction():
    p = s.symbols('p', integer=True, positive=True)
    margin = s.expand(96*(p+1)-168-s.Rational(216, 96)*p)
    assert margin == s.Rational(375, 4)*p-72
    assert margin.subs(p, 1) == s.Rational(87, 4)
    # The recurrence's extremal numerical sequence is checked with exact integers.
    values = [1, 96]
    for j in range(1, 100):
        values.append(168*values[j]+216*j*j*values[j-1])
    assert all(value <= 96**j*math.factorial(j) for j, value in enumerate(values))
    return dict(symbolic_induction_margin=str(margin), exact_recurrence_terms=len(values),
                smallest_induction_margin='87/4')


def main():
    print(json.dumps(dict(
        status='passed', cross_link_hardy_checks=cross_link_square_checks(),
        nonlinear_full_lattice_checks=lattice_checks(),
        noncommuting_multiplier_checks=matrix_identity_checks(),
        moment_induction=exact_induction(),
        proved_mgf='E_nu exp(beta*force_at_T(e)^2/192)<=2 for exact eigenvalue<=2',
        maps_are_configuration_independent=True,
        actual_low_eigenstate_computed=False, physical_mass_gap_proved=False,
        new_positive_weak_coupling_gap=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
