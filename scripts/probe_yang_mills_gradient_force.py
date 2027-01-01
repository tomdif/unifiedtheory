#!/usr/bin/env python3
"""Audit the actual-Wilson componentwise force form estimate.

Finite checks support the analytic proof; no low eigenfunction or
physical mass spectrum is numerically computed here.
"""
import json
import math

import numpy as np
import sympy as s
from scipy.integrate import quad

from probe_yang_mills_action_lyapunov import action_data
from probe_yang_mills_covariant_noise import geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp


def symbolic_budget():
    y = s.symbols('y', real=True)
    staple_real = 6-y*y/12
    loss = staple_real/2+6+y
    assert s.expand(loss-(15-(12-y)**2/24)) == 0
    return 's/2+6+sqrt(72-12s)=15-(12-sqrt(72-12s))^2/24'


def hardy_checks():
    rows = []
    for k in (0., .1, 1., 3., 10., 100., 1000.):
        def weight(t):
            return math.exp(k*(math.cos(t)-1))*math.sin(t)**2
        norm = quad(weight, 0, math.pi, epsabs=1e-13, epsrel=1e-12)[0]
        def average(f):
            return quad(lambda t: f(math.cos(t))*weight(t), 0, math.pi,
                        epsabs=1e-13, epsrel=1e-12)[0]/norm
        for kind in ('parallel_coordinate', 'perpendicular_coordinate'):
            if kind == 'parallel_coordinate':
                gamma = lambda x: 1-x*x
                hess_sq = lambda x: 3*x*x
                contraction = lambda x: x*(1-x*x)
            else:
                gamma = lambda x: (2+x*x)/3
                hess_sq = lambda x: 1-x*x
                contraction = lambda x: -x*(1-x*x)/3
            direct_square = average(lambda x: hess_sq(x)-k*contraction(x)
                                    +k*k*(1-x*x)*gamma(x)/4)
            integrated_identity = average(lambda x: hess_sq(x)
                                          +1.5*k*x*gamma(x)
                                          -k*k*(1-x*x)*gamma(x)/4)
            error = abs(direct_square-integrated_identity)
            assert direct_square >= -1e-10
            assert error < 5e-8
            rows.append(dict(kappa=k, function=kind, positive_square=direct_square,
                             weighted_identity_error=error))
    return rows


def full_lattice_checks():
    rng = np.random.default_rng(2026111421)
    rows = []
    for n in (4, 6, 8):
        _, edges, faces, _ = geometry(n)
        for width in (.03, .2, 1., 3.):
            field = qexp(width*rng.normal(size=(len(edges), 3)))
            direction = rng.normal(size=(len(edges), 3))
            direction /= np.linalg.norm(direction)
            hol, _, force = gradients(field, faces)
            staple_real = np.zeros(len(edges))
            np.add.at(staple_real, faces.ravel(), np.repeat(hol[:, 0], 4))
            norm_by_link = np.sum(direction*direction, axis=1)
            action_hess = action_data(field, faces, direction)['second_variation']
            potential = action_hess-1.5*float(staple_real@norm_by_link)
            bonus = float(((12-np.sqrt(np.maximum(0.,72-12*staple_real)))**2/24)
                          @norm_by_link)
            assert potential >= -15+bonus-1e-10
            rows.append(dict(side=n, width=width, tested_matrix_form=potential,
                             certified_lower_form=-15+bonus,
                             force_weight=float(np.sum(force*force, axis=1)@norm_by_link)))
    return rows


def small_force_family():
    rows = []
    for beta in (2500., 10000., 1000000., 100000000.):
        u = 1/(2*math.sqrt(beta))
        force_sq = 16*u**3*(1-u)
        ceiling = 60/beta  # Valid necessary ceiling for an exact eigenvalue<=2.
        assert force_sq < ceiling
        rows.append(dict(beta=beta, exact_supported_link_force_squared=force_sq,
                         necessary_low_state_ceiling=ceiling,
                         ratio_to_ceiling=force_sq/ceiling))
    return rows


def main():
    print(json.dumps(dict(
        status='passed', sharp_scalar_budget=symbolic_budget(),
        independent_hardy_checks=hardy_checks(),
        actual_full_lattice_matrix_checks=full_lattice_checks(),
        earlier_small_force_family=small_force_family(),
        proved_form_bound='Q1(omega)>=(2-15beta)||omega||^2+(beta^2/4) E sum_e |grad_e S|^2 |omega_e|^2',
        state_weight_control_proved=True, new_positive_weak_coupling_gap=False,
        physical_mass_gap_proved=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
