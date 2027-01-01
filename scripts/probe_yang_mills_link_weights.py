#!/usr/bin/env python3
"""Check linkwise Wilson weights and their remaining small-field defect.

All calculations use nonlinear SU2 fields. The near-center form estimate
is proved in the companion note; these checks are not a mass-gap proof.
"""
import json
import math

import numpy as np

from probe_yang_mills_covariant_noise import adjoint, geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_plaquette_lyapunov import center_field, radius, word_jet
from probe_yang_mills_linearized_blocking import qmul


def switching_derivatives(energy):
    # f=0 below1/2; f=u^3-u^4/2 for u=energy-1/2 in[0,1];
    # f=energy-1 above3/2. This is C2 and suffices for the identity.
    u = np.clip(energy-.5, 0., 1.)
    return 3*u*u-2*u*u*u, 6*u*(1-u)


def local_drift(edge, beta, faces, hol, grad_p, grad_s):
    selected = np.flatnonzero(np.any(faces == edge, axis=1))
    assert len(selected) == 6
    first, second = switching_derivatives(1-hol[selected, 0])
    ga = np.zeros_like(grad_s)
    np.add.at(ga, faces[selected].ravel(),
              (first[:, None, None]*grad_p[selected]).reshape(-1, 3))
    lap = np.sum(12*first*hol[selected, 0]
                 +4*second*np.sum(hol[selected, 1:]**2, axis=-1))
    drift = -beta*lap+beta*beta*np.sum(ga*(grad_s-ga))
    return float(drift), int(np.sum(hol[selected, 0] < 0))


def near_center_checks():
    rng = np.random.default_rng(2026111473)
    rows = []
    for n in (4, 6):
        sites, edges, faces, _ = geometry(n)
        for kind in ('flat', 'seam', 'homogeneous', 'central_links'):
            center = (np.tile([1., 0., 0., 0.], (len(edges), 1)) if kind == 'flat'
                      else center_field(n, kind, sites, edges, rng))
            for beta in (.1, 1., 100., 10000.):
                for scale in ('previous_radius', 'thin_radius'):
                    delta = radius(beta) if scale == 'previous_radius' else 1/(36*(1+beta))
                    v = rng.normal(size=(len(edges), 3))
                    v /= np.linalg.norm(v, axis=1, keepdims=True)
                    v *= (delta/4)*rng.uniform(.2, 1., size=(len(edges), 1))
                    field = qmul(qexp(v), center)
                    hol, grad_p, grad_s = gradients(field, faces)
                    distance = np.sqrt(2*(1-np.abs(hol[:, 0])))
                    assert float(distance.max()) <= delta+2e-11
                    chosen = rng.choice(len(edges), 8, replace=False)
                    tangent = np.zeros((len(edges), 3))
                    tangent[chosen] = rng.normal(size=(8, 3))
                    tangent /= np.linalg.norm(tangent)
                    weighted_drift = negative_weight = 0.
                    for e in chosen:
                        drift, count = local_drift(e, beta, faces, hol, grad_p, grad_s)
                        lower = beta*count*(12-(6+20*beta)*delta**2)
                        assert drift >= lower-3e-7
                        norm2 = float(tangent[e]@tangent[e])
                        weighted_drift += drift*norm2
                        negative_weight += count*norm2
                    js = word_jet(field, faces, tangent)
                    hessian = float(-np.sum(js[2][:, 0]))
                    actual = 2+weighted_drift+beta*hessian
                    lower = 2-18*beta*delta
                    lower += beta*(8-(6+20*beta)*delta**2)*negative_weight
                    assert actual >= lower-3e-7
                    if scale == 'thin_radius':
                        assert lower >= 1.5+7*beta*negative_weight-3e-7
                    rows.append(dict(side=n, center=kind, beta=beta, scale=scale,
                                     radius=delta, incident_negative_weight=negative_weight,
                                     tested_potential_form=actual, certified_lower_bound=lower))
    return rows


def small_field_checks():
    n = 4
    sites, edges, faces, _ = geometry(n)
    rows = []
    for theta in (.02, .1, .2):
        field = np.tile([1., 0., 0., 0.], (len(edges), 1))
        tangent = np.zeros((len(edges), 3))
        for x in sites:
            field[edges[x, 0]] = qexp(np.array([theta, 0., 0.]))
            field[edges[x, 1]] = qexp(np.array([0., theta, 0.]))
            tangent[edges[x, 0]] = [1., 0., 0.]
            tangent[edges[x, 1]] = [0., -1., 0.]
        tangent /= np.linalg.norm(tangent)
        hol, grad_p, grad_s = gradients(field, faces)
        energies = 1-hol[:, 0]
        first, second = switching_derivatives(energies)
        assert np.max(energies) < .5
        assert np.all(first == 0) and np.all(second == 0)
        js = word_jet(field, faces, tangent)
        hessian = float(-np.sum(js[2][:, 0]))
        expected = -4*math.sin(theta)**2
        assert abs(hessian-expected) < 3e-14
        # Check the actual gauge-horizontal constraint independently.
        idx = {x: i for i, x in enumerate(sites)}
        divergence = np.zeros((len(sites), 3))
        rotations = adjoint(field)
        for (x, axis), e in edges.items():
            y = list(x)
            y[axis] = (y[axis]+1) % n
            divergence[idx[x]] += tangent[e]
            divergence[idx[tuple(y)]] -= rotations[e].T@tangent[e]
        assert np.max(np.abs(divergence)) < 3e-14
        for parameter in (.25, 1.):
            beta = parameter/(math.sin(theta)**2)
            value = 2+beta*hessian
            assert abs(value-(2-4*parameter)) < 3e-10
            rows.append(dict(side=n, angle=theta, beta=beta,
                             maximum_plaquette_energy=float(energies.max()),
                             hessian_value=hessian, exact_hessian=expected,
                             link_weight_derivatives_vanish=True,
                             horizontal_error=float(np.abs(divergence).max()),
                             remaining_potential_form=value))
    return rows


def main():
    near = near_center_checks()
    small = small_field_checks()
    print(json.dumps(dict(
        status='passed', near_center_cases=near, small_field_cases=small,
        global_weight_identity=True,
        positive_bound_scope='all-central-near neighborhood of radius 1/[36(1+beta)]',
        proved_local_bound='Q1 >= (3/2)||omega||^2 + 7 beta integral sum_e b_e |omega_e|^2',
        global_coercivity_proved=False, physical_gap_proved=False,
        lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
