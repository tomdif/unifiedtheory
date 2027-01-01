#!/usr/bin/env python3
"""Check transport stress identities, not a Wilson spectral-gap bound."""
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import ive, roots_chebyu
import sympy as sp

from probe_yang_mills_covariant_noise import face_value, geometry
from probe_yang_mills_flat_residual import curl_matrix_apply
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_local_transport_strain import response


def radial_stress_checks():
    x = sp.symbols('x', real=True)
    nodes, base = roots_chebyu(160)
    rows = []
    for kappa in [0., .7, 8., 32.]:
        weights = base*np.exp(kappa*(nodes-1))
        weights /= weights.sum()
        for degree in [1, 2, 3, 4]:
            f = sp.chebyshevu(degree, x)
            df, ddf = sp.diff(f, x), sp.diff(f, x, 2)
            af = -(1-x*x)*ddf+(3*x-kappa*(1-x*x))*df
            values = np.asarray(sp.lambdify(x, f, 'numpy')(nodes))
            derivatives = np.broadcast_to(sp.lambdify(x, df, 'numpy')(nodes), nodes.shape)
            applied = np.broadcast_to(sp.lambdify(x, af, 'numpy')(nodes), nodes.shape)
            gamma = (1-nodes*nodes)*derivatives**2
            lam = float(weights@gamma/(weights@(values*values)))
            defect = applied-lam*values
            if kappa == 0:
                assert abs(lam-degree*(degree+2)) < 2e-12
                assert max(abs(defect)) < 2e-10
            for a in [sp.Integer(1), -2*x, 1+x*x]:
                div = (1-x*x)*sp.diff(a, x)-3*x*a+kappa*(1-x*x)*a
                strain = ((1-x*x)*sp.diff(a, x)-x*a)*(1-x*x)*df**2
                directional = a*(1-x*x)*df
                dv = np.broadcast_to(sp.lambdify(x, div, 'numpy')(nodes), nodes.shape)
                sv = np.broadcast_to(sp.lambdify(x, strain, 'numpy')(nodes), nodes.shape)
                uf = np.broadcast_to(sp.lambdify(x, directional, 'numpy')(nodes), nodes.shape)
                lhs = 2*float(weights@sv)
                main = float(weights@(dv*(gamma-lam*values**2)))
                correction = 2*float(weights@(defect*uf))
                error = abs(lhs-main-correction)/(1+abs(lhs)+abs(main)+abs(correction))
                assert error < 3e-12
                rows.append(dict(kappa=kappa, degree=degree, vector_coefficient=str(a),
                                 exact_eigenfunction=(kappa == 0),
                                 relative_identity_error=error,
                                 omitted_defect_error=abs(lhs-main)))
    assert max(r['omitted_defect_error'] for r in rows if not r['exact_eigenfunction']) > 1
    return rows


def staples(field, faces):
    """Extract the actual multiaffine Wilson gradient in ambient coordinates."""
    out = np.zeros_like(field)
    for slot in range(4):
        for component in range(4):
            local = field[faces].copy()
            local[:, slot] = np.eye(4)[component]
            real = face_value(local)[:, 0]
            np.add.at(out[:, component], faces[:, slot], real)
    return out


def gradient(field, faces):
    w = staples(field, faces)
    return w-(np.sum(w*field, axis=1)[:, None]*field)


def move(field, tangent, step):
    lengths = np.linalg.norm(tangent, axis=1)
    return (np.cos(step*lengths)[:, None]*field
            +step*np.sinc(step*lengths/math.pi)[:, None]*tangent)


def gauge_checks():
    rng = np.random.default_rng(20261115156)
    sites, edges, faces, _ = geometry(4)
    by_site = {site:i for i, site in enumerate(sites)}
    source, target = np.empty(len(edges), int), np.empty(len(edges), int)
    for (site, mu), edge in edges.items():
        neighbor = list(site)
        neighbor[mu] = (neighbor[mu]+1) % 4
        source[edge], target[edge] = by_site[site], by_site[tuple(neighbor)]
    generators = np.c_[np.zeros(len(sites)), rng.normal(size=(len(sites), 3))]
    def vertical(points):
        # Nonconstant coefficient: the field need not preserve the density.
        coefficient = 1+points[0, 0]
        return coefficient*(qmul(generators[source], points)-qmul(points, generators[target]))
    rows = []
    for width in [.2, .8, 1.7]:
        field = qexp(width*rng.normal(size=(len(edges), 3)))
        for label, selected in [('action', faces), ('one_plaquette', faces[:1])]:
            tangent = gradient(field, selected)
            tangent /= np.linalg.norm(tangent)
            pairing = float(np.sum(tangent*vertical(field)))
            step = 2e-6
            derivative = (vertical(move(field, tangent, step))-vertical(move(field, tangent, -step)))/(2*step)
            contraction = float(np.sum(tangent*derivative))
            assert abs(pairing) < 2e-12 and abs(contraction) < 2e-8
            rows.append(dict(width=width, observable=label, horizontal_pairing_error=abs(pairing),
                             gauge_strain_error=abs(contraction)))
    return rows


def local_flow(field, faces, beta):
    w = staples(field, faces)
    norms = np.linalg.norm(w, axis=1)
    s = np.sum(w*field, axis=1)
    force = w-s[:, None]*field
    # These highly symmetric configurations have very few distinct fibers.
    # Rounding only keys avoids repeating quadrature hundreds of times;
    # its error is separately below the finite-difference tolerance.
    keys = np.round(np.c_[beta*norms, np.clip(s/norms, -1, 1)], 14)
    unique, reverse = np.unique(keys, axis=0, return_inverse=True)
    values = np.array([response(float(k), float(x))[0] for k, x in unique])[reverse]
    return values[:, None]*force/4


def invariant_gradient_limit():
    side = 4
    sites, edges, faces, _ = geometry(side)
    center = np.zeros((len(edges), 4))
    direction = np.zeros((len(edges), 3))
    for (site, mu), edge in edges.items():
        center[edge, 0] = (-1)**sum(site[:mu])
        sign = (-1)**sum(site)
        if mu == 0:
            direction[edge, 0] = sign/math.sqrt(2)
        elif mu == 1:
            direction[edge, 0] = -sign/math.sqrt(2)
    direction /= np.linalg.norm(direction)
    k_direction, _ = curl_matrix_apply(direction, faces)
    assert np.linalg.norm(k_direction-16*direction) < 1e-12
    assert max(abs(face_value(center[faces])[:, 0]+1)) == 0
    assert np.linalg.norm(gradient(center, faces)) == 0
    rows = []
    for beta in [0., 2., 32.]:
        m = float(ive(2, 6*beta)/ive(1, 6*beta)) if beta else 0.
        predicted = 4*(1+m)/3
        for epsilon in [.1, .01, .001]:
            field = qmul(qexp(epsilon*direction), center)
            g = gradient(field, faces)
            norm = np.linalg.norm(g)
            assert norm > 0
            tangent = g/norm
            ambient_limit = qmul(np.c_[np.zeros(len(edges)), direction], center)
            alignment = float(np.sum(tangent*ambient_limit))
            assert alignment > .999
            step = 2e-6
            derivative = (local_flow(move(field, tangent, step), faces, beta)
                          -local_flow(move(field, tangent, -step), faces, beta))/(2*step)
            strain = float(np.sum(tangent*derivative))
            # Independent exact formula along this commuting plane wave.
            # Its finite-displacement correction depends on beta; a small
            # beta-independent Taylor tolerance would be unjustified.
            scale = math.sqrt(2*len(sites))
            t = epsilon/scale
            s = -2*math.cos(4*t)-4*math.cos(2*t)
            r = 2*math.sin(4*t)+4*math.sin(2*t)
            sp_ = (8*math.sin(4*t)+8*math.sin(2*t))/scale
            rp = (8*math.cos(4*t)+8*math.cos(2*t))/scale
            w = math.hypot(s, r)
            wp = (s*sp_+r*rp)/w
            x = s/w
            xp = sp_/w-s*wp/(w*w)
            y, yk, ayx = response(beta*w, x)
            yp = beta*wp*yk+xp*ayx/(1-x*x)
            finite_exact = (y*scale*rp+yp*scale*r)/4
            formula_error = abs(strain-finite_exact)
            assert formula_error < 2e-7
            error = abs(strain-predicted)
            if epsilon == .001:
                assert error < 2e-5
            rows.append(dict(beta=beta, displacement=epsilon, observable='Wilson action V',
                             exact_low_eigenstate=False, strain=strain,
                             central_limit=predicted, limit_error=error,
                             finite_displacement_exact=finite_exact,
                             finite_formula_error=formula_error,
                             normalized_gradient_alignment=alignment,
                             gradient_norm_over_displacement=norm/epsilon))
        errors = [row['limit_error'] for row in rows if row['beta'] == beta]
        assert errors[1] < errors[0]/50 and errors[2] < errors[1]/50
    return rows


def signed_measure_checks():
    # Finite-dimensional algebra for (8), explicitly not a Wilson operator.
    rng = np.random.default_rng(20261115157)
    rates = np.array([0., .001, .4, 4., 6., 20.])
    f = rng.normal(size=len(rates))
    f[0] = 0
    g = rng.normal(size=len(rates))
    masses = f*g
    negative_variation = -sum(np.minimum(masses, 0))
    rows = []
    for time in [.01, 1., 100., 1e5]:
        stress_twice = -sum((1-np.exp(-time*rates))*masses)
        direct = -np.dot(f-np.exp(-time*rates)*f, g)
        assert abs(stress_twice-direct) < 1e-14
        assert stress_twice <= negative_variation+1e-14
        rows.append(dict(time=time, twice_strain=stress_twice,
                         negative_variation_bound=negative_variation))
    assert min(masses) < 0 < max(masses)
    return rows


def main():
    result = dict(status='PASS', physical_mass_gap_proved=False,
                  Wilson_low_state_residual_proved=False,
                  radial_stress=radial_stress_checks(), gauge=gauge_checks(),
                  invariant_gradient_limit=invariant_gradient_limit(),
                  signed_measure_algebra=signed_measure_checks())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-transport-stress-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                          radial_cases=len(result['radial_stress']),
                          maximum_radial_error=max(r['relative_identity_error'] for r in result['radial_stress']),
                          gauge_cases=len(result['gauge']),
                          maximum_gauge_strain_error=max(r['gauge_strain_error'] for r in result['gauge']),
                          invariant_gradient_cases=len(result['invariant_gradient_limit']),
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
