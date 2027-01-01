#!/usr/bin/env python3
"""Diagnostics for exact conditional twist traces and their logical limits.

The lattice action identities are checked on actual SU2 fields. The finite
quadrature and circle checks are separate algebraic models; neither is a
Wilson marginal calculation or an estimate of its low eigenstates.
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad

from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_four_colour_gap import lattice
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_stable_flux_holonomy import full_field

ROOT = Path(__file__).resolve().parents[1]


def conjugate(q, h):
    return qmul(qmul(h, q), qinv(h))


def axis_exp(angle):
    return qexp(np.array([0., 0., angle]))


def layer_action(x, layer_sides, h3):
    n0, n1, n3 = layer_sides
    total = 0.
    for y in itertools.product(range(n0), range(n1), range(n3)):
        y0 = ((y[0]+1) % n0, y[1], y[2])
        y1 = (y[0], (y[1]+1) % n1, y[2])
        y3 = (y[0], y[1], (y[2]+1) % n3)
        h01 = qmul(qmul(qmul(x[y+(0,)], x[y0+(1,)]),
                       qinv(x[y1+(0,)])), qinv(x[y+(1,)]))
        total += 1-h01[0]
        for mu in (0, 1):
            hmu3 = qmul(qmul(qmul(x[y+(mu,)], h3),
                            qinv(x[y3+(mu,)])), qinv(h3))
            total += 1-hmu3[0]
    return total


def geometry_checks():
    rng = np.random.default_rng(2026111583)
    rows = []
    for sides in ((4, 4, 4, 4), (4, 4, 6, 4), (4, 6, 4, 6)):
        sites, edges, faces, _ = lattice(sides)
        length = sides[2]
        layer_sides = (sides[0], sides[1], sides[3])
        for phi, alpha3 in ((0., .31), (.23, -.42), (math.pi/2, math.pi/8),
                            (math.pi, .19), (2.27, -.7)):
            h, h3 = axis_exp(phi/length), axis_exp(alpha3)
            x = rng.normal(size=(length,)+layer_sides+(2, 4))
            x /= np.linalg.norm(x, axis=-1, keepdims=True)
            field = np.zeros((len(edges), 4))
            for (site, mu), edge in edges.items():
                r = site[2]
                y = (site[0], site[1], site[3])
                field[edge] = x[(r,)+y+(mu,)] if mu < 2 else h if mu == 2 else h3
            hol, _, _ = gradients(field, faces)
            full_action = float(np.sum(1-hol[:, 0]))
            v = sum(layer_action(x[r], layer_sides, h3) for r in range(length))
            distributed = v+sum(float(np.sum(1-np.sum(
                x[r]*conjugate(x[(r+1) % length], h), axis=-1)))
                for r in range(length))
            y = np.array([conjugate(x[r], axis_exp(r*phi/length))
                          for r in range(length)])
            seam_v = sum(layer_action(y[r], layer_sides, h3) for r in range(length))
            seam = seam_v+sum(float(np.sum(1-np.sum(y[r]*y[r+1], axis=-1)))
                             for r in range(length-1))
            seam += float(np.sum(1-np.sum(y[-1]*conjugate(y[0], axis_exp(phi)), axis=-1)))
            error = max(abs(full_action-distributed), abs(full_action-seam), abs(v-seam_v))
            assert error < 2e-11
            # A separate exact charged-amplitude bound for the frozen3 faces.
            qtotal = float(np.sum(x[..., 1:3]**2))
            d3 = min(2-2*math.cos(2*alpha3+2*math.pi*j/sides[3])
                     for j in range(sides[3]))
            spectator_action = float(np.sum(1-np.sum(
                x*conjugate(np.roll(x, -1, axis=3), h3), axis=-1)))
            spectator_from_faces = float(np.sum(1-hol.reshape(-1, 6, 4)[:, [2, 4], 0]))
            spectator_error = abs(spectator_action-spectator_from_faces)
            assert spectator_error < 2e-11
            assert spectator_action >= .5*d3*qtotal-2e-11
            # The seam response uses only the two charged quaternion components.
            moved = conjugate(y[0], axis_exp(phi))
            b_direct = float(np.sum(y[-1]*(moved-y[0])))
            b_charged = float(np.sum(y[-1, ..., 1:3]*(moved[..., 1:3]-y[0, ..., 1:3])))
            qlast = float(np.sum(y[-1, ..., 1:3]**2))
            qfirst = float(np.sum(y[0, ..., 1:3]**2))
            assert abs(b_direct-b_charged) < 2e-12
            assert abs(b_direct) <= 2*abs(math.sin(phi))*math.sqrt(qlast*qfirst)+2e-12
            rows.append(dict(sides=sides, phi=phi, alpha3=alpha3,
                             full_action=full_action, maximum_error=error,
                             spectator_identity_error=spectator_error, charged_minimum=d3,
                             charged_coercivity_margin=spectator_action-.5*d3*qtotal,
                             seam_charged_identity_error=abs(b_direct-b_charged)))

    # The stationary flux family is among the exteriors compared in the note.
    flux_rows = []
    for phi in (0., .23, math.pi/2-.1, math.pi/2, 2.27, math.pi):
        _, flux_edges, flux_faces, field = full_field(math.pi/8)
        for (site, mu), edge in flux_edges.items():
            if mu == 2:
                field[edge] = axis_exp(phi/4)
        hol, _, force = gradients(field, flux_faces)
        action = float(np.sum(1-hol[:, 0]))
        err = abs(action-256*(1-math.cos(math.pi/8)))
        force_max = float(np.linalg.norm(force, axis=-1).max())
        assert err < 2e-12 and force_max < 2e-14
        flux_rows.append(dict(phi=phi, action_error=err, maximum_force=force_max))
    return rows, flux_rows


def quadrature_checks():
    """Invariant finite quadrature: a diagnostic of the operator algebra only."""
    rng = np.random.default_rng(2026111584)
    rows = []
    for order in (8, 12):
        base = rng.normal(size=(2, 2, 4))
        base /= np.linalg.norm(base, axis=-1, keepdims=True)
        states = np.array([conjugate(b, axis_exp(math.pi*j/order))
                           for b in base for j in range(order)])
        size = len(states)
        # Conjugation-invariant layer action and cutoff with nonzero support.
        v = 1-np.sum(states[:, 0]*states[:, 1], axis=-1)
        chi = .2+.8*np.exp(-3*(1-states[:, 0, 0])**2)
        for beta in (.1, 1., 4.):
            w = chi*np.exp(-beta*v)
            dot = np.einsum('alc,blc->ab', states, states)
            t = np.exp(-beta*(2-dot))/size
            k = np.sqrt(w[:, None]*w[None, :])*t
            eigenvalues = np.linalg.eigvalsh(k)
            assert eigenvalues.min() > -2e-14
            a = math.exp(-4*beta)  # This diagnostic has two layer links.
            rho = 1-a
            top = float(eigenvalues[-1])
            spectral_ratio = float(eigenvalues[-2]/top)
            assert spectral_ratio <= rho+2e-14
            assert top >= a*float(np.trace(k))-2e-14
            k4 = np.linalg.matrix_power(k, 4)
            qvalues = np.sum(states[:, :, 1:3]**2, axis=(1, 2))
            mean_q = float(qvalues@np.diag(k4)/np.trace(k4))
            pair_law = k*np.linalg.matrix_power(k, 3).T/np.trace(k4)
            charged = states[:, :, 1:3]
            quarter_turn = charged@np.array([[0., 1.], [-1., 0.]])
            current = np.einsum('ali,bli->ab', charged, quarter_turn)
            current_mean = float(np.sum(pair_law*current))
            assert abs(current_mean) < 2e-14
            values = []
            commutator_error = 0.
            chain_error = 0.
            distributed_error = 0.
            for shift in range(order):
                perm = np.array([b*order+(j+shift) % order
                                 for b in range(2) for j in range(order)])
                commutator_error = max(commutator_error,
                                       float(np.max(np.abs(k[np.ix_(perm, perm)]-k))))
                trace_value = float(np.sum(k4[np.arange(size), perm]))
                # Independently sum the four-edge chain with its twisted seam.
                direct = float(np.einsum('ab,bc,cd,da->', k, k, k, k[:, perm],
                                          optimize=False))
                chain_error = max(chain_error, abs(trace_value-direct))
                values.append(trace_value)
                jensen_lower = math.exp(-2*beta*abs(math.sin(math.pi*shift/order))*mean_q)
                assert trace_value/np.trace(k4) >= jensen_lower-2e-13
                # Choose angles whose quarter-twist keeps this finite grid
                # invariant, so change of variables is exact for the quadrature.
                if shift % 4 == 0:
                    phi = math.pi*shift/order
                    rotated = conjugate(states, axis_exp(phi/4))
                    td = np.exp(-beta*(2-np.einsum('alc,blc->ab', states, rotated)))/size
                    kd = np.sqrt(w[:, None]*w[None, :])*td
                    distributed_trace = float(np.trace(np.linalg.matrix_power(kd, 4)))
                    distributed_error = max(distributed_error, abs(distributed_trace-trace_value))
                    lower = math.exp(-8*beta*math.sin(phi/4)**2*mean_q)
                    assert distributed_trace/np.trace(k4) >= lower-2e-13
            coefficients = np.fft.fft(values)/order
            assert commutator_error < 2e-14 and chain_error < 2e-13
            assert distributed_error < 2e-13
            assert abs(coefficients.imag).max() < 2e-14
            assert coefficients.real.min() > -2e-14
            assert min(values) > 0 and max(values[1:]) < values[0]
            defect = 1-min(values)/values[0]
            proved_defect = 2/a*rho**3
            assert defect <= proved_defect+2e-14
            rows.append(dict(order=order, beta=beta,
                             smallest_kernel_eigenvalue=float(eigenvalues.min()),
                             minimum_discrete_charge_coefficient=float(coefficients.real.min()),
                             largest_nontrivial_twist_ratio=max(values[1:])/values[0],
                             spectral_ratio=spectral_ratio, proved_spectral_ratio=rho,
                             untwisted_charged_mean=mean_q,
                             mean_antisymmetric_current=current_mean,
                             distributed_twist_error=distributed_error,
                             twist_defect=defect, proved_twist_defect=proved_defect,
                             commutator_error=commutator_error, chain_error=chain_error))
    return rows


def small_ball_checks():
    rng = np.random.default_rng(2026111585)
    sites, edges, faces, _ = lattice((4, 4, 4, 4))
    integrated = [edge for (site, mu), edge in edges.items() if mu < 2]
    count = len(integrated)
    rows = []
    for beta in (1., 4., 16., 256.):
        radius = 1/math.sqrt(beta)
        tangent = rng.normal(size=(count, 3))
        tangent /= np.linalg.norm(tangent, axis=-1, keepdims=True)
        tangent *= (radius*rng.uniform(size=count)**(1/3))[:, None]
        field = np.zeros((len(edges), 4))
        field[:, 0] = 1.
        field[integrated] = qexp(tangent)
        for (site, mu), edge in edges.items():
            if mu == 3:
                field[edge] = axis_exp(math.pi/8)
        haar_volume = (radius-math.sin(2*radius)/2)/math.pi
        haar_lower = radius**3/(6*math.pi)
        assert haar_volume >= haar_lower
        for phi in (0., .7, math.pi/2):
            for (site, mu), edge in edges.items():
                if mu == 2:
                    field[edge] = axis_exp(phi/4)
            hol, _, _ = gradients(field, faces)
            action = float(np.sum(1-hol[:, 0]))
            bound = 8*count/beta
            assert action <= bound
            rows.append(dict(beta=beta, phi=phi, action=action, proved_action_bound=bound,
                             haar_ball_volume=haar_volume, proved_haar_lower=haar_lower))
    return rows


def wrapped_heat(theta, tau):
    # Seven images suffice for these numerical checks; no truncated sum is
    # used in the analytical theorem, which uses the exact wrapped Gaussian.
    return sum(math.exp(-(theta-2*math.pi*j)**2/(4*tau))
               for j in range(-3, 4))/math.sqrt(4*math.pi*tau)


def trial(theta):
    a = abs(theta)
    return 1. if a <= math.pi/4 else -1. if a >= 3*math.pi/4 else 2-4*a/math.pi


def circle_checks():
    epsilon, length = .25, 4
    p = (1+(1-2*epsilon)**length)/2
    assert p == 17/32 and p*(1-p) == 255/1024
    rows = []
    breaks = [-math.pi, -3*math.pi/4, -math.pi/4, 0.,
              math.pi/4, 3*math.pi/4, math.pi]
    for tau in (.1, .05, .02, .01, .005):
        def density(theta):
            return p*wrapped_heat(theta, tau)+(1-p)*wrapped_heat(theta-math.pi, tau)

        def integrate(fun):
            return sum(quad(fun, a, b, epsabs=1e-30, epsrel=2e-12, limit=200)[0]
                       for a, b in zip(breaks[:-1], breaks[1:]))

        mass = integrate(density)
        mean = integrate(lambda theta: trial(theta)*density(theta))
        second = integrate(lambda theta: trial(theta)**2*density(theta))
        energy = (16/math.pi**2)*sum(quad(density, a, b, epsabs=1e-30,
                                        epsrel=2e-12, limit=200)[0]
                    for a, b in ((-3*math.pi/4, -math.pi/4), (math.pi/4, 3*math.pi/4)))
        variance = second-mean**2
        delta = 2*math.exp(-math.pi**2/(64*tau))
        rayleigh = energy/variance
        bound = 32/(math.pi**2*p*(1-p))*math.exp(-math.pi**2/(64*tau))
        assert abs(mass-1) < 1e-12 and delta <= .5
        assert energy <= (16/math.pi**2)*delta
        assert variance >= 4*p*(1-p)*(1-delta)**2
        assert 0 < rayleigh < bound
        # Fourier representation of the positive-transfer trace.
        trace_error = 0.
        for theta in (0., .4, math.pi/2, 3*math.pi/4, math.pi):
            n = np.arange(-160, 161)
            coeff = np.exp(-tau*n*n)*(p+(1-p)*(-1.)**n)
            trace = np.sum(coeff*np.exp(1j*n*theta))/(2*math.pi)
            trace_error = max(trace_error, abs(trace-density(theta)))
        assert trace_error < 2e-12
        assert density(math.pi) < density(0.)
        assert density(math.pi) > density(3*math.pi/4)
        rows.append(dict(tau=tau, p=p, mass_error=abs(mass-1),
                         variance=variance, rayleigh_upper_bound=rayleigh,
                         proved_upper_bound=bound, fourier_trace_error=float(trace_error),
                         secondary_peak_ratio=density(math.pi)/density(0.)))
    return rows


def main():
    geometry, flux = geometry_checks()
    quadrature = quadrature_checks()
    circle = circle_checks()
    balls = small_ball_checks()
    data = dict(status='PASS',
                scope='Exact action identities and separate algebraic diagnostics; no Wilson gap claim',
                geometry=geometry, flux=flux, quadrature=quadrature, circle=circle,
                small_balls=balls,
                n4_charged_amplitude_beta_power=12*128/(2-math.sqrt(2)),
                n4_improved_direct_beta_power=3*4**4)
    destination = ROOT/'tmp/ym-holonomy-twist-diagnostic.json'
    destination.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status=data['status'], geometry_cases=len(geometry),
                          flux_cases=len(flux), quadrature_cases=len(quadrature),
                          circle_cases=len(circle),
                          small_ball_cases=len(balls),
                          maximum_geometry_error=max(row['maximum_error'] for row in geometry),
                          minimum_circle_rayleigh=min(row['rayleigh_upper_bound'] for row in circle),
                          output=str(destination)), indent=2))


if __name__ == '__main__':
    main()
