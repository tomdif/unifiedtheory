#!/usr/bin/env python3
"""Check exact Killing transport identities and Wilson quadratic action control.

The circle/product-circle eigenfunctions below are exact separate diffusion
models. Wilson checks use the full nonlinear4D action, but do not compute
a Wilson eigenstate or control the unpaid boundary-gradient weight.
"""
import json
import math
from pathlib import Path

import numpy as np
import sympy as sym

from probe_yang_mills_covariant_noise import adjoint
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_plaquette_lyapunov import word_jet
from probe_yang_mills_stable_flux_holonomy import full_field

ROOT = Path(__file__).resolve().parents[1]


def exact_circle_functions():
    x, amplitude = sym.symbols('x amplitude', real=True)
    f = sym.cos(x)+amplitude*sym.cos(3*x)
    denominator = 1-3*amplitude+12*amplitude*sym.cos(x)**2
    potential = 4*sym.log(denominator)/(3*(1+amplitude))
    eigenvalue = (1+9*amplitude)/(1+amplitude)
    residual = -sym.diff(f, x, 2)+sym.diff(potential, x)*sym.diff(f, x)-eigenvalue*f
    assert sym.trigsimp(sym.expand_trig(residual)) == 0
    chi = sym.Rational(3, 5)+sym.cos(x)/4+sym.sin(2*x)/16
    expressions = [f, sym.diff(f, x), sym.diff(f, x, 2), potential,
                   sym.diff(potential, x), sym.diff(potential, x, 2),
                   chi, sym.diff(chi, x), sym.diff(chi, x, 2)]
    return sym.lambdify((x, amplitude), expressions, 'numpy')


def circle_checks(evaluate):
    x = 2*math.pi*np.arange(4096)/4096
    rows = []
    for amplitude in (-.10, -.06, -.02, .04, .12, .22):
        f, df, ddf, potential, a, b, raw_chi, raw_dchi, raw_ddchi = evaluate(x, amplitude)
        eigenvalue = (1+9*amplitude)/(1+amplitude)
        weight = np.exp(-potential); weight /= weight.mean()
        k = a*a-b
        residual = np.max(abs(-ddf+a*df-eigenvalue*f))
        assert residual < 3e-13
        assert abs(np.mean(weight*(df*df-eigenvalue*f*f))) < 3e-12
        for localized in (False, True):
            chi = raw_chi if localized else np.ones_like(x)
            dchi = raw_dchi if localized else np.zeros_like(x)
            ddchi = raw_ddchi if localized else np.zeros_like(x)
            chi2_prime = 2*chi*dchi
            chi2_second = 2*dchi*dchi+2*chi*ddchi
            measure_second = chi*chi*k-2*a*chi2_prime+chi2_second
            lhs = np.mean(weight*((dchi*df+chi*ddf)**2-eigenvalue*(chi*df)**2))
            bulk = .5*np.mean(weight*measure_second*(df*df-eigenvalue*f*f))
            boundary = np.mean(weight*(dchi*dchi*df*df+df*df*(a*chi2_prime-chi2_second)))
            error = abs(lhs-bulk-boundary)
            assert error < 3e-11
            rows.append(dict(amplitude=amplitude, localized=localized,
                             eigenvalue=eigenvalue, eigen_residual=float(residual),
                             identity_error=float(error), boundary=float(boundary)))
    return rows


def invariant_cutoff_checks(evaluate):
    grid = 2*math.pi*np.arange(512)/512
    rows = []
    for ax in (-.07, .04, .13):
        for ay in (-.04, .08):
            f, df, ddf, vx, a, b, _, _, _ = [np.asarray(v)[:, None] for v in evaluate(grid, ax)]
            g, dg, _, vy, _, _, chi, dchi, _ = [np.asarray(v)[None, :] for v in evaluate(grid, ay)]
            eigenvalue = (1+9*ax)/(1+ax)+(1+9*ay)/(1+ay)
            weight = np.exp(-vx-vy); weight /= weight.mean()
            fx, fy = df*g, f*dg
            dx_xf, dy_xf = ddf*g, df*dg
            lhs = np.mean(weight*((chi*dx_xf)**2+(dchi*fx+chi*dy_xf)**2
                                  -eigenvalue*(chi*fx)**2))
            bulk = .5*np.mean(weight*chi*chi*(a*a-b)*(fx*fx+fy*fy-eigenvalue*(f*g)**2))
            cutoff = np.mean(weight*dchi*dchi*fx*fx)
            mixed = np.mean(weight*a*fx*(2*chi*dchi)*fy)
            error = abs(lhs-bulk-cutoff-mixed)
            assert error < 3e-11
            assert abs(mixed) > 1e-7
            rows.append(dict(amplitudes=[ax, ay], eigenvalue=eigenvalue,
                             invariant_cutoff_identity_error=float(error),
                             nonzero_mixed_boundary_term=float(mixed)))
    return rows


def volume_preserving_shear_checks(evaluate):
    grid = 2*math.pi*np.arange(512)/512
    speed, derivative = (1+.2*np.cos(grid))[:, None], (-.2*np.sin(grid))[:, None]
    rows = []
    for ax, ay in ((-.07, .08), (.04, -.04), (.13, .08)):
        f, df, _, vx, _, _, raw_chi, raw_dchi, _ = [np.asarray(v)[:, None] for v in evaluate(grid, ax)]
        g, dg, ddg, vy, vy_prime, vy_second, _, _, _ = [np.asarray(v)[None, :] for v in evaluate(grid, ay)]
        eigenvalue = (1+9*ax)/(1+ax)+(1+9*ay)/(1+ay)
        weight = np.exp(-vx-vy); weight /= weight.mean()
        fx, fy = df*g, f*dg
        psi = speed*fy
        psi_x, psi_y = (derivative*f+speed*df)*dg, speed*f*ddg
        a, b = speed*vy_prime, speed**2*vy_second
        tensor_b = 2*derivative*fx*fy
        tensor_c = 2*derivative**2*fy**2
        for localized in (False, True):
            chi = raw_chi if localized else np.ones_like(grid)[:, None]
            dchi = raw_dchi if localized else np.zeros_like(grid)[:, None]
            lhs = np.mean(weight*((dchi*psi+chi*psi_x)**2+(chi*psi_y)**2
                                  -eigenvalue*(chi*psi)**2))
            bulk = .5*np.mean(weight*chi**2*((a*a-b)*(fx*fx+fy*fy-eigenvalue*(f*g)**2)
                                           +2*a*tensor_b+tensor_c))
            boundary = np.mean(weight*(dchi**2*psi**2
                                       +psi*(2*chi*dchi)*(derivative*fy+a*fx)))
            error = abs(lhs-bulk-boundary)
            assert error < 3e-11
            rows.append(dict(amplitudes=[ax, ay], localized=localized,
                             full_nonisometric_identity_error=float(error),
                             metric_deformation_contribution=float(np.mean(weight*chi**2
                                                                           *(2*a*tensor_b+tensor_c))/2)))
    return rows


def wilson_checks():
    sites, edges, faces, base = full_field(0.)
    mu = np.array([direction for (x, direction), edge in edges.items()])
    rng = np.random.default_rng(2026111599)
    seed = np.zeros((len(base), 3)); seed[mu >= 2, 2] = 1.
    assert np.sum(seed*seed) == 512

    def shift(field, parameters):
        phase = np.zeros_like(seed); phase[:, 2] = np.asarray(parameters)[mu]
        return qmul(field, qexp(phase))

    def derivatives(field, tangent=None):
        if tangent is None:
            tangent = np.einsum('eij,ej->ei', adjoint(field), seed)
        jet = word_jet(field, faces, tangent)
        return -float(jet[1][:, 0].sum()), -float(jet[2][:, 0].sum())

    centers = [np.zeros(4), np.array([0., 0., math.pi/8, math.pi/8]),
               np.array([0., 0., .33, .33])]
    centers += list(rng.uniform(-math.pi, math.pi, size=(9, 4)))
    rows, field_samples = [], []
    for parameters in centers:
        center = shift(base, parameters)
        _, _, force = gradients(center, faces)
        assert np.max(abs(force)) < 5e-13
        tangent = rng.normal(size=seed.shape); tangent /= np.linalg.norm(tangent)
        for radius in (0., .003, .03, .15):
            field = qmul(qexp(radius*tangent), center)
            a, b = derivatives(field)
            assert abs(a) <= 48*radius**2+3e-11
            assert abs(b) <= 192*radius**2+3e-11
            rows.append(dict(parameters=parameters.tolist(), radius=radius,
                             action_first=a, action_second=b,
                             first_quadratic_bound=48*radius**2,
                             second_quadratic_bound=192*radius**2))
            if radius == .03:
                field_samples.append(field)

    fourier_rows = []
    for field in field_samples[:4]:
        h = rng.normal(size=seed.shape); h /= np.linalg.norm(h)
        samples = []
        for t in 2*math.pi*np.arange(16)/16:
            moved = shift(field, [0., 0., t, t])
            # Right multiplication leaves left-trivialized tangent h unchanged.
            samples.append(-float(word_jet(moved, faces, h)[2][:, 0].sum()))
        coefficients = np.fft.fft(samples)/16
        frequencies = np.fft.fftfreq(16, 1/16)
        first = np.sum(1j*frequencies*coefficients)
        second = np.sum(-frequencies**2*coefficients)
        tail = float(np.max(abs(coefficients[abs(frequencies) > 4])))
        assert tail < 2e-13
        assert abs(first.imag) < 2e-13 and abs(second.imag) < 2e-12
        assert abs(first.real) <= 96 and abs(second.real) <= 384
        fourier_rows.append(dict(action_first_hessian=float(first.real),
                                  action_second_hessian=float(second.real),
                                  forbidden_frequency_tail=tail))

    index = {x: i for i, x in enumerate(sites)}
    sources = np.array([index[x] for (x, direction), edge in edges.items()])
    gauge_rows = []
    for field in field_samples[:6]:
        gauges = qexp(rng.normal(size=(len(sites), 3)))
        moved = np.empty_like(field)
        for (x, direction), edge in edges.items():
            y = list(x); y[direction] = (y[direction]+1) % 4
            moved[edge] = qmul(qmul(gauges[index[x]], field[edge]), qinv(gauges[index[tuple(y)]]))
        velocity = np.einsum('eij,ej->ei', adjoint(field), seed)
        moved_velocity = np.einsum('eij,ej->ei', adjoint(gauges[sources]), velocity)
        error = float(np.max(abs(np.array(derivatives(moved, moved_velocity))-derivatives(field))))
        assert error < 3e-11
        gauge_rows.append(dict(gauge_derivative_error=error))
    return rows, fourier_rows, gauge_rows


def covariant_flow_checks():
    sites, edges, faces, base = full_field(0.)
    volume, length = len(sites), math.sqrt(512)
    index = {x: i for i, x in enumerate(sites)}
    p01 = faces[::6]
    targets = np.empty(len(base), dtype=int)
    directions = np.empty(len(base), dtype=int)
    for (x, mu), edge in edges.items():
        y = list(x); y[mu] = (y[mu]+1) % 4
        targets[edge], directions[edge] = index[tuple(y)], mu
    rng = np.random.default_rng(2026111600)

    def axes(field):
        hol = qmul(qmul(qmul(field[p01[:, 0]], field[p01[:, 1]]),
                             qinv(field[p01[:, 2]])), qinv(field[p01[:, 3]]))
        norms = np.linalg.norm(hol[:, 1:], axis=1)
        assert np.min(norms) > math.sin(math.pi/8)/2
        return hol[:, 1:]/norms[:, None]

    def right_velocity(field):
        out = np.zeros((len(base), 3))
        mask = directions >= 2
        out[mask] = axes(field)[targets[mask]]/length
        return out

    def flow(field, time):
        return qmul(field, qexp(time*right_velocity(field)))

    def gauge_transform(field, gauges):
        return np.array([qmul(qmul(gauges[index[x]], field[edge]), qinv(gauges[targets[edge]]))
                         for (x, mu), edge in edges.items()])

    rows = []
    for _ in range(6):
        parameters = rng.uniform(-math.pi, math.pi, size=4)
        neutral = np.zeros((len(base), 3)); neutral[:, 2] = parameters[directions]
        representative = qmul(base, qexp(neutral))
        gauges = qexp(rng.normal(size=(volume, 3)))
        center = gauge_transform(representative, gauges)
        perturbation = rng.normal(size=(len(base), 3)); perturbation /= np.linalg.norm(perturbation)
        radius_rows = []
        for radius in (0., .001, .005, .02):
            field = qmul(qexp(radius*perturbation), center)
            time, other = .47*length, -.31*length
            moved = flow(field, time)
            group_error = float(np.max(abs(flow(moved, other)-flow(field, time+other))))
            periodic_error = float(np.max(abs(flow(field, 2*math.pi*length)-field)))
            gauge_error = float(np.max(abs(flow(gauge_transform(field, gauges), time)
                                            -gauge_transform(moved, gauges))))
            velocity = np.einsum('eij,ej->ei', adjoint(field), right_velocity(field))
            assert abs(np.linalg.norm(velocity)-1) < 3e-14
            jets = word_jet(field, faces, velocity)
            a, b = -float(jets[1][:, 0].sum()), -float(jets[2][:, 0].sum())
            assert max(group_error, periodic_error, gauge_error) < 2e-12
            if radius == 0:
                assert max(abs(a), abs(b)) < 3e-12
                moved_parameters = parameters.copy(); moved_parameters[2:] += time/length
                neutral[:, 2] = moved_parameters[directions]
                expected = gauge_transform(qmul(base, qexp(neutral)), gauges)
                assert np.max(abs(moved-expected)) < 2e-12
            radius_rows.append(dict(radius=radius, group_error=group_error,
                                    periodic_error=periodic_error, gauge_equivariance_error=gauge_error,
                                    normalized_action_first=a, normalized_action_second=b))
        rows.extend(radius_rows)
    return rows


def soft_boundary_checks():
    # This floating construction LOCATES a diagnostic null direction.
    # Existence of a crossing is instead proved from the two existing
    # exact sign certificates and the exact spectator-shift formula.
    hess = np.zeros((32, 32), dtype=complex)
    gauge = np.zeros((32, 16), dtype=complex)
    c, s = math.cos(math.pi/8), math.sin(math.pi/8)
    phase = np.exp(1j*math.pi/4)
    for x in range(4):
        for y in range(4):
            at, next0, next1 = 4*x+y, 4*((x+1) % 4)+y, 4*x+(y+1) % 4
            p0 = -1 if x == 3 and y % 2 else 1
            entries = [(at, 1), (16+next0, p0), (next1, -phase**(x+1)),
                       (16+at, -phase)]
            for i, (row, a) in enumerate(entries):
                for j, (col, b) in enumerate(entries):
                    coefficient = c+(-1j*s if i < j else 1j*s if i > j else 0.)
                    hess[row, col] += np.conj(a)*coefficient*b
            gauge[at, at] += 1; gauge[at, next0] -= p0
            gauge[16+at, at] += 1; gauge[16+at, next1] -= phase**x
    matrix = hess+gauge@gauge.conj().T
    eigenvalues, vectors = np.linalg.eigh(matrix)
    minimum, v = float(eigenvalues[0]), vectors[:, 0]
    assert 2*math.sqrt(2)-15/4 < minimum < -13/16
    alpha = .5*math.acos(1+minimum/4)
    assert 0 < alpha < math.pi/8
    assert np.linalg.norm(gauge.conj().T@v) < 2e-12
    sites, edges, faces, center = full_field(alpha)
    tangent = np.zeros((len(center), 3))
    seed = np.zeros_like(tangent)
    for (x, mu), edge in edges.items():
        if mu < 2:
            z = v[16*mu+4*x[0]+x[1]]/4
            tangent[edge, :2] = [z.real, z.imag]
        else:
            seed[edge, 2] = 1.
    assert abs(np.linalg.norm(tangent)-1) < 2e-14
    curvature = -float(word_jet(center, faces, tangent)[2][:, 0].sum())
    assert abs(curvature) < 2e-12
    rows = []
    for distance in (.2, .1, .05, .025, .0125, .00625):
        field = qmul(qexp(distance*tangent), center)
        _, _, force = gradients(field, faces)
        force_norm = float(np.linalg.norm(force))
        velocity = np.einsum('eij,ej->ei', adjoint(field), seed)
        jets = word_jet(field, faces, velocity)
        a = -float(jets[1][:, 0].sum())
        b = -float(jets[2][:, 0].sum())
        assert force_norm/distance**2 < 1.
        assert abs(a/distance**2-4*math.sin(2*alpha)) < .02
        assert abs(b/distance**2-8*math.cos(2*alpha)) < .02
        rows.append(dict(distance=distance, force_norm=force_norm,
                         force_over_distance=force_norm/distance,
                         force_over_distance_squared=force_norm/distance**2,
                         first_action_over_distance_squared=a/distance**2,
                         second_action_over_distance_squared=b/distance**2))
    return dict(diagnostic_minimum_plane_eigenvalue=minimum,
                diagnostic_crossing_angle=alpha,
                full4d_null_curvature=curvature,
                charged_gauge_orthogonality=float(np.linalg.norm(gauge.conj().T@v)),
                exact_crossing_exists_by_sign_and_shift=True, rows=rows)


def main():
    evaluate = exact_circle_functions()
    circles = circle_checks(evaluate)
    invariant = invariant_cutoff_checks(evaluate)
    shear = volume_preserving_shear_checks(evaluate)
    wilson, fourier, gauges = wilson_checks()
    covariant = covariant_flow_checks()
    soft_boundary = soft_boundary_checks()
    data = dict(status='PASS', circle_identities=circles,
                invariant_cutoff_identities=invariant, wilson_quadratic_bounds=wilson,
                volume_preserving_shear_identities=shear, covariant_flow=covariant,
                wilson_hessian_fourier=fourier, gauge_covariance=gauges,
                soft_boundary=soft_boundary,
                exact_symbolic_circle_eigenfunction=True,
                actual_wilson_eigenstate_computed=False,
                boundary_gradient_weight_controlled=False,
                soft_mode_transport_proved=False, physical_mass_gap_proved=False,
                volume_uniformity_proved=False, lean_verified=False)
    destination = ROOT/'tmp/ym-holonomy-killing-transport-diagnostic.json'
    destination.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', circle_cases=len(circles),
                          invariant_cutoff_cases=len(invariant), wilson_cases=len(wilson),
                          shear_cases=len(shear), covariant_flow_cases=len(covariant),
                          fourier_cases=len(fourier), gauge_cases=len(gauges),
                          soft_boundary_cases=len(soft_boundary['rows']),
                          output=str(destination)), indent=2))


if __name__ == '__main__':
    main()
