#!/usr/bin/env python3
"""Check exact nonlinear cut-rotation fibers of the actual Wilson action."""
import itertools
import json
import math

import numpy as np
import sympy as s
from scipy.integrate import quad

from probe_yang_mills_covariant_noise import adjoint, geometry
from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_stable_flux_holonomy import certified_matrix, full_field


def circle_comparison():
    t, k, a = s.symbols('t k a', real=True)
    psi = s.sin(t)*s.exp(a*k*s.cos(t))
    ratio = -(s.diff(psi, t, 2)-k*s.sin(t)*s.diff(psi, t))/psi
    target = 1+(3*a+1)*k*s.cos(t)-a*(a+1)*k*k*s.sin(t)**2
    assert s.simplify(ratio-target) == 0
    common = 1+s.Rational(2, 9)*k*k*s.sin(t)**2
    assert s.simplify(target.subs(a, -s.Rational(1, 3))-common) == 0
    assert s.simplify(target.subs(a, -s.Rational(2, 3))+k*s.cos(t)-common) == 0
    rows = []
    for kappa in (0., .1, 1., 10., 100., 1000.):
        for phase in (0., .37):
            def weight(x):
                return math.exp(kappa*(math.cos(2*(x-phase))-1))
            norm = quad(weight, 0, math.pi, points=[phase], epsabs=1e-13)[0]
            def avg(f):
                return quad(lambda x: f(x)*weight(x), 0, math.pi,
                            points=[phase], epsabs=1e-13)[0]/norm
            f = lambda x: math.sin(2*x)+.3*math.cos(4*x)+.2*math.sin(6*x)
            df = lambda x: 2*math.cos(2*x)-1.2*math.sin(4*x)+1.2*math.cos(6*x)
            ddf = lambda x: -4*math.sin(2*x)-4.8*math.cos(4*x)-7.2*math.sin(6*x)
            mean = avg(f)
            variance = avg(lambda x: (f(x)-mean)**2)
            energy = avg(lambda x: df(x)**2)
            norm_a = avg(lambda x: (-ddf(x)+2*kappa*math.sin(2*(x-phase))*df(x))**2)
            assert 4*variance <= energy+2e-10
            assert 4*energy <= norm_a+2e-10
            rows.append(dict(kappa=kappa, phase=phase, variance=variance,
                             quarter_energy=energy/4, generator_norm_over_energy=norm_a/energy))
    return dict(exact_comparison='1+(2/9)kappa^2 sin(t)^2 >= 1', quadratures=rows)


def action(field, faces):
    return float(np.sum(1-gradients(field, faces)[0][:, 0]))


def cut_checks():
    rng = np.random.default_rng(2026111458)
    sites, edges, faces, _ = geometry(4)
    cuts = [set([(0, 0, 0, 0)]), set([(0, 0, 0, 0), (1, 0, 0, 0)]),
            {x for x in sites if sum(x) % 2}, {x for x in sites if x[0] % 2},
            {x for x in sites if x[0] < 2}, {x for x in sites if rng.random() < .45}]
    rows = []
    for width in (.07, .6, 2.):
        field = qexp(width*rng.normal(size=(len(edges), 3)))
        axis = rng.normal(size=3)
        axis /= np.linalg.norm(axis)
        for which, vertices in enumerate(cuts):
            selected = np.zeros(len(edges), dtype=bool)
            for (x, mu), e in edges.items():
                y = list(x)
                y[mu] = (y[mu]+1) % 4
                selected[e] = (x in vertices) != (tuple(y) in vertices)
            crossings = selected[faces].sum(axis=1)
            assert set(crossings) <= {0, 2, 4}
            def rotated(alpha):
                result = field.copy()
                result[selected] = qmul(result[selected], qexp(alpha*axis))
                return result
            f0, fh, fq = [action(rotated(t), faces) for t in (0., math.pi/2, math.pi/4)]
            constant, cosine = (f0+fh)/2, (f0-fh)/2
            sine = fq-constant
            error = max(abs(action(rotated(t), faces)
                            -(constant+cosine*math.cos(2*t)+sine*math.sin(2*t)))
                        for t in np.linspace(-1.1, 4.2, 13))
            assert error < 5e-10
            center = field.copy()
            center[selected] *= -1
            center_error = float(np.max(np.abs(rotated(math.pi)-center)))
            assert center_error < 2e-15
            rows.append(dict(width=width, cut_index=which, cut_links=int(selected.sum()),
                             faces_with_four_cut_links=int(np.sum(crossings == 4)),
                             exact_frequency_two_fit_error=error, half_turn_gauge_error=center_error))
    return rows


def gf4_mul(a, b):
    product = 0
    for j in range(2):
        if (b >> j) & 1:
            product ^= a << j
    if product & 4:
        product ^= 7  # x^2+x+1.
    return product


def gauge_average_checks():
    # A pairwise independent16-row design exactly matches the five site's
    # first and second Haar-axis moments; this is not Monte Carlo.
    design = np.array([[a, b, a ^ b, a ^ gf4_mul(2, b), a ^ gf4_mul(3, b)]
                       for a in range(4) for b in range(4)])
    for i, j in itertools.combinations(range(5), 2):
        assert len(set(zip(design[:, i], design[:, j]))) == 16
    tetra = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])/math.sqrt(3)
    assert np.max(np.abs(tetra.T@tetra/4-np.eye(3)/3)) < 3e-16
    sites, edges, faces, _ = geometry(4)
    rng = np.random.default_rng(2026111459)
    rows = []
    for trial in range(4):
        field = qexp(rng.normal(size=(len(edges), 3)))
        # A genuine GI observable, a sum of six separated plaquette traces.
        _, _, grad = gradients(field, faces[rng.choice(len(faces), 6, replace=False)])
        rotations = adjoint(field)
        right_grad = np.einsum('eji,ej->ei', rotations, grad)
        gamma = float(np.sum(grad*grad))
        total = 0.
        error = 0.
        for x in sites:
            out = [edges[x, mu] for mu in range(4)]
            incoming = []
            for mu in range(4):
                y = list(x)
                y[mu] = (y[mu]-1) % 4
                incoming.append(edges[tuple(y), mu])
            inc_sum = right_grad[incoming].sum(axis=0)
            out_sum = grad[out].sum(axis=0)
            assert np.linalg.norm(inc_sum-out_sum) < 2e-13
            values = tetra[design[:, 0]]@inc_sum
            for j, e in enumerate(out):
                values += tetra[design[:, j+1]]@right_grad[e]
            average = float(np.mean(values*values))
            expected = (float(out_sum@out_sum)+float(np.sum(grad[out]**2)))/3
            error = max(error, abs(average-expected))
            total += average
        assert gamma/3-1e-12 <= total <= 5*gamma/3+1e-12
        assert error < 2e-13
        rows.append(dict(trial=trial, exact_design_identity_error=error,
                         averaged_star_energy_over_gradient_energy=total/gamma))
    return rows


def nonlinear_soft_mode_checks():
    _, matrix = certified_matrix()
    values, vectors = np.linalg.eigh(matrix)
    eigenvalue = float(values[0])
    v = vectors[:, 0]
    n = 4
    critical_phi = n*math.asin(math.sqrt(-eigenvalue/8))
    assert 0 < critical_phi < math.pi/2
    sites, edges, faces, initial = full_field(0.)
    tangent = np.zeros((len(edges), 3))
    for x in sites:
        for mu in (0, 1):
            z = v[mu*n*n+x[0]*n+x[1]]
            tangent[edges[x, mu], :2] = [z.real, z.imag]
    norm2 = float(np.sum(tangent*tangent))
    assert abs(norm2-n*n) < 2e-13
    def moved(t, phi):
        _, _, _, field = full_field(phi/n)
        return qmul(qexp(t*tangent), field)
    identity_rows = []
    for amplitude in (.03, .2, .7):
        p = float(np.sin(amplitude*np.abs(v))@np.sin(amplitude*np.abs(v)))
        base = action(moved(amplitude, 0.), faces)
        for phi in (critical_phi-.1, critical_phi, math.pi/2):
            actual = action(moved(amplitude, phi), faces)-base
            expected = 4*n*n*math.sin(phi/n)**2*p
            assert abs(actual-expected) < 5e-12
            identity_rows.append(dict(amplitude=amplitude, phi=phi, exact_action_identity_error=abs(actual-expected)))
    slope = (8/n)*math.sin(2*critical_phi/n)
    coefficient = -.5*norm2*slope
    starting = action(initial, faces)
    cubic_rows = []
    for t in (.05, .025, .0125, .00625):
        delta = action(moved(t, critical_phi-t), faces)-starting
        assert delta < 0
        quotient = delta/t**3
        assert abs(quotient-coefficient) < 12*t
        cubic_rows.append(dict(t=t, action_change=delta, scaled_cubic_coefficient=quotient,
                               limiting_coefficient=coefficient))
    return dict(diagnostic_negative_eigenvalue=eigenvalue, diagnostic_critical_phi=critical_phi,
                exact_nonlinear_action_checks=identity_rows, cubic_escape_checks=cubic_rows,
                full_effective_soft_mode_measure_computed=False)


def main():
    print(json.dumps(dict(status='passed', circle_gap=circle_comparison(),
                         actual_Wilson_cut_rotations=cut_checks(),
                         gauge_averaged_star_energy=gauge_average_checks(),
                         nonlinear_soft_mode=nonlinear_soft_mode_checks(),
                         conditional_circle_gap_proved=True,
                         global_star_resampling_gap_proved=False,
                         physical_mass_gap_proved=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
