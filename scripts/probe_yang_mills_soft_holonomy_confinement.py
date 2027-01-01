#!/usr/bin/env python3
"""Exact plane inertia and diagnostics for soft-holonomy normal confinement.

The state-weight tail is an analytical consequence of the stress identity
and a smooth escape-field construction. This script does not compute a
Wilson low eigenfunction, its probability, or geometric chart constants.
"""
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sym

from probe_yang_mills_holonomy_killing_transport import exact_circle_functions
from probe_yang_mills_linearized_blocking import qexp, qmul
from probe_yang_mills_plaquette_lyapunov import word_jet
from probe_yang_mills_stable_flux_holonomy import ComplexInterval, Interval, SCALE, full_field

ROOT = Path(__file__).resolve().parents[1]
EPSILON = Fraction(1, 1024)


def exact_inertia():
    zero, one, two = [Interval.integer(i) for i in (0, 1, 2)]
    cz, co = ComplexInterval(zero), ComplexInterval(one)
    root2 = two.sqrt()
    c, s = (two+root2).sqrt()/two, (two-root2).sqrt()/two
    phase = ComplexInterval(root2/two, root2/two)
    powers = [co]
    for _ in range(4):
        powers.append(powers[-1]*phase)
    h = [[cz for _ in range(32)] for _ in range(32)]
    d = [[cz for _ in range(16)] for _ in range(32)]
    for x, y in itertools.product(range(4), repeat=2):
        at, next0, next1 = 4*x+y, 4*((x+1) % 4)+y, 4*x+(y+1) % 4
        p0 = ComplexInterval(Interval.integer(-1 if x == 3 and y % 2 else 1))
        entries = [(at, co), (16+next0, p0), (next1, -powers[x+1]), (16+at, -phase)]
        for i, (row, a) in enumerate(entries):
            for j, (col, b) in enumerate(entries):
                coefficient = ComplexInterval(c, -s if i < j else s if i > j else zero)
                h[row][col] = h[row][col]+a.conj()*coefficient*b
        d[at][at] = d[at][at]+co
        d[at][next0] = d[at][next0]-p0
        d[16+at][at] = d[16+at][at]+co
        d[16+at][next1] = d[16+at][next1]-powers[x]
    matrix = [[h[i][j] for j in range(32)] for i in range(32)]
    for i, j in itertools.product(range(32), repeat=2):
        for k in range(16):
            matrix[i][j] = matrix[i][j]+d[i][k]*d[j][k].conj()

    def signed_div(value, pivot):
        if pivot.lo > 0:
            return ComplexInterval(value.re/pivot, value.im/pivot)
        assert pivot.hi < 0, 'Unresolved exact pivot sign'
        positive = -pivot
        return ComplexInterval(-(value.re/positive), -(value.im/positive))

    certificates = []
    for shift in (Fraction(13, 16), Fraction(-1, 4)):
        shift_interval = Interval.integer(shift.numerator)/Interval.integer(shift.denominator)
        lower = [[cz for _ in range(32)] for _ in range(32)]
        pivots = []
        for j in range(32):
            assert matrix[j][j].im.lo <= 0 <= matrix[j][j].im.hi
            pivot = matrix[j][j].re+shift_interval
            for k in range(j):
                norm = lower[j][k].re*lower[j][k].re+lower[j][k].im*lower[j][k].im
                pivot = pivot-norm*pivots[k]
            assert pivot.lo > 0 or pivot.hi < 0
            pivots.append(pivot)
            lower[j][j] = co
            for i in range(j+1, 32):
                value = matrix[i][j]
                for k in range(j):
                    value = value-lower[i][k]*ComplexInterval(pivots[k])*lower[j][k].conj()
                lower[i][j] = signed_div(value, pivot)
        negative = sum(p.hi < 0 for p in pivots)
        assert negative == 2
        certificates.append(dict(shift=str(shift), negative_complex_eigenvalues=negative,
                                 positive_complex_eigenvalues=30,
                                 pivot_intervals=[[str(p.lo), str(p.hi)] for p in pivots]))
    reference = json.loads((ROOT/'tmp/ym-stable-flux-holonomy-diagnostic.json').read_text())
    assert reference['status'] == 'passed'
    assert all(int(p) > 0 for p in reference['exact_hessian_certificate']['pivot_lower_numerators'])
    assert 40*EPSILON+8*EPSILON**2 < 41*EPSILON
    rho_min = Fraction(13, 16)-41*EPSILON
    assert rho_min == Fraction(791, 1024)
    # Conservative rational sqrt(2)>7/5 already proves the key margins.
    root_lower = Fraction(7, 5)
    assert root_lower**2 < 2
    assert Fraction(15, 4)-2*root_lower+41*EPSILON < 1
    assert rho_min-2+root_lower > Fraction(1, 6)
    assert 16*(Fraction(1, 6)-Fraction(1, 144)) > Fraction(9, 4)
    assert 4-2*Fraction(3, 2) == 1  # sqrt(2)<3/2 gives 4-2sqrt(2)>1.
    return dict(interval_scale=str(SCALE), shifted_inertia=certificates,
                neutral_parameter_radius=str(EPSILON), perturbation_bound='41/1024',
                negative_magnitude_lower=str(rho_min),
                negative_magnitude_upper='15/4-2sqrt(2)+41/1024 < 1',
                certified_common_unfolding_lower='3/2')


def plane_matrix(u0, u1):
    h, d = np.zeros((32, 32), complex), np.zeros((32, 16), complex)
    c, s, phase = math.cos(math.pi/8), math.sin(math.pi/8), np.exp(1j*math.pi/4)
    for x, y in itertools.product(range(4), repeat=2):
        at, next0, next1 = 4*x+y, 4*((x+1) % 4)+y, 4*x+(y+1) % 4
        p0 = (-1 if x == 3 and y % 2 else 1)*np.exp(2j*u0)
        p1 = phase**x*np.exp(2j*u1)
        entries = [(at, 1), (16+next0, p0), (next1, -phase*p1), (16+at, -phase)]
        for i, (row, a) in enumerate(entries):
            for j, (col, b) in enumerate(entries):
                coefficient = c+(-1j*s if i < j else 1j*s if i > j else 0.)
                h[row, col] += np.conj(a)*coefficient*b
        d[at, at] += 1; d[at, next0] -= p0
        d[16+at, at] += 1; d[16+at, next1] -= p1
    return h+d@d.conj().T, d


def crossing_checks():
    rng = np.random.default_rng(2026111601)
    shifts = [(0., 0.)]+[(float(EPSILON)*a, float(EPSILON)*b)
                         for a, b in itertools.product((-1, 1), repeat=2)]
    shifts += list(rng.uniform(-float(EPSILON), float(EPSILON), size=(3, 2)))
    rows, jet_inputs = [], []
    base_matrix, _ = plane_matrix(0., 0.)
    for u0, u1 in shifts:
        matrix, gauge = plane_matrix(u0, u1)
        eigen, vectors = np.linalg.eigh(matrix)
        assert np.sum(eigen < 0) == 2 and eigen[2] > .25-41*float(EPSILON)
        assert np.linalg.norm(matrix-base_matrix, 2) <= 41*float(EPSILON)+2e-12
        for mode in (0, 1):
            rho = -float(eigen[mode])
            assert float(Fraction(791, 1024)) < rho < 1
            # Include a cusp where two transverse momenta are soft together.
            for alpha2 in (0., .13, math.pi/8, .58, 1.1):
                for k2 in range(4):
                    d2 = 2-2*math.cos(2*alpha2+math.pi*k2/2)
                    remaining = rho-d2
                    if not 0 <= remaining < 1:
                        continue
                    for sign in (-1, 1):
                        k3 = int(rng.integers(0, 4))
                        alpha3 = (sign*math.acos(1-remaining/2)-math.pi*k3/2)/2
                        kernels = []
                        for j, p, q in itertools.product(range(2), range(4), range(4)):
                            value = eigen[j]+4-2*math.cos(2*alpha2+math.pi*p/2)-2*math.cos(2*alpha3+math.pi*q/2)
                            if abs(value) < 2e-10:
                                kernels.append((j, p, q))
                        gains = [[orientation*4*math.sin(2*angle+math.pi*k[axis+1]/2)
                                  for k in kernels]
                                 for axis, angle in enumerate((alpha2, alpha3))
                                 for orientation in (-1, 1)]
                        choice = max(range(4), key=lambda i: min(gains[i]))
                        assert min(gains[choice]) > 1.5
                        axis, orientation = choice//2, (-1, 1)[choice % 2]
                        rows.append(dict(in_plane_shifts=[u0, u1], spectator_angles=[alpha2, alpha3],
                                         soft_blocks=[list(k) for k in kernels],
                                         common_axis=axis+2, orientation=orientation,
                                         smallest_positive_unfolding=min(gains[choice])))
                        if len(jet_inputs) < 12 or (alpha2 == math.pi/8 and len(jet_inputs) < 18):
                            jet_inputs.append((u0, u1, alpha2, alpha3, mode, k2, k3,
                                               vectors[:, mode], axis, orientation))
    sites, edges, faces, base = full_field(0.)
    jet_rows = []
    for u0, u1, a2, a3, mode, k2, k3, vector, axis, orientation in jet_inputs[:18]:
        assert np.linalg.norm(plane_matrix(u0, u1)[1].conj().T@vector) < 3e-12
        tangent, phase = np.zeros((len(base), 3)), np.zeros((len(base), 3))
        for (x, mu), edge in edges.items():
            phase[edge, 2] = (u0, u1, a2, a3)[mu]
            if mu < 2:
                z = vector[16*mu+4*x[0]+x[1]]*np.exp(1j*math.pi*(k2*x[2]+k3*x[3])/2)/4
                tangent[edge, :2] = [z.real, z.imag]
        field = qmul(base, qexp(phase))
        curvature = -float(word_jet(field, faces, tangent)[2][:, 0].sum())
        assert abs(curvature) < 3e-12
        values = []
        step = .01
        for offset in (-step, step):
            perturbation = np.zeros_like(phase)
            for (x, mu), edge in edges.items():
                if mu == axis+2:
                    perturbation[edge, 2] = offset
            moved = qmul(field, qexp(perturbation))
            values.append(-float(word_jet(moved, faces, tangent)[2][:, 0].sum()))
        derivative = orientation*(values[1]-values[0])/math.sin(2*step)
        expected = orientation*4*math.sin(2*(a2, a3)[axis]+math.pi*(k2, k3)[axis]/2)
        assert abs(derivative-expected) < 3e-11 and derivative > 1.5
        jet_rows.append(dict(null_curvature=curvature, exact_secant_derivative=derivative,
                             derivative_error=abs(derivative-expected)))
    return rows, jet_rows


def stress_checks():
    evaluate = exact_circle_functions()
    x = 2*math.pi*np.arange(8192)/8192
    rows = []
    for amplitude in (-.08, -.02, .04, .12):
        f, df, _, potential, ds, dds, _, _, _ = evaluate(x, amplitude)
        eigenvalue = (1+9*amplitude)/(1+amplitude)
        weight = np.exp(-potential); weight /= weight.mean()
        energy = np.mean(weight*df*df)
        nu = weight*df*df/energy
        rho = weight*(df*df+eigenvalue*f*f)/(2*energy)
        for p in (0, 1, 2, 3):
            field = ds**(2*p+1)
            divergence = (2*p+1)*ds**(2*p)*dds
            lhs = np.mean(rho*field*ds)
            rhs = np.mean(rho*divergence)-np.mean(nu*divergence)
            rhs += 2*eigenvalue*np.mean(weight*f*field*df)/energy
            error = abs(lhs-rhs)/(1+abs(lhs))
            assert error < 3e-12
            rows.append(dict(amplitude=amplitude, multiplier_power=p,
                             augmented_stress_relative_error=float(error)))
    return rows


def ascent_completion_checks():
    t, z, w, scale = sym.symbols('t z w scale', real=True)
    for sign in (-1, 1):
        potential = t*z*z/2+sign*(w-t*z)**2/2-z**4
        drift = sym.diff(potential, t)+2*sum(sym.diff(potential, v)**2 for v in (t, z, w))
        quadratic = sym.expand(drift.subs({t: 0, z: scale*z, w: scale*w})).coeff(scale, 2)
        target = (z-sign*w)**2/2+sym.Rational(3, 2)*w*w
        assert sym.expand(quadratic-target) == 0
    rng = np.random.default_rng(2026111602)
    rows = []
    for _ in range(12):
        seed = rng.normal(size=(2, 2))
        soft = seed@seed.T+.75*np.eye(2)
        mixed = rng.normal(size=(2, 3))
        seed = rng.normal(size=(3, 3)); hard_b = (seed+seed.T)/2
        hard_h = np.diag([-2., .5, 1.])
        a, mu = .75, .5
        coefficient = (np.linalg.norm(hard_b, 2)+2*np.linalg.norm(mixed, 2)**2/a+1)/mu**2
        completed = np.block([[soft, mixed], [mixed.T, hard_b+coefficient*hard_h@hard_h]])
        minimum = float(np.linalg.eigvalsh(completed)[0])
        assert minimum >= min(a/2, 1)-2e-12
        rows.append(dict(gradient_correction=coefficient, completed_minimum=minimum))
    return dict(exact_both_hard_signs=True, negative_quartic_retained=True,
                completion_cases=rows)


def main():
    certificate = exact_inertia()
    crossings, jets = crossing_checks()
    stress = stress_checks()
    completion = ascent_completion_checks()
    data = dict(status='PASS', exact_inertia=certificate, crossings=crossings,
                full4d_unfolding_jets=jets, augmented_stress=stress,
                ascent_completion=completion,
                actual_wilson_low_eigenfunction_computed=False,
                geometric_constants_numerically_bounded=False,
                gradient_weight_transport_proved=False,
                physical_mass_gap_proved=False, volume_uniformity_proved=False,
                lean_verified=False)
    destination = ROOT/'tmp/ym-soft-holonomy-confinement-diagnostic.json'
    destination.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', exact_inertia_certificates=2,
                          crossing_cases=len(crossings), full4d_jet_cases=len(jets),
                          augmented_stress_cases=len(stress), exact_ascent_identity=True,
                          completion_cases=len(completion['completion_cases']),
                          output=str(destination)), indent=2))


if __name__ == '__main__':
    main()
