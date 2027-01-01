#!/usr/bin/env python3
"""Exact virial identities for a cubic soft-crossing model.

This is a model calculation, not an estimate for Wilson eigenstates.
All symbolic tests retain the eigenfunction defect and cutoff current.
"""
import json
from pathlib import Path

import sympy as s

ROOT = Path(__file__).resolve().parents[1]


def check_model(q, group_size, spectators):
    beta, eigenvalue = s.symbols('beta eigenvalue', real=True)
    t = s.symbols(f't0:{q}', real=True)
    z = s.symbols(f'z0:{q*group_size}', real=True)
    w = s.symbols(f'w0:{spectators}', real=True)
    coordinates = t+z+w
    potential = sum(t[j]*sum(a*a for a in z[j*group_size:(j+1)*group_size])/2
                    for j in range(q))
    dilation = tuple(2*a for a in t)+tuple(-a for a in z)+tuple(0 for _ in w)
    divergence = 2*q-len(z)

    def directional(f):
        return s.expand(sum(a*s.diff(f, x) for a, x in zip(dilation, coordinates)))

    def generator(f):
        return s.expand(sum(-s.diff(f, x, 2)+beta*s.diff(potential, x)*s.diff(f, x)
                            for x in coordinates))

    assert directional(potential) == 0
    h = sum(a*a for a in t)-sum(a*a for a in z)/2
    assert directional(h) == 4*sum(a*a for a in t)+sum(a*a for a in z)
    assert generator(h) == -divergence
    coefficient = [4-divergence]*q+[-2-divergence]*len(z)+[-divergence]*len(w)

    # An independent matrix computation gives the same full commutator.
    jacobian = s.Matrix(dilation).jacobian(coordinates)
    form = jacobian+jacobian.T-divergence*s.eye(len(coordinates))
    assert form == s.diag(*coefficient)

    samples = [
        1+sum((i+1)*x for i, x in enumerate(coordinates)),
        1+t[0]**2+z[0]*z[-1]+t[-1]*z[0]**2+sum(a*a for a in w),
        h+t[0]*z[-1]+sum(t[i]*z[i*group_size] for i in range(q)),
    ]
    for f in samples:
        df = [s.diff(f, x) for x in coordinates]
        norm = sum(a*a for a in df)
        zf = directional(f)
        current = [(norm-eigenvalue*f*f)*a-2*zf*b
                   for a, b in zip(dilation, df)]
        weighted_divergence = s.expand(sum(s.diff(j, x)-beta*s.diff(potential, x)*j
                                           for j, x in zip(current, coordinates)))
        positive_form = sum(a*b*b for a, b in zip(coefficient, df))
        defect = generator(f)-eigenvalue*f
        identity = weighted_divergence+positive_form+divergence*eigenvalue*f*f-2*defect*zf
        assert s.expand(identity) == 0
    return dict(crossing_parameters=q, soft_real_dimension=len(z), spectators=spectators,
                divergence=divergence, tangential_coefficient=4-divergence,
                soft_coefficient=-2-divergence, spectator_coefficient=-divergence,
                generator_of_quadratic_escape_coordinate=-divergence,
                exact_polynomial_current_checks=len(samples))


def stable_cap_check():
    t = s.symbols('t0:2', real=True)
    z = s.symbols('z0:4', real=True)
    radius = s.symbols('radius', positive=True)
    coordinates = t+z
    radial = sum(x*x for x in t)
    a = radius**2-radial
    potential = a*sum(x*x for x in z)/2
    field = s.Matrix([-2*a*x for x in t]+[-2*radial*x for x in z])
    assert s.expand(sum(field[i]*s.diff(potential, x) for i, x in enumerate(coordinates))) == 0
    jacobian = field.jacobian(coordinates)
    assert s.expand(s.trace(jacobian)) == -4*radius**2
    tensor = jacobian+jacobian.T+4*radius**2*s.eye(6)
    tv, zv = s.Matrix(t), s.Matrix(z)
    expected = s.BlockMatrix([[4*radial*s.eye(2)+8*tv*tv.T, -4*tv*zv.T],
                              [-4*zv*tv.T, 4*a*s.eye(4)]]).as_explicit()
    assert s.simplify(tensor-expected) == s.zeros(6)
    return dict(tangent_dimension=2, soft_dimension=4,
                action_derivative_exactly_zero=True,
                divergence='-4 radius^2', exact_full_metric_tensor_check=True,
                tangent_coefficient_on_zero_section='4 |t|^2 I + 8 t t^T',
                soft_coefficient_on_zero_section='4 (radius^2-|t|^2) I',
                mixed_coefficient='-4 t z^T', wilson_cap_sign_proved=False)


def main():
    records = [check_model(*args) for args in ((1, 2, 0), (1, 4, 0), (1, 4, 2),
                                               (1, 8, 1), (2, 4, 0), (2, 4, 2))]
    a, b = s.symbols('a b', real=True)
    cancellation_checks = 0
    for sign in (-1, 1):
        hard = s.Matrix([[2+a, b/10], [b/10, sign*3+a]])
        derivative = 2*a*hard.diff(a)+2*b*hard.diff(b)
        correction = -hard.inv()*derivative/2
        assert s.simplify(derivative+hard*correction+correction.T*hard) == s.zeros(2)
        assert correction.subs({a: 0, b: 0}) == s.zeros(2)
        cancellation_checks += 1
    data = dict(status='PASS', exact_models=records,
                stable_cap_model=stable_cap_check(),
                exact_pointwise_current_checks=sum(r['exact_polynomial_current_checks'] for r in records),
                exact_hard_quadratic_cancellations=cancellation_checks,
                eigenfunction_defect_retained=True, boundary_current_retained=True,
                exact_cubic_wilson_normal_form_proved=False,
                actual_wilson_eigenstate_computed=False,
                actual_wilson_dilation_field_computed=False,
                analytic_wilson_extension_in_companion_note=True,
                normal_component_control_proved=False,
                tangential_coercivity_proved=False, physical_mass_gap_proved=False,
                volume_uniformity_proved=False, lean_verified=False)
    path = ROOT/'tmp/ym-soft-dilation-diagnostic.json'
    path.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', exact_models=len(records),
                         exact_pointwise_current_checks=data['exact_pointwise_current_checks'],
                         exact_hard_quadratic_cancellations=cancellation_checks,
                         output=str(path)), indent=2))


if __name__ == '__main__':
    main()
