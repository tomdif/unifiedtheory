#!/usr/bin/env python3
"""Exact Lie-derivative and regularized-observation diagnostics.

The quaternion derivatives are of the actual SU2 exponential output
factor. Rational Markov/Gram examples test universal operator identities;
they are not accepted nonlinear RG simulations or continuum gap proofs.
No floating-point positivity decision is used in these checks.
"""
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import json
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
ONE = (F(1), F(0), F(0), F(0))
AXES = tuple(tuple(F(i == axis) for i in range(4)) for axis in (1, 2, 3))


def multiply(a, b):
    w, x, y, z = a
    v, p, q, r = b
    return (w*v-x*p-y*q-z*r, w*p+x*v+y*r-z*q,
            w*q-x*r+y*v+z*p, w*r+x*q-y*p+z*v)


def nilpotent_product(a, b):
    result = {}
    for i, x in a.items():
        for j, y in b.items():
            if not i & j:
                result[i | j] = result.get(i | j, F(0))+x*y
    return {i: x for i, x in result.items() if x}


def trace_derivatives(axes, relative):
    result = {}
    for mask in range(1, 1 << len(axes)):
        q = relative
        # D_X D_Y f(V) inserts YX V for this left-multiplication flow.
        for i, axis in enumerate(axes):
            if mask & (1 << i): q = multiply(AXES[axis], q)
        result[mask] = q[0]
        assert abs(q[0]) <= 1
    return result


def touchard_values(t, degree):
    stirling = [[0]*(degree+1) for _ in range(degree+1)]
    stirling[0][0] = 1
    for n in range(1, degree+1):
        for k in range(1, n+1):
            stirling[n][k] = stirling[n-1][k-1]+k*stirling[n-1][k]
    return [sum((F(stirling[n][k])*t**k for k in range(n+1)), F(0))
            for n in range(degree+1)]


def derivative_case(t):
    v = (F(3, 5), F(4, 5), F(0), F(0))
    inverse_center = (F(5, 13), F(0), F(-12, 13), F(0))
    relative = multiply(v, inverse_center)
    bell = touchard_values(t, 6)
    observed = []
    for p in range(1, 7):
        axes = [i % 3 for i in range(p)]
        trace = trace_derivatives(axes, relative)
        delta = {mask: t*x for mask, x in trace.items() if x}
        exp_poly = {0: F(1)}
        power = {0: F(1)}
        for k in range(1, p+1):
            power = nilpotent_product(power, delta)
            for mask, coefficient in power.items():
                exp_poly[mask] = exp_poly.get(mask, F(0))+coefficient/factorial(k)
        actual = exp_poly.get((1 << p)-1, F(0))
        assert abs(actual) <= bell[p]
        observed.append(dict(order=p, normalized_actual_derivative=str(actual),
                             Touchard_bound=str(bell[p])))
    xy = trace_derivatives([0, 1], relative)[3]
    yx = trace_derivatives([1, 0], relative)[3]
    bracket = tuple(a-b for a, b in zip(multiply(AXES[1], AXES[0]),
                                       multiply(AXES[0], AXES[1])))
    assert xy-yx == multiply(bracket, relative)[0] != 0
    quotient = [F(1)]
    for n in range(1, 7):
        quotient.append(bell[n]+sum(F(comb(n, k))*bell[k]*quotient[n-k]
                                    for k in range(1, n+1)))
    assert quotient[1] == 2*t and quotient[2] == 2*t+6*t*t
    # Independent exponential-generating-series identity Q(2-B)=B.
    for n in range(7):
        coefficient = 2*quotient[n]/factorial(n)
        coefficient -= sum(quotient[k]*bell[n-k]/(factorial(k)*factorial(n-k))
                           for k in range(n+1))
        assert coefficient == bell[n]/factorial(n)
    return dict(kind='exact_noncommuting_SU2_output_derivatives_and_quotient_majorant',
                t=str(t), derivatives=observed,
                nonzero_second_order_commutator=str(t*(xy-yx)),
                quotient_bounds=[str(x) for x in quotient],
                accepted_source_ratio_simulated=False)


def squared(v):
    return (v.T*v)[0]


def operator_case(alpha, q1, q2, r1, r2):
    s1, s2 = q1*r1, q2*r2
    j = sp.diag(1, s1, s2, s1*s2)
    d = j.T*j
    phi = sp.ones(4, 1)/2
    y = j.T*phi
    f = (d+alpha*sp.eye(4)).inv()*y
    value = squared(phi)-(y.T*f)[0]
    error = squared(phi-j*f)
    assert value == error+alpha*squared(f)
    assert value == alpha*(phi.T*(j*j.T+alpha*sp.eye(4)).inv()*phi)[0]
    assert squared(f) <= 1/(4*alpha) and squared(j*f) <= 1
    v = sp.Matrix([0, sp.Rational(3, 5), sp.Rational(4, 5), 0])
    vacuum = sp.Matrix([1, 0, 0, 0])
    p = vacuum*vacuum.T+v*v.T
    assert p*p == p and p*d != d*p
    restricted = (p*d*p+alpha*sp.eye(4)).inv()*(p*y)
    finite_value = squared(phi-j*restricted)+alpha*squared(restricted)
    tail = (sp.eye(4)-p)*f
    trial_value = squared(phi-j*p*f)+alpha*squared(p*f)
    assert trial_value-value == (tail.T*(d+alpha*sp.eye(4))*tail)[0]
    assert 0 <= finite_value-value <= (1+alpha)*squared(tail)
    assert squared(restricted) <= 1/(4*alpha)
    # This is the exact reflected-observation Gram of two independent
    # binary physical rotors followed by independent binary observations.
    hadamard = sp.Matrix([[1, 1, 1, 1], [1, -1, 1, -1],
                          [1, 1, -1, -1], [1, -1, -1, 1]])/2
    transition = hadamard*d*hadamard.T
    assert transition*sp.ones(4, 1) == sp.ones(4, 1)
    assert all(x > 0 for x in transition)
    u = 1/((1-r1)*(1-r2))
    kernel = 4*transition
    assert all(1/u <= x <= u for x in kernel)
    pointwise_y = 2*hadamard*y
    assert all(x*x <= u for x in pointwise_y)
    return dict(kind='exact_reflection_Gram_regularization_and_noncommuting_Galerkin',
                alpha=str(alpha), physical_steps=[str(q1), str(q2)],
                observation_attenuations=[str(r1), str(r2)],
                regularized_error=str(value), actual_error=str(error),
                finite_Galerkin_error=str(finite_value),
                Galerkin_difference=str(finite_value-value),
                completion_upper=str((1+alpha)*squared(tail)),
                pointwise_kernel_lower=str(min(kernel)),
                pointwise_kernel_upper=str(max(kernel)), envelope_u=str(u),
                diagnostic_is_finite_RP_model=True)


def weighted_data(parameter):
    vacuum = sp.Matrix([(1-parameter**2)/(1+parameter**2),
                         2*parameter/(1+parameter**2)])
    assert squared(vacuum) == 1
    r = sp.Rational(2, 5)
    j = r*sp.eye(2)+(1-r)*vacuum*vacuum.T
    d = j.T*j
    phi = sp.Matrix([sp.Rational(3, 5), sp.Rational(4, 5)])
    return vacuum, d, j.T*phi


def varying_measure_case(alpha):
    _, d, y = weighted_data(sp.Rational(1, 2))
    value = 1-(y.T*(d+alpha*sp.eye(2)).inv()*y)[0]
    rows = []
    for n in (3, 7, 15, 63):
        vacuum_n, dn, yn = weighted_data(sp.Rational(1, 2)+sp.Rational(1, n))
        qn = 2*vacuum_n.applyfunc(lambda x: x*x)
        assert min(qn) > 0
        vn = 1-(yn.T*(dn+alpha*sp.eye(2)).inv()*yn)[0]
        difference = abs(vn-value)
        vector_bound = sum(abs(x) for x in yn-y)
        matrix_bound = max(sum(abs((dn-d)[i, j]) for j in range(2)) for i in range(2))
        upper = 2*vector_bound/alpha+matrix_bound/alpha**2
        assert difference <= upper
        rows.append(dict(n=n, density=[str(x) for x in qn],
                         exact_value_difference=str(difference),
                         resolvent_upper=str(upper)))
    assert sp.Rational(rows[-1]['exact_value_difference']) < sp.Rational(rows[0]['exact_value_difference'])
    return dict(kind='exact_fixed_alpha_continuity_with_varying_probability',
                alpha=str(alpha), limit_regularized_value=str(value), samples=rows,
                no_inverse_unregularized_Gram_used=True)


def safeguards():
    r = sp.Rational(1, 2)
    contractions = []
    for n in (3, 10, 100, 1000):
        q = 1-sp.Rational(1, n)
        gram = r*r*q*q
        assert gram < r*r and q > 0
        contractions.append(dict(n=n, physical_heat_eigenvalue=str(q),
                                 observation_Gram_eigenvalue=str(gram)))
    first = dict(kind='observation_contraction_is_not_a_physical_gap',
                 fixed_observation_upper='1/4', samples=contractions,
                 Yang_Mills_counterexample_claimed=False)
    q = sp.Rational(3, 4)
    rows = []
    for n in (2, 4, 8, 16, 32):
        lam = q*q/n**2
        fixed_alpha = sp.Rational(1, 5)
        moving_alpha = sp.Rational(1, n**4)
        fixed = fixed_alpha/(lam+fixed_alpha)
        moving = moving_alpha/(lam+moving_alpha)
        rows.append(dict(n=n, positive_Gram=str(lam), fixed_alpha_error=str(fixed),
                         moving_alpha_error=str(moving)))
    assert all(sp.Rational(rows[i+1]['fixed_alpha_error']) > sp.Rational(rows[i]['fixed_alpha_error'])
               and sp.Rational(rows[i+1]['moving_alpha_error']) < sp.Rational(rows[i]['moving_alpha_error'])
               for i in range(len(rows)-1))
    return [first, dict(kind='small_observation_eigenvalues_prevent_limit_exchange',
                        samples=rows, actual_Yang_Mills_obstruction_claimed=False)]


def main():
    rows = [derivative_case(t) for t in (F(1, 3), F(1), F(2), F(5))]
    for alpha in (sp.Rational(1, 2), sp.Rational(1, 7), sp.Rational(1, 31)):
        rows.append(operator_case(alpha, sp.Rational(3, 4), sp.Rational(2, 3),
                                  sp.Rational(1, 2), sp.Rational(1, 3)))
        rows.append(varying_measure_case(alpha))
    rows += safeguards()
    result = dict(status='PASS', high_level_cases=len(rows), cases=rows,
                  exact_rational_and_symbolic_checks=True,
                  accepted_nonlinear_RG_simulated=False, continuum_mass_gap_proved=False)
    path = ROOT/'tmp/ym-regularized-physical-reconstruction-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_cases=len(rows), diagnostic=str(path))))


if __name__ == '__main__':
    main()
