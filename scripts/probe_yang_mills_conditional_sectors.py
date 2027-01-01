#!/usr/bin/env python3
"""Check conditional angular/radial bounds and retained Wilson corrections.

Universal claims are proved in ConditionalSectorGap.txt. Finite integrations
are diagnostics, not mass-gap or infinite-volume spectral computations.
"""
import json
import math
from fractions import Fraction as Q

import numpy as np
import sympy as s
from scipy.integrate import quad
from scipy.special import hyp1f1, ive


def beta_moment(power):
    result = Q(2)
    for j in range(1, power+1):
        result *= Q(2*j, 2*j+1)
    return result


def taylor_integral(degree, shift):
    return sum(Q(-5)**j*beta_moment(j+1+shift)/math.factorial(j)
               for j in range(degree+1))


def exact_checks():
    certificate = 5*taylor_integral(16, 1)-Q(5, 2)*taylor_integral(17, 0)
    assert certificate == -Q(793761118560742, 84653362917552429)
    assert certificate < 0
    x, k, z = s.symbols('x k z', real=True)
    h, hp, hpp = s.symbols('h hp hpp')
    operator = -(1-x*x)*k*k*hpp-(k*(1-x*x)-5*x)*k*hp+(3+2*k*x)*h
    transformed = s.expand(operator.subs(x, z/k-1))
    reduced = s.simplify(transformed.subs(hpp, -(2*z+5)*hp/(2*z)-2*h/z))
    assert s.simplify(reduced-(2*k+3)*h-s.Rational(5, 2)*z*hp) == 0

    u = s.symbols('u', positive=True)
    r = 1-8*u+8*u*u
    gamma = 16*u*(1-u)*(1-2*u)**2
    mixed = 3*(2+r*r)/gamma
    w2 = 36-48*u*u+16*u**3
    b0numer = 6-48*u+60*u*u-16*u**3
    perpendicular = 16*u*(1-u)*(6-13*u+4*u*u)**2/w2
    assert s.factor(b0numer**2/w2+perpendicular-1) == 0
    assert s.limit((perpendicular-gamma)/(u*u), u, 0, dir='+') == -s.Rational(16, 3)
    # The staple excess gives o(1) here. Sector bonus tends to3 per link.
    assert s.limit(2*u*(mixed-1/u+3/gamma), u, 0, dir='+') == -s.Rational(1, 2)
    # Exact conditional averaging instead gives -2/gamma at leading order.
    assert s.limit(2*u*(mixed-1/u-2/gamma), u, 0, dir='+') == -s.Rational(9, 8)
    return dict(radial_barrier_certificate=str(certificate),
                certificate_float=float(certificate),
                radial_comparison_identity=True,
                affine_coefficient_identity=True,
                sector_enriched_scaled_limit='-1/2',
                exact_conditional_scaled_limit='-9/8')


def positive_comparison_checks():
    rows = []
    for z in (0., .1, 1., 3., 5., 6., 10., 30., 100., 1000.):
        h = (4/3)*hyp1f1(2, 2.5, -z)
        hp = -(16/15)*hyp1f1(3, 3.5, -z)
        hpp = (32/35)*hyp1f1(4, 4.5, -z)
        residual = 2*z*hpp+(2*z+5)*hp+4*h
        assert abs(residual) < 3e-12*max(1., abs(h))
        B = -z*hp/h
        assert 0 <= B < 2.5
        rows.append(dict(z=z, B=B, radial_comparison_remainder=3-2.5*B))
    return rows


def conditional_integrals():
    rows = []
    for k in (0., .1, 1., 3., 5., 10., 100., 1000.):
        def weight(t):
            return math.exp(k*(math.cos(t)-1))*math.sin(t)**2
        norm = quad(weight, 0., math.pi, epsabs=2e-13, epsrel=2e-12)[0]
        def average(f):
            return quad(lambda t: f(math.cos(t))*weight(t), 0., math.pi,
                        epsabs=2e-13, epsrel=2e-12)[0]/norm
        m = average(lambda x: x)
        ratio = m/k if k else .25
        radial_norm = average(lambda x: (3*x-k*(1-x*x))**2)
        angular_norm = average(lambda x: (3+k*x)**2*(1-x*x)/3)
        radial_formula = 6-15*ratio
        angular_formula = 1+(k+5/k)*m if k else 2.25
        assert abs(radial_norm-radial_formula) < 2e-9
        assert abs(angular_norm-angular_formula) < 2e-8
        gamma_rad = 3*ratio
        gamma_ang = 1-ratio
        p = max(3., k+.5)
        r = max(3., 2*k-13/4)
        assert radial_norm >= r*gamma_rad-2e-9
        assert angular_norm >= p*gamma_ang-2e-9
        rows.append(dict(kappa=k, mean=m,
                         radial_generator_norm=radial_norm,
                         angular_generator_norm=angular_norm,
                         radial_formula_error=abs(radial_norm-radial_formula),
                         angular_formula_error=abs(angular_norm-angular_formula)))
    return rows


def scaled_family():
    rows = []
    for beta in (2500., 10000., 1000000., 100000000.):
        u = 1/(2*math.sqrt(beta))
        gamma = 16*u*(1-u)*(1-2*u)**2
        trace = 1-8*u+8*u*u
        mixed = 3*(2+trace*trace)/gamma
        diag = 6-4*u*u
        w2 = 36-48*u*u+16*u**3
        w = math.sqrt(w2)
        k = beta*w
        mean = float(ive(2, k)/ive(1, k))
        perpendicular = 16*u*(1-u)*(6-13*u+4*u*u)**2/w2
        radial = 1-perpendicular
        force_excess = 16*u**3*(1-u)/(w+diag)
        base = mixed+.5+beta*(force_excess-4*u)
        bonus = 3*mean*(1-15/(4*k))*radial/gamma
        sector = base+bonus
        dr = 6-15*mean/k
        da_minus_k = 1+k*(mean-1)+5*mean/k
        # Algebraically exact stable rearrangement of D/gamma+M+beta*H_off.
        exact = mixed+beta*(force_excess-4*u)
        exact += (dr*radial+da_minus_k*perpendicular+k*(perpendicular-gamma))/gamma
        assert sector < 0 and exact < 0
        rows.append(dict(beta=beta, kappa=k,
                         sector_bonus_to_gradient_ratio=bonus,
                         sector_enriched_coefficient=sector,
                         normalized_sector_enriched=sector/math.sqrt(beta),
                         exact_conditional_coefficient=exact,
                         normalized_exact_conditional=exact/math.sqrt(beta)))
    return rows


def main():
    print(json.dumps(dict(
        status='passed', exact_checks=exact_checks(),
        comparison_function_checks=positive_comparison_checks(),
        conditional_integral_checks=conditional_integrals(),
        scaled_wilson_family=scaled_family(),
        new_radial_sector_gap='max(3,2*kappa-13/4)',
        angular_sector_gap='max(3,kappa+1/2)',
        actual_integrated_sector_inequality_proved=True,
        weak_coupling_global_coercivity_proved=False,
        physical_mass_gap_proved=False, lean_verified=False), indent=2))


if __name__ == '__main__':
    main()
