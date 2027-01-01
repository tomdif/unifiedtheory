#!/usr/bin/env python3
"""Rational checks for JOINT_FLUX_GAP.md using the rotor and shape certificates."""
import argparse
from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / 'data'
OUT = DATA / 'joint_flux_gap.json'


def atan_inverse(m):
    p = sum(F((-1)**j, (2*j+1)*m**(2*j+1)) for j in range(20))
    return p, p+F(1, 41*m**41)


def log_bounds(x):
    assert 1 <= x <= 2
    y = (x-1)/(x+1)
    p = 2*sum(y**(2*j+1)/(2*j+1) for j in range(25))
    return p, p + 2*y**51/(51*(1-y*y))


def decimal_bounds(pair, places=12):
    d = 10**places
    lo, hi = pair
    assert 0 < lo <= hi
    def fmt(i):
        return f'{i//d}.{i%d:0{places}d}'
    return [fmt(lo*d//1), fmt(-(-hi*d//1))]


def certificate():
    wind = json.loads((DATA/'winding_hamiltonian_gap.json').read_text())
    clock = json.loads((DATA/'shape_transfer_gap.json').read_text())
    assert clock['lambda_exact'] == '1/100'
    shape = clock['certificate']
    rotor = next(r for r in wind['records'] if r['cut'] == 8)
    assert wind['g'] == '83/100'
    unit = wind['integer_scale']
    delta0, delta1 = [F(x, unit) for x in rotor['unit_loading_cost']]
    l0, l1 = [F(shape['scalar_radial'][side], shape['denominator']) for side in ('lower', 'upper')]
    f0, f1 = atan_inverse(5)
    h0, h1 = atan_inverse(239)
    pi0, pi1 = 16*f0-4*h1, 16*f1-4*h0
    z = 10**20
    i = isqrt(2*z*z)
    r0, r1 = F(i,z), F(i+1,z)
    a0, a1 = 6*(r0-1)-delta1, 6*(r1-1)-delta0
    cost0 = F(1,100) + log_bounds(4/(pi1*l1))[0]
    cost1 = F(1,100) + log_bounds(4/(pi0*l0))[1]
    gap0, gap1 = a0-cost1, a1-cost0
    assert F(9459144,10**8) < gap0 < gap1 < F(9459157,10**8)
    jc0, jc1 = (delta0+cost0)/(2*(r1-1)), (delta1+cost1)/(2*(r0-1))
    def interval(name):
        qlo, qhi = [F(shape[name][side], shape['denominator'])
                    for side in ('ratio_lower', 'ratio_upper')]
        return log_bounds(1/qhi)[0], log_bounds(1/qlo)[1]
    lift = interval('circle_lift')
    scalar = interval('shape')
    assert F(9,100) < lift[0] < lift[1] < gap0 < gap1 < F(1,10) < scalar[0]
    # At the fixed classical shape, changing one unit winding saves c.
    center = (a0-F(1,200), a1-F(1,200))
    # Rotor mass on k=0 by the first two eigenvalues in the loaded arm.
    g2 = F(6889,10000)
    e00 = F(rotor['levels'][0][0]['interval'][0],unit)
    e10 = F(rotor['levels'][1][0]['interval'][0],unit)
    e11 = F(rotor['levels'][1][1]['interval'][0],unit)
    assert e11 > 3*g2+1/g2
    ground_mass = (e11-3*g2-1/g2)/(e11-e10)
    assert ground_mass > F(1,2)
    shape_overlap = F(99,100)*l0*pi0/4
    assert shape_overlap > F(2,3)
    assert 1/g2-e00 < F(3,5) and 3*(2-r0) < 2
    # Integrating t from 0 to 1 suffices. exp(3)>10 by its first four terms.
    assert 1+3+F(9,2)+F(27,6) > 10
    hopping_lower = F(1,2)*F(2,3)*F(9,10)/3
    assert hopping_lower == F(1,10)
    d, eps = F(9,100), F(1,10000)
    remaining = d-4*eps
    eigen_bound = 16*eps**2/remaining
    resolvent_error = 16*(eigen_bound+(4*eps+eigen_bound)**2/remaining)/d**2
    leakage = (4*eps/remaining)**2
    assert eigen_bound < F(2,10**6)
    assert resolvent_error < F(1,100)
    assert leakage < F(1,50000)
    return dict(loading=decimal_bounds((delta0,delta1),13),
                fixed_center_gap=decimal_bounds(center),
                confinement_cost=decimal_bounds((cost0,cost1)),
                critical_J=decimal_bounds((jc0,jc1)),
                joint_scalar_gap=decimal_bounds((gap0,gap1)),
                joint_angle_modulus_log_gap=decimal_bounds(lift),
                shape_only_log_gap=decimal_bounds(scalar),
                zero_site_mass_lower=str(ground_mass), shape_overlap_lower='2/3',
                effective_hopping_lower=str(hopping_lower),
                perturbation=dict(max_epsilon=str(eps), energy_bound=str(eigen_bound),
                                  scaled_error_upper=str(resolvent_error),
                                  leakage_upper=str(leakage),
                                  uniform_gap_coefficient='9/50',
                                  gap_lower_at_max_epsilon=str(F(9,50)*eps**2)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable the certificate checks.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    result = json.dumps(certificate(), indent=2)+'\n'
    if parser.parse_args().write:
        OUT.write_text(result)
    print(result, end='')
