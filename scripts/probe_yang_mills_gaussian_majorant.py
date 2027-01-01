#!/usr/bin/env python3
"""Check ingredients of a fixed-J, scale/volume-uniform Gaussian upper bound.

The proof is analytic in the README. Finite numerical checks below stress
the scalar envelope and the periodic Holder normalization; they do not
certify the proof in Lean or identify the Gaussian comparison with YM.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.special import gamma

from probe_yang_mills_quadratic_integral import uniform_characteristic, wrap

ROOT = Path(__file__).resolve().parents[1]


def roll(length, depth):
    mass = np.array([1.])
    for _ in range(depth):
        mass = np.convolve(mass, np.ones(length)/length)
    error = float(abs(mass.sum()-1))
    assert error < 1e-12
    mass /= mass.sum()
    points = np.arange(len(mass))-(len(mass)-1)//2
    return points, mass, error


def h_values(frequency, points, radius):
    out = np.empty((len(frequency), len(points)), dtype=complex)
    box_minus = uniform_characteristic(frequency, 2*radius+1)-1
    for i, p in enumerate(frequency):
        if p == 0:
            out[i] = -points
            continue
        if abs(p)*radius < 1e-3:
            box_minus[i] = -2*np.mean(np.sin(p*np.arange(-radius, radius+1)/2)**2)
        out[i] = (box_minus[i]-np.expm1(1j*p*points))/np.expm1(1j*p)
    return out


def scalar_checks():
    rng = np.random.default_rng(2026111331)
    records = []
    for length, depth in [(3, 4), (3, 16), (3, 64), (7, 4), (7, 16), (31, 16), (127, 4)]:
        radius = (depth+3)*length
        points, mass, normalization = roll(length, depth)
        random = rng.uniform(-np.pi, np.pi, size=(160, 2))
        small = np.r_[0., np.logspace(-10, 1, 50)/radius]
        targeted = np.array([(p, q) for p in small for q in [p, -p, .37, -.37+1/(length*np.sqrt(depth))]])
        p, q = wrap(np.r_[random[:, 0], targeted[:, 0]]), wrap(np.r_[random[:, 1], targeted[:, 1]])
        rho = lambda x:1/(1+length*np.abs(wrap(x)))
        a = lambda x:np.minimum(length, np.divide(1., np.abs(x), out=np.full_like(x, np.inf), where=x!=0))
        k = rho(p+q)**2+rho(p)*rho(q)
        maxima = dict(mean=0., one_h_phase=0., two_h=0., two_phases=0.)
        for start in range(0, len(p), 32):
            stop = min(start+32, len(p))
            pp, qq = p[start:stop], q[start:stop]
            hp, hq = h_values(pp, points, radius), h_values(qq, points, radius)
            ep, eq = np.exp(1j*pp[:, None]*points), np.exp(1j*qq[:, None]*points)
            ratios = dict(
                mean=np.abs(hp@mass)/((depth+3)*a(pp)*rho(pp)),
                one_h_phase=np.abs((hp*eq)@mass)/((depth+3)*a(pp)*k[start:stop]),
                two_h=np.abs((hp*hq)@mass)/((depth+3)**2*a(pp)*a(qq)*k[start:stop]),
                two_phases=np.abs((ep*eq)@mass)/k[start:stop])
            for key, value in ratios.items():
                maxima[key] = max(maxima[key], float(value.max()))
        # Deliberately non-optimal universal constants; the all-frequency
        # argument is supplied by derivatives and small/large-frequency cases.
        assert max(maxima.values()) < 100*np.pi**2*(1+np.pi)**4
        records.append(dict(block_length=length, rolls=depth, frequency_pairs=len(p),
                            maximum_dimensionless_ratios=maxima,
                            floating_roll_mass_error=normalization))
    return records


def grid_norms(length, coarse):
    n = length*coarse
    step = 2*np.pi/coarse
    coordinates = step*np.fft.fftfreq(n)*n
    squared = sum(np.reshape(coordinates**2, (1,)*i+(n,)+(1,)*(3-i)) for i in range(4))
    functions = []
    for axis in [0, 1]:
        weight = np.reshape((1+np.abs(coordinates))**-2, (1,)*axis+(n,)+(1,)*(3-axis))
        functions.append(np.divide(weight, squared, out=np.zeros_like(squared), where=squared>0))
    kernel = np.ones((n,)*4)
    for axis in range(4):
        kernel *= np.reshape((1+np.abs(coordinates))**-2, (1,)*axis+(n,)+(1,)*(3-axis))
    p, s = 7/4, 7/6
    norm_f = float(step**4*np.sum(functions[0]**p))**(1/p)
    norm_g = float(step**4*np.sum(functions[1]**p))**(1/p)
    norm_k = float(step**4*np.sum(kernel**s))**(1/s)
    convolution = np.fft.ifftn(np.fft.fftn(functions[0])*np.fft.fftn(functions[1])).real
    integral = float(step**8*np.sum(convolution*kernel))
    budget = norm_f*norm_g*norm_k
    assert integral <= budget+1e-9 and integral >= -1e-9
    return dict(block_length=length, coarse_period=coarse, fine_period=n,
                scaled_grid_spacing=step, anisotropic_L7_over4_norm=norm_f,
                kernel_L7_over6_norm=norm_k, trilinear_integral=integral,
                holder_budget=budget, holder_ratio=integral/budget)


def main():
    paths = ['scripts/probe_yang_mills_gaussian_majorant.py',
             'scripts/probe_yang_mills_quadratic_integral.py',
             'scripts/probe_yang_mills_quadratic_kernel.py']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    continuum_p_power = (32/15)*np.pi**1.5*gamma(.25)/gamma(1.75)
    report = dict(status='gaussian_majorant_ingredient_checks_passed',
                  scalar_envelopes=scalar_checks(),
                  finite_grid_holder=[grid_norms(l, c) for l, c in [(3, 1), (3, 3), (3, 8), (7, 3), (15, 1), (31, 1)]],
                  continuum_anisotropic_norm_power_7_over4=continuum_p_power,
                  continuum_kernel_L7_over6_norm=(3/2)**(24/7),
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  fixed_J_scale_volume_upper_argument_analytic=True,
                  fixed_J_upper_bound_lean_verified=False,
                  uniform_in_J_upper_bound_proved=False,
                  full_raw_plus_frame_remainder_upper_bound_proved=False,
                  actual_evolving_law_bound_proved=False, mass_gap_proved=False,
                  limitations=[
                      'The finite tests stress ingredients, while the universal envelope and lattice-sum bounds are analytic arguments rather than numerical proofs.',
                      'The upper bound concerns the quadratic frame correction under the specified Gaussian covariance. It does not include all raw predictor terms, higher orders or branches.',
                      'The polynomial dependence on J is deliberately coarse and supplies no decay as J grows.',
                      'No estimate for the actual evolving Yang-Mills law or mass gap is established.'])
    (ROOT/'data/yang_mills_gaussian_majorant_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], scalar_geometries=len(report['scalar_envelopes']),
                          finite_grids=len(report['finite_grid_holder']), mass_gap_proved=False)))


if __name__ == '__main__':
    main()
