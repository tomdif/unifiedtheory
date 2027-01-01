#!/usr/bin/env python3
"""Exact toron-cell Rayleigh certificates for four remaining flux classes.

Integer witnesses and cyclotomic Laurent polynomials are persisted. Their
verification needs no eigensolver. Cell coverage uses explicit sine/cosine
interval bounds, not a numerical grid inference.
"""
import argparse
from fractions import Fraction
from functools import lru_cache
import itertools
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from threadpoolctl import threadpool_limits

from probe_yang_mills_flux_catalog import charged_hessian, lattice_data
from probe_yang_mills_flux_cut_certificate import angle_integers
from probe_yang_mills_stable_flux_holonomy import Interval, ComplexInterval, SCALE

ROOT = Path(__file__).resolve().parents[1]
CASES = [([-1, -1, -1, -1, 1, -1], [0], 16),
         ([-1, -1, 0, 0, -1, 0], [0], 96),
         ([-1, -1, 0, 0, -1, 1], [0, 1], 24),
         ([-1, -1, 0, 0, 0, 0], [0, 1], 48)]
VECTOR_SCALE = 10**6


@lru_cache(None)
def roots(grid):
    assert grid >= 4 and grid & (grid-1) == 0
    one, two = Interval.integer(1), Interval.integer(2)
    cosine = two.sqrt()/two  # pi/4
    steps = grid.bit_length()-2
    for _ in range(steps):
        previous = cosine
        cosine = ((one+previous)/two).sqrt()
        sine = ((one-previous)/two).sqrt()
    # After log2(grid)-1 half angles, this is exp(i*pi/(2*grid)).
    root = ComplexInterval(cosine, sine)
    result = [ComplexInterval(one)]
    for _ in range(4*grid-1):
        result.append(result[-1]*root)
    return tuple(result)


def polynomial_data(flux, axes, grid, center, real, imag):
    sites, _, faces, _ = lattice_data(4)
    order, degree = 4*grid, 2*grid
    a = angle_integers(flux)*(grid//2)
    for axis, index in zip(axes, center):
        a[axis::4] += index
    zero = (0,)*len(axes)
    polynomials = {zero: [0]*degree}

    def add(label, exponent, coefficient):
        if not coefficient:
            return
        polynomial = polynomials.setdefault(label, [0]*degree)
        exponent %= order
        polynomial[exponent % degree] += int(coefficient)*(1 if exponent < degree else -1)

    for face_index, face in enumerate(faces):
        x = sites[face_index//6]
        # Geometry uses the six lexicographic mu<nu planes at every site.
        mu, nu = list(itertools.combinations(range(4), 2))[face_index % 6]
        aa, b, c, d = map(int, a[face])
        holonomy = aa+b-c-d
        assert holonomy % 2 == 0
        theta = holonomy//2
        prefix = [0, aa, aa+b-c, holonomy]
        seam = [zero, tuple(int(axis == mu and x[mu] == 3) for axis in axes),
                tuple(int(axis == nu and x[nu] == 3) for axis in axes), zero]
        re = [int(real[e])*s for e, s in zip(face, [1, 1, -1, -1])]
        im = [int(imag[e])*s for e, s in zip(face, [1, 1, -1, -1])]
        for i in range(4):
            norm = re[i]**2+im[i]**2
            add(zero, theta, norm); add(zero, -theta, norm)
            for j in range(i+1, 4):
                r = re[i]*re[j]+im[i]*im[j]
                s = re[i]*im[j]-im[i]*re[j]
                exponent = prefix[j]-prefix[i]-theta
                label = tuple(b-a for a, b in zip(seam[i], seam[j]))
                opposite = tuple(-v for v in label)
                add(label, exponent, 2*r)
                add(label, exponent+grid, 2*s)
                add(opposite, -exponent, 2*r)
                add(opposite, -exponent-grid, 2*s)
    return {k: v for k, v in polynomials.items() if any(v)}


def evaluate(polynomial, grid):
    table = roots(grid)
    total = ComplexInterval(Interval.integer(0))
    for k, coefficient in enumerate(polynomial):
        if coefficient:
            total = total+ComplexInterval(Interval.integer(coefficient))*table[k]
    return total


def conjugate_polynomial(polynomial):
    degree = len(polynomial)
    result = [polynomial[0]]+[0]*(degree-1)
    for k in range(1, degree):
        result[degree-k] = -polynomial[k]
    return result


def cell_bound(polynomials, grid):
    values = {k: evaluate(v, grid) for k, v in polynomials.items()}
    total = Interval.integer(0)
    for value in values.values():
        total = total+value.re
    for label, coefficient in values.items():
        if not any(label) or next(v for v in label if v) < 0:
            continue
        opposite = tuple(-v for v in label)
        assert polynomials[opposite] == conjugate_polynomial(polynomials[label])
        length = sum(abs(v) for v in label)
        assert length <= 2 and length <= grid//2
        # |label . delta_phi| <= length*pi/grid <= pi/2.
        phase = roots(grid)[2*length]
        abs_real = Interval(0, max(abs(coefficient.re.lo), abs(coefficient.re.hi)))
        abs_imag = Interval(0, max(abs(coefficient.im.lo), abs(coefficient.im.hi)))
        total = total+Interval.integer(2)*(abs_real*(Interval.integer(1)-phase.re)
                                          +abs_imag*phase.im)
    return total


def support(axes):
    sites, edges, _, _ = lattice_data(4)
    return np.array([edges[x, mu] for x in sites
        if all(x[j] < 3 for j in range(4) if j not in axes) for mu in range(4)])


def verify(row, flux, axes, grid):
    chosen = support(axes)
    re, im = np.zeros(1024, dtype=np.int64), np.zeros(1024, dtype=np.int64)
    re[chosen] = row['integer_real']; im[chosen] = row['integer_imag']
    coefficients = polynomial_data(flux, axes, grid, row['center'], re, im)
    serialized = [{'frequency': list(k), 'polynomial': v} for k, v in sorted(coefficients.items())]
    assert serialized == row['fourier_polynomials']
    norm = sum(int(a)**2+int(b)**2 for a, b in zip(re, im))
    assert norm == row['integer_norm_squared'] and norm > 0
    bound = cell_bound(coefficients, grid)
    margin = Fraction(row['certified_negative_bound'])
    assert bound.hi*margin.denominator <= -2*norm*margin.numerator*SCALE
    return margin


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--case', type=int, required=True, choices=range(4))
    parser.add_argument('--grid', type=int, default=8)
    parser.add_argument('--verify-only', action='store_true')
    args = parser.parse_args()
    flux, axes, size = CASES[args.case]
    output = ROOT/f'tmp/ym-flux-seam-{args.case}-certificate.json'
    if args.verify_only:
        data = json.loads(output.read_text())
        assert data['flux'] == flux and data['axes'] == axes and data['labels'] == size
        grid = data['grid']
        seen, margins = set(), []
        for row in data['witnesses']:
            key = tuple(row['center']); assert key not in seen
            seen.add(key); margins.append(verify(row, flux, axes, grid))
        assert seen == set(itertools.product(range(grid), repeat=len(axes)))
        assert Fraction(data['common_negative_bound']) == min(margins)
        print(json.dumps(dict(status='PASS', case=args.case, cells=len(seen),
                              common_negative_bound=str(min(margins)),
                              exact_witness_verification_only=True)))
        return
    grid = args.grid
    chosen = support(axes)
    sites, _, _, _ = lattice_data(4)
    rng = np.random.default_rng(2026111554+args.case)
    records, failures = [], []
    with threadpool_limits(limits=1):
        for index, center in enumerate(itertools.product(range(grid), repeat=len(axes))):
            angles = np.zeros(4); angles[axes] = np.array(center)*np.pi/(4*grid)
            h, _, _ = charged_hessian(4, flux, angles)
            eigen, vectors = eigh(h[chosen][:, chosen].toarray(), subset_by_index=[0, 0])
            re, im = np.zeros(1024, dtype=np.int64), np.zeros(1024, dtype=np.int64)
            re[chosen] = np.rint(VECTOR_SCALE*vectors[:, 0].real).astype(np.int64)
            im[chosen] = np.rint(VECTOR_SCALE*vectors[:, 0].imag).astype(np.int64)
            coefficients = polynomial_data(flux, axes, grid, center, re, im)
            norm = sum(int(a)**2+int(b)**2 for a, b in zip(re, im))
            bound = cell_bound(coefficients, grid)
            if bound.hi >= 0:
                failures.append(dict(center=list(center), sampled_minimum=float(eigen[0]),
                                     cell_upper=bound.hi/(2*norm*SCALE)))
                continue
            margin = Fraction(1, 1)
            while bound.hi*margin.denominator > -2*norm*margin.numerator*SCALE:
                margin /= 2
            if index < 3:
                vector = (re+1j*im)/VECTOR_SCALE
                for _ in range(3):
                    delta = rng.uniform(-np.pi, np.pi, 4)
                    shifted, _, _ = charged_hessian(4, flux, angles+delta)
                    trial = np.repeat(np.exp(-2j*np.array(sites)@delta), 4)*vector
                    exact_value = sum(evaluate(p, grid).midpoint()
                        *np.exp(8j*np.dot(k, delta[axes])) for k, p in coefficients.items())
                    numeric = np.vdot(trial, shifted@trial)
                    assert abs(exact_value/(2*VECTOR_SCALE**2)-numeric) < 3e-11
            record = dict(center=list(center), sampled_minimum=float(eigen[0]),
                integer_real=re[chosen].tolist(), integer_imag=im[chosen].tolist(),
                integer_norm_squared=norm,
                fourier_polynomials=[{'frequency': list(k), 'polynomial': v}
                                     for k, v in sorted(coefficients.items())],
                certified_negative_bound=str(margin))
            records.append(record)
    if failures:
        print(json.dumps(dict(status='INCOMPLETE', case=args.case, grid=grid,
                              certified_cells=len(records), failures=failures)), flush=True)
        return
    data = dict(status='PASS', case=args.case, flux=flux, axes=axes, labels=size, grid=grid,
        vector_scale=VECTOR_SCALE, interval_scale=str(SCALE), witnesses=records,
        common_negative_bound=str(min(Fraction(r['certified_negative_bound']) for r in records)),
        all_continuous_torons_covered=True, global_auxiliary_gap_proved=False,
        physical_mass_gap_proved=False, volume_uniformity_proved=False, lean_formalized=False)
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', case=args.case, cells=len(records),
                          common_negative_bound=data['common_negative_bound'])), flush=True)


if __name__ == '__main__':
    main()
