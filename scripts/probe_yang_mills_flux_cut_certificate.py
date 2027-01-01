#!/usr/bin/env python3
"""Exact cyclotomic Rayleigh witnesses with holonomy-independent support.

Floating point only proposes integer vectors. Acceptance uses integer
polynomials in zeta_16 and outward integer intervals for their values.
The support argument covering all continuous torons is analytical.
"""
from fractions import Fraction
import argparse
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eigh
from threadpoolctl import threadpool_limits

from probe_yang_mills_flux_catalog import charged_hessian, flux_orbits, lattice_data
from probe_yang_mills_reducible_classification import PLANES
from probe_yang_mills_stable_flux_holonomy import Interval, ComplexInterval, SCALE

ROOT = Path(__file__).resolve().parents[1]
VECTOR_SCALE = 10**6


def angle_integers(flux):
    sites, edges, _, _ = lattice_data(4)
    a = np.zeros(len(edges), dtype=int)
    for (mu, nu), m in zip(PLANES, flux):
        for x in sites:
            if x[mu] == 3:
                a[edges[x, mu]] -= 4*m*x[nu]
            a[edges[x, nu]] += m*x[mu]
    return a


def exact_rayleigh_polynomial(flux, real, imag):
    """Return P with P(zeta16)=2 Q^2 <w,Hw>; Q w = real+i imag."""
    _, _, faces, _ = lattice_data(4)
    angles = angle_integers(flux)
    result = [0]*8

    def add(exponent, coefficient):
        exponent %= 16
        result[exponent % 8] += int(coefficient)*(1 if exponent < 8 else -1)

    for face in faces:
        a, b, c, d = map(int, angles[face])
        m = a+b-c-d
        prefix = [0, a, a+b-c, m]
        re = [int(real[e])*s for e, s in zip(face, [1, 1, -1, -1])]
        im = [int(imag[e])*s for e, s in zip(face, [1, 1, -1, -1])]
        for i in range(4):
            norm = re[i]**2+im[i]**2
            add(m, norm); add(-m, norm)
            for j in range(i+1, 4):
                r = re[i]*re[j]+im[i]*im[j]
                s = re[i]*im[j]-im[i]*re[j]
                e = 2*(prefix[j]-prefix[i])-m
                add(e, 2*r); add(-e, 2*r)
                add(e+4, 2*s); add(-e-4, 2*s)
    return result


def evaluate_polynomial(coefficients):
    one, two = Interval.integer(1), Interval.integer(2)
    root2 = two.sqrt()
    root = ComplexInterval((two+root2).sqrt()/two, (two-root2).sqrt()/two)
    power = ComplexInterval(one)
    total = ComplexInterval(Interval.integer(0))
    for coefficient in coefficients:
        total = total+ComplexInterval(Interval.integer(coefficient))*power
        power = power*root
    assert total.im.lo <= 0 <= total.im.hi
    return total.re


def verify_saved_witness(row, chosen):
    re, im = np.zeros(1024, dtype=np.int64), np.zeros(1024, dtype=np.int64)
    re[chosen] = row['integer_real']; im[chosen] = row['integer_imag']
    polynomial = exact_rayleigh_polynomial(row['flux'], re, im)
    assert polynomial == row['rayleigh_polynomial']
    norm = sum(int(a)**2+int(b)**2 for a, b in zip(re, im))
    assert norm == row['integer_norm_squared'] and norm > 0
    value = evaluate_polynomial(polynomial)
    assert value.hi < 0
    bound = Fraction(row['certified_negative_bound'])
    assert value.hi*bound.denominator <= -2*norm*bound.numerator*SCALE
    return bound


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--verify-only', action='store_true')
    args = parser.parse_args()
    sites, edges, _, _ = lattice_data(4)
    chosen = np.array([edges[x, mu] for x in sites if max(x) < 3 for mu in range(4)])
    if args.verify_only:
        saved = json.loads((ROOT/'tmp/ym-flux-cut-certificate.json').read_text())
        assert saved['support_indices'] == chosen.tolist()
        expected = {tuple(r['flux']): r for r in flux_orbits()}
        seen = set()
        bounds = []
        for row in saved['witnesses']:
            key = tuple(row['flux'])
            assert key not in seen and row['size'] == expected[key]['size']
            seen.add(key)
            bounds.append(verify_saved_witness(row, chosen))
        assert saved['certified_classes'] == len(seen)
        assert saved['certified_labels'] == sum(expected[k]['size'] for k in seen)
        assert Fraction(saved['common_negative_bound']) == min(bounds)
        assert set(expected)-seen == {tuple(r['flux']) for r in saved['unresolved_classes']}
        print(json.dumps(dict(status='PASS', verified_classes=len(seen),
                              common_negative_bound=str(min(bounds)),
                              exact_witness_verification_only=True)))
        return
    records, unresolved = [], []
    rng = np.random.default_rng(2026111553)
    with threadpool_limits(limits=1):
        for index, row in enumerate(flux_orbits()):
            h, _, _ = charged_hessian(4, row['flux'], np.zeros(4))
            restricted = h[chosen][:, chosen]
            # Dense subset diagonalization handles the large gauge nullspace
            # of the cut matrix without iterative near-zero convergence stalls.
            eigen, vectors = eigh(restricted.toarray(), subset_by_index=[0, 0])
            if eigen[0] > -1e-6:
                unresolved.append(dict(**row, sampled_cut_minimum=float(eigen[0])))
                continue
            re, im = np.zeros(1024, dtype=np.int64), np.zeros(1024, dtype=np.int64)
            re[chosen] = np.rint(VECTOR_SCALE*vectors[:, 0].real).astype(np.int64)
            im[chosen] = np.rint(VECTOR_SCALE*vectors[:, 0].imag).astype(np.int64)
            polynomial = exact_rayleigh_polynomial(row['flux'], re, im)
            norm = sum(int(a)**2+int(b)**2 for a, b in zip(re, im))
            value = evaluate_polynomial(polynomial)
            assert value.hi < 0
            proposed = Fraction(1, 1)
            while value.hi*proposed.denominator > -2*norm*proposed.numerator*SCALE:
                proposed /= 2
            vector = (re+1j*im)/VECTOR_SCALE
            numeric = float(np.vdot(vector, h@vector).real/(norm/VECTOR_SCALE**2))
            polynomial_numeric = (value.lo+value.hi)/(4*SCALE*norm)
            assert abs(numeric-polynomial_numeric) < 2e-11
            for torons in [np.full(4, np.pi/8), rng.uniform(-np.pi, np.pi, 4)]:
                shifted, _, _ = charged_hessian(4, row['flux'], torons)
                phases = np.repeat(np.exp(-2j*np.array(sites)@torons), 4)
                test = phases*vector
                assert abs(np.vdot(test, shifted@test)-np.vdot(vector, h@vector)) < 2e-11
            record = dict(**row, sampled_cut_minimum=float(eigen[0]),
                integer_real=re[chosen].tolist(), integer_imag=im[chosen].tolist(),
                integer_norm_squared=norm, rayleigh_polynomial=polynomial,
                certified_negative_bound=str(proposed))
            verify_saved_witness(record, chosen)
            records.append(record)
            print(json.dumps(dict(index=index, flux=row['flux'],
                                  certified_negative_bound=str(proposed))), flush=True)
    data = dict(status='PASS', support_indices=chosen.tolist(), vector_scale=VECTOR_SCALE,
        interval_scale=str(SCALE), certified_classes=len(records),
        certified_labels=sum(r['size'] for r in records),
        common_negative_bound=str(min(Fraction(r['certified_negative_bound']) for r in records)),
        witnesses=records, unresolved_classes=unresolved,
        continuum_toron_support_argument='analytical',
        global_auxiliary_gap_proved=False, physical_mass_gap_proved=False,
        volume_uniformity_proved=False, lean_formalized=False)
    output = ROOT/'tmp/ym-flux-cut-certificate.json'
    output.write_text(json.dumps(data, indent=2)+'\n')
    # Re-read the persisted artifact and re-verify every exact witness.
    saved = json.loads(output.read_text())
    for row in saved['witnesses']:
        verify_saved_witness(row, np.array(saved['support_indices']))
    print(json.dumps({k: data[k] for k in ['status', 'certified_classes', 'certified_labels',
                                         'common_negative_bound', 'unresolved_classes']}), flush=True)


if __name__ == '__main__':
    main()
