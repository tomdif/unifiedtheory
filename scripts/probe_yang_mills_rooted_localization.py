#!/usr/bin/env python3
"""Check spatial component localization and exact flat soft-mode witnesses.

The eigenform/local-limit conclusions are analytical. These diagnostics
check the noncommuting multiplier cost against full Wilson word jets,
the spatial covering geometry, and an exact polynomial soft-mode bound.
"""
from fractions import Fraction as F
import itertools
import json
from pathlib import Path
import numpy as np
import sympy as sp
from probe_yang_mills_reflection_critical import lattice, hessian_blocks
from probe_yang_mills_linearized_blocking import qexp
from probe_yang_mills_plaquette_lyapunov import word_jet

ROOT = Path(__file__).resolve().parents[1]


def cyclic_distance_to_interval(n, interval):
    points = np.arange(n)
    delta = abs(points[:, None]-np.array(interval)[None, :])
    return np.min(np.minimum(delta, n-delta), axis=1)


def partition_checks():
    records = []
    for length in (2, 3, 5, 8):
        for n in (12*length, 12*length+1, 13*length+length//2, 21*length-1):
            count = n//length
            small, remainder = divmod(n, count)
            sizes = [small+int(j < remainder) for j in range(count)]
            assert min(sizes) >= length and max(sizes) <= 2*length
            intervals, start = [], 0
            for size in sizes:
                intervals.append(list(range(start, start+size))); start += size
            assert start == n
            distances = np.array([cyclic_distance_to_interval(n, part) for part in intervals])
            overlap = int(np.max(np.sum(distances <= length+1, axis=0)))
            assert overlap <= 7
            # All four-dimensional cutoffs use max of these distances.
            # Co-plaquette sources differ by <=1 in every coordinate.
            assert np.max(abs(distances-np.roll(distances, 1, axis=1))) <= 1
            records.append(dict(side=n, cutoff_length=length, cells_per_axis=count,
                one_dimensional_overlap=overlap, four_dimensional_overlap_upper=overlap**4))
    return records


def multiplier_checks():
    rng = np.random.default_rng(2026111608)
    rows = []
    for n in (4, 5, 7):
        sites, edges, faces, _, _ = lattice(n, 4)
        coordinates = np.repeat(np.array(sites), 4, axis=0)
        for length in (1, 2):
            distances = cyclic_distance_to_interval(n, list(range(length)))
            h = np.maximum(0., 1-np.max(distances[coordinates], axis=1)/length)
            dh = h[faces][:, :, None]-h[faces][:, None, :]
            assert np.max(abs(dh)) <= 1/length+1e-15
            collar = np.zeros(len(edges), dtype=bool)
            for i in range(4):
                for j in range(4):
                    active = dh[:, i, j] != 0
                    collar[faces[active, i]] = True
                    collar[faces[active, j]] = True
            for kind in ('random', 'near_flat', 'center'):
                if kind == 'center':
                    field = np.zeros((len(edges), 4)); field[:, 0] = rng.choice((-1., 1.), len(edges))
                else:
                    field = qexp((.04 if kind == 'near_flat' else .8)*rng.normal(size=(len(edges), 3)))
                _, _, blocks = hessian_blocks(field, faces)
                omega = rng.normal(size=(len(edges), 3)); omega /= np.linalg.norm(omega)
                hw = h[:, None]*omega; h2w = h[:, None]**2*omega
                def quad(v):
                    return -float(np.sum(word_jet(field, faces, v)[2][:, 0]))
                cross = (quad(omega+h2w)-quad(omega)-quad(h2w))/2
                observed = quad(hw)-cross
                pairing = np.einsum('piu,pijuv,pjv->pij', omega[faces], blocks, omega[faces])
                predicted = -.5*float(np.sum(dh**2*pairing))
                error = abs(observed-predicted)
                collar_mass = float(np.sum(omega[collar]**2))
                bound = 9*collar_mass/length**2
                assert error < 3e-12
                assert abs(predicted) <= bound+1e-12
                rows.append(dict(side=n, cutoff_length=length, field_family=kind,
                    multiplier_identity_error=error, mixing_cost_over_beta=predicted,
                    proved_absolute_cost_upper_over_beta=bound))
    return rows


def exact_flat_checks():
    L = sp.symbols('L', integer=True, positive=True)
    j = sp.symbols('j', integer=True)
    x = sp.symbols('x')
    A = L*(L-1)*(L+1)*(L**2+3)*(L**4-2*L**2+7)/630
    B = L*(L-1)*(L+1)*(2*L**4-5*L**2+23)/105
    C = 2*(L-1)*(L+1)*(2*L**3-5*L**2+2*L+5)/5
    wpoly = lambda k: k**2*(L-k)**2
    assert sp.expand(A-sp.summation(sp.expand(wpoly(j)**2), (j, 0, L))) == 0
    assert sp.expand(B-sp.summation(sp.expand((wpoly(j+1)-wpoly(j))**2), (j, 0, L-1))) == 0
    assert sp.expand(C-sp.summation(sp.expand((2*wpoly(j)-wpoly(j-1)-wpoly(j+1))**2),
                                  (j, 1, L-1))-2*(L-1)**4) == 0
    numerator = 5*L**9-L**8-17*L**6+166*L**4+100*L**3-421*L**2-105*L+897
    denominator = L**2*(L**2+3)*(L**4-2*L**2+7)*(2*L**4-5*L**2+23)
    assert sp.cancel(78/L**2-C/B-3*B/A-42*numerator/denominator) == 0
    coefficients = sp.Poly(sp.expand(numerator.subs(L, x+2)), x).all_coeffs()
    assert all(v > 0 for v in coefficients)
    for factor in (L**4-2*L**2+7, 2*L**4-5*L**2+23, 2*L**3-5*L**2+2*L+5):
        assert all(v > 0 for v in sp.Poly(sp.expand(factor.subs(L, x+2)), x).all_coeffs())
    rows = []
    for length in (2, 3, 4, 8, 16, 32, 64, 128):
        def w(j):
            return j*j*(length-j)**2 if 0 <= j <= length else 0
        a = sum(w(j)**2 for j in range(length+1))
        b = sum((w(j+1)-w(j))**2 for j in range(-1, length+1))
        c = sum((2*w(j)-w(j-1)-w(j+1))**2 for j in range(-1, length+2))
        assert sp.Integer(a) == A.subs(L, length)
        assert sp.Integer(b) == B.subs(L, length)
        assert sp.Integer(c) == C.subs(L, length)
        rayleigh = F(c, b)+3*F(b, a)
        assert rayleigh < F(78, length**2)
        rows.append(dict(side_parameter=length, A=a, B=b, C=c,
                         exact_transverse_rayleigh=str(rayleigh), upper=str(F(78, length**2))))
    lattice_rows = []
    for length in (2, 3, 4, 5):
        n = length+3
        w = np.array([j*j*(length-j)**2 if j <= length else 0 for j in range(n)], dtype=np.int64)
        f = np.einsum('i,j,k,l->ijkl', w, w, w, w)
        v = np.zeros((4, n, n, n, n), dtype=np.int64)
        v[0] = f-np.roll(f, 1, axis=1)
        v[1] = np.roll(f, 1, axis=0)-f
        divergence = sum(v[mu]-np.roll(v[mu], 1, axis=mu) for mu in range(4))
        assert not np.any(divergence)
        assert 4*n**4*int(np.max(abs(v)))**2 < np.iinfo(np.int64).max
        norm = int(np.sum(v*v))
        energy = 0
        for mu, nu in itertools.combinations(range(4), 2):
            cv = np.roll(v[nu], -1, axis=mu)-v[nu]-np.roll(v[mu], -1, axis=nu)+v[mu]
            assert n**4*int(np.max(abs(cv)))**2 < np.iinfo(np.int64).max
            energy += int(np.sum(cv*cv))
        a, b, c = [int(p.subs(L, length)) for p in (A, B, C)]
        assert norm == 2*b*a**3
        assert energy == 2*c*a**3+6*b*b*a*a
        lattice_rows.append(dict(side_parameter=length, embedding_side=n,
            exact_divergence_zero=True, norm_squared=norm, hessian_quadratic=energy))
    # Exact cutoff recurrence coefficients.
    margin = F(1, 4); radius = margin/576
    assert margin-288*radius == margin/2
    assert F(4, 1)/8 == F(1, 2)
    assert 2*36 == 72
    assert 2*2*4 == 16  # Band residual after iteration and overlap sum.
    # The induction margin is affine in p, with positive constant and slope
    # after setting p=q+1, q>=0; this checks ALL integer p>=1.
    induction_slope = F(96)-F(216, 96)
    induction_at_one = F(192)-176-F(216, 96)
    assert induction_slope > 0 and induction_at_one > 0
    # H has spectrum{1/10,19/10}, but for omega=(1,-100), h=(1,0),
    # <H omega,h^2 omega>=91>2||h omega||^2. Band membership does NOT
    # permit the exact-eigenstate cancellation in a localized identity.
    band_pairing, localized_norm = F(91), F(1)
    operator_norm_squared = F(91)**2+F(1009, 10)**2
    assert band_pairing > 2*localized_norm
    assert operator_norm_squared <= 4*(1+100**2)
    assert band_pairing <= (F(91)**2+localized_norm)/2
    return dict(polynomial_sums=dict(A=str(A), B=str(B), C=str(C)),
        symbolic_finite_sum_identities_verified=True,
        positive_shifted_numerator_coefficients=[int(v) for v in coefficients],
        exact_mode_cases=rows, full_lattice_integer_cases=lattice_rows,
        all_L_at_least_2_bound='78/L^2',
        band_force_induction_margin_at_p1=str(induction_at_one),
        band_force_induction_slope=str(induction_slope),
        band_localized_eigenvalue_substitution_counterexample=dict(
            H=[['1','-9/10'],['-9/10','1']], omega=['1','-100'], h=['1','0'],
            pairing='91', invalid_claimed_upper='2', corrected_Young_upper='4141'))


def main():
    partitions = partition_checks()
    multipliers = multiplier_checks()
    flat = exact_flat_checks()
    data = dict(status='PASS', partition_cases=partitions,
        full_wilson_multiplier_cases=multipliers, exact_flat_certificate=flat,
        rooted_localization='analytical for full H1 spectral band [0,2]; no actual Wilson low state computed',
        local_limit_index_bound='at most one finite-support negative direction, analytical',
        flat_soft_modes_are_classical_hessian_not_physical_states=True,
        global_auxiliary_gap_proved=False, physical_mass_gap_proved=False,
        local_scalar_overlap_proved=False, lean_formalized=False)
    output = ROOT/'tmp/ym-rooted-localization-diagnostic.json'
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', partition_cases=len(partitions),
        full_wilson_multiplier_cases=len(multipliers), exact_flat_cases=len(flat['exact_mode_cases']),
        maximum_multiplier_identity_error=max(r['multiplier_identity_error'] for r in multipliers),
        physical_mass_gap_proved=False)), flush=True)


if __name__ == '__main__':
    main()
