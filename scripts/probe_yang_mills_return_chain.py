#!/usr/bin/env python3
"""Check the physical return-chain comparison, not a Wilson spectrum.

Exact algebra establishes the comparison constants and two model formulas.
Numerical finite kernels test the weighted block identities, including
complex vectors, nonuniform stationary laws, and symmetry restriction.
"""
import json
import math
from pathlib import Path

import numpy as np
import sympy as sp
from threadpoolctl import threadpool_limits

ROOT = Path(__file__).resolve().parents[1]


def lower_gap(g, b):
    return 2*g*(1-b)/(1+g+math.sqrt((1-g)**2+4*b*g))


def exact_checks():
    g, k, lam, r = sp.symbols('g k lam r', real=True)
    b = k*k/(1+k*k)
    M = sp.Matrix([[1+k*k, k], [k, 1]])
    D = sp.diag(g, 1-b)
    poly = lam*lam-(1+g)*lam+g*(1-b)
    assert sp.simplify((D-lam*M).det()-poly) == 0
    factor = sp.expand(((1-r)*g)**2-(1+g)*(1-r)*g+g*(1-r*r))
    assert sp.factor(factor-r*(1-r)*g*(1-g)) == 0
    p, q, eps = sp.symbols('p q eps', positive=True)
    return_eigenvalue = (1-p)*q+p*(1-p)*q*q/(1-p*q)
    assert sp.factor(return_eigenvalue-(1-p)*q/(1-p*q)) == 0
    trace_gap = sp.factor(1-return_eigenvalue)
    assert sp.factor((1-q)/trace_gap-(1-p*q)) == 0
    rate = p*eps/(1-p)
    trap = sp.Matrix([[(1-rate)/2, (1-rate)/2, rate],
                      [(1-rate)/2, (1-rate)/2, rate],
                      [eps/2, eps/2, 1-eps]])
    characteristic = trap.charpoly('z')
    z = characteristic.gen
    assert sp.factor(characteristic.as_expr()-
        z*(z-1)*(z-1+eps/(1-p))) == 0
    returned = trap[:2, :2]+trap[:2, 2:]*trap[2:, :2]/eps
    assert (returned-sp.ones(2)/2).applyfunc(sp.factor) == sp.zeros(2)
    return dict(generalized_characteristic_polynomial=str(poly),
        multiplicative_factor_identity=str(sp.factor(factor)),
        slow_product_return_eigenvalue=str(sp.factor(return_eigenvalue)),
        slow_product_gap_ratio='1-p*q',
        rare_trap_characteristic='lambda*(lambda-1)*(lambda-1+epsilon/(1-p))',
        rare_trap_return_operator='uniform two-state refresh',
        symbolic_identities_passed=6)


def normalized_transfer(K):
    values, vectors = np.linalg.eigh(K)
    assert values[0] >= -2e-13
    h = vectors[:, -1]
    if h[0] < 0:
        h = -h
    assert np.min(h) > 0
    return K/values[-1], h


def audit_kernel(T, h, na, rng):
    n = len(h)
    P = T*h[None, :]/h[:, None]
    b = float(np.max(P[:, :na].sum(axis=1)))
    assert 0 < b < 1
    aa, ag, gg = T[:na, :na], T[:na, na:], T[na:, na:]
    H = np.linalg.solve(np.eye(na)-aa, ag)
    returned = gg+ag.T@H
    hg = h[na:]
    retP = returned*hg[None, :]/hg[:, None]
    row_error = float(np.max(abs(retP.sum(axis=1)-1)))
    assert row_error < 3e-12
    piG = hg*hg/float(hg@hg)
    balance_error = float(np.max(abs(piG[:, None]*retP-(piG[:, None]*retP).T)))
    assert balance_error < 3e-13
    assert np.linalg.eigvalsh(returned)[0] >= -3e-13
    assert np.linalg.norm(aa, 2) <= b+3e-13
    extension_norm = float(np.linalg.norm(H, 2)**2)
    assert extension_norm <= b/(1-b)+3e-12
    gamma = float(1-np.linalg.eigvalsh(T)[-2])
    g = float(1-np.linalg.eigvalsh(returned)[-2])
    lower = lower_gap(g, b)
    assert gamma >= lower-3e-13 and gamma <= g+3e-13
    assert lower >= (1-math.sqrt(b))*g-3e-13
    compressed = gg-np.outer(hg, hg)
    centered_return = returned-np.outer(hg, hg)/float(hg@hg)
    compression_error = float(np.linalg.norm(centered_return-compressed, 2))
    assert compression_error <= b+3e-13
    excursion = ag.T@H
    assert np.linalg.eigvalsh(excursion)[0] >= -3e-13
    assert np.linalg.norm(excursion, 2) <= b+3e-13
    Paa, Pga = P[:na, :na], P[na:, :na]
    expected_clock = 1+Pga@np.linalg.solve(np.eye(na)-Paa, np.ones(na))
    assert np.max(expected_clock) <= 1/(1-b)+3e-12
    tail = Pga.copy()
    for steps in range(1, 9):
        assert np.max(tail@np.ones(na)) <= b**steps+3e-13
        tail = tail@Paa
    max_square_error = 0.
    for _ in range(3):
        psi = rng.normal(size=n)+1j*rng.normal(size=n)
        psi -= (np.vdot(hg, psi[na:])/float(hg@hg))*h
        u, v = psi[na:], psi[:na]-H@psi[na:]
        full_energy = float(np.vdot(psi, psi-T@psi).real)
        trace_energy = float(np.vdot(u, u-returned@u).real)
        remainder = float(np.vdot(v, v-aa@v).real)
        square_error = abs(full_energy-trace_energy-remainder)/(1+full_energy)
        max_square_error = max(max_square_error, square_error)
        assert square_error < 3e-12
        x, y = np.linalg.norm(u), np.linalg.norm(v)
        variance = float(np.vdot(psi, psi).real-abs(np.vdot(h, psi))**2)
        upper = x*x+(math.sqrt(b/(1-b))*x+y)**2
        assert variance <= upper+3e-11
        assert g*x*x+(1-b)*y*y >= lower*upper-3e-11
        assert full_energy >= lower*variance-3e-11
    return dict(dimension=n, removed_states=na, uniform_entry_probability=b,
        full_gap=gamma, return_gap=g, comparison_lower=lower,
        harmonic_extension_norm_squared=extension_norm,
        maximum_return_clock=float(np.max(expected_clock)),
        return_row_sum_error=row_error, detailed_balance_error=balance_error,
        relative_block_square_error=max_square_error,
        centered_compression_difference=compression_error)


def weighted_kernel_checks():
    rng = np.random.default_rng(2026111602)
    rows = []
    for n in (4, 7, 12):
        for na in (1, 2):
            for rare_weight in (.01, .1, 1.):
                for trial in range(8):
                    B = rng.uniform(.1, 1., (n, n))
                    weights = np.ones(n); weights[:na] = rare_weight
                    K = (B@B.T+np.diag(rng.uniform(.1, 3., n)))
                    K *= weights[:, None]*weights[None, :]
                    T, h = normalized_transfer(K)
                    row = audit_kernel(T, h, na, rng)
                    row.update(rare_amplitude_parameter=rare_weight, trial=trial,
                        model='finite positive comparison kernel; not Wilson')
                    rows.append(row)
    return rows


def symmetry_checks():
    rng = np.random.default_rng(2026111603)
    rows = []
    for n in (3, 5):
        B = rng.uniform(.1, 1., (n, n))
        base, h = normalized_transfer(B@B.T+.3*np.eye(n))
        for odd_eigenvalue in (.01, .8, .9999):
            center = np.array([[1+odd_eigenvalue, 1-odd_eigenvalue],
                               [1-odd_eigenvalue, 1+odd_eigenvalue]])/2
            T = np.kron(base, center)
            ground = np.kron(h, np.ones(2)/math.sqrt(2))
            P = T*ground[None, :]/ground[:, None]
            b = float(np.max(P[:, :2].sum(axis=1)))
            returned = T[2:, 2:]+T[2:, :2]@np.linalg.solve(
                np.eye(2)-T[:2, :2], T[:2, 2:])
            neutral = np.kron(np.eye(n-1), np.ones((2, 1))/math.sqrt(2))
            neutral_return = neutral.T@returned@neutral
            g = float(1-np.linalg.eigvalsh(neutral_return)[-2])
            gamma = float(1-np.linalg.eigvalsh(base)[-2])
            assert lower_gap(g, b) <= gamma+3e-13 and gamma <= g+3e-13
            rows.append(dict(base_dimension=n, center_odd_eigenvalue=odd_eigenvalue,
                neutral_full_gap=gamma, neutral_return_gap=g,
                unrestricted_full_gap=float(1-np.linalg.eigvalsh(T)[-2]),
                invariant_event_entry_bound=b))
    return rows


def product_and_trap_checks():
    rng = np.random.default_rng(2026111604)
    product, trap = [], []
    for p in (.1, .001, .000001):
        for q in (.5, .9, .99, .9999):
            slow = np.array([[1+q, 1-q], [1-q, 1+q]])/2
            hf = np.sqrt([p, 1-p])  # Rare coordinate first, for block ordering.
            T = np.kron(np.outer(hf, hf), slow)
            h = np.kron(hf, np.ones(2)/math.sqrt(2))
            row = audit_kernel(T, h, 2, rng)
            assert abs(row['full_gap']-(1-q)) < 3e-14
            assert abs(row['return_gap']-(1-q)/(1-p*q)) < 3e-14
            assert abs(row['uniform_entry_probability']-p) < 3e-14
            row.update(p=p, q=q, exact_gap_ratio=1-p*q)
            product.append(row)
        eps = p*p
        rate = p*eps/(1-p)
        P = np.array([[1-eps, eps/2, eps/2],
                      [rate, (1-rate)/2, (1-rate)/2],
                      [rate, (1-rate)/2, (1-rate)/2]])
        h = np.sqrt([p, (1-p)/2, (1-p)/2])
        T = h[:, None]*P/h[None, :]
        assert np.max(abs(T-T.T)) < 3e-15
        returned = T[1:, 1:]+T[1:, :1]@T[:1, 1:]/eps
        gamma = float(1-np.linalg.eigvalsh(T)[-2])
        assert abs(gamma-eps/(1-p)) < 5e-15
        assert np.max(abs(returned-np.ones((2, 2))/2)) < 3e-15
        trap.append(dict(stationary_rare_probability=p, escape_probability=eps,
            uniform_entry_bound=float(np.max(P[:, 0])),
            exact_full_gap=eps/(1-p), numerical_full_gap=gamma,
            exact_return_gap=1.))
    return product, trap


def continuum_scale_checks():
    rows = []
    m = 1.7
    for exponent in (2, 4, 6, 8, 10, 12):
        a = 10.**(-exponent)
        b = math.sqrt(a)
        g = -math.expm1(-a*m)
        lower = lower_gap(g, b)
        rate = -math.log1p(-lower)/a
        assert 0 < rate <= m+3e-12
        rows.append(dict(time_spacing=a, bad_entry_bound=b,
            assumed_return_mass=m, implied_physical_mass_lower=rate,
            old_additive_error_over_time=2*math.sqrt(b)/a))
    assert rows[-1]['implied_physical_mass_lower'] > m*(1-2e-6)
    assert rows[-1]['old_additive_error_over_time'] > 1e8
    return rows


def main():
    with threadpool_limits(limits=1):
        exact = exact_checks()
        matrices = weighted_kernel_checks()
        symmetry = symmetry_checks()
        product, trap = product_and_trap_checks()
        continuum = continuum_scale_checks()
    data = dict(status='PASS', exact_symbolic=exact,
        weighted_kernel_cases=matrices, symmetry_sector_cases=symmetry,
        product_comparison_cases=product, rare_trap_comparison_cases=trap,
        continuum_scale_comparison_cases=continuum,
        limitations=['No Wilson transfer eigenvalues or physical mass computed.',
            'The return-gap hypothesis at physical scale remains unproved.',
            'Finite comparison checks do not replace the analytical proof.',
            'No Lean changes or formal verification.'])
    path = ROOT/'tmp/ym-return-chain-diagnostic.json'
    path.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', output=str(path),
        counts={key:len(value) for key, value in data.items() if key.endswith('_cases')})))


if __name__ == '__main__':
    main()
