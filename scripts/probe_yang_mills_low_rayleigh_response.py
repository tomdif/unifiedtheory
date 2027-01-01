#!/usr/bin/env python3
"""Exact Haar tests for coupling response of nearly minimal GI observables.

The example concerns auxiliary lattice dynamics at beta=0. It neither
constructs gapless Yang--Mills states nor controls the physical heat flow.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
import math

from probe_yang_mills_covariant_noise import geometry


def add(p, q):
    out = dict(p)
    for key, value in q.items():
        out[key] = out.get(key, Q(0)) + value
    return {key: value for key, value in out.items() if value}


def scale(c, p):
    return {key: c*value for key, value in p.items() if c*value}


def mul(p, q):
    out = {}
    for a, c in p.items():
        for b, d in q.items():
            key = tuple(x+y for x, y in zip(a, b))
            out[key] = out.get(key, Q(0)) + c*d
    return {key: value for key, value in out.items() if value}


def derivative(p, i):
    out = {}
    for a, c in p.items():
        if a[i]:
            key = list(a)
            key[i] -= 1
            out[tuple(key)] = c*a[i]
    return out


def expectation(p):
    # X=2 Re U, U Haar SU(2): odd moments zero; E X^(2k)=Catalan(k).
    total = Q(0)
    for powers, coefficient in p.items():
        if any(n % 2 for n in powers):
            continue
        total += coefficient * math.prod(
            math.comb(n, n//2)//(n//2+1) for n in powers)
    return total


def gamma(p, q, variables):
    zero = (0,)*len(variables)
    out = {}
    for i, x in enumerate(variables):
        radial_metric = add({zero: Q(16)}, scale(Q(-4), mul(x, x)))
        out = add(out, mul(radial_metric,
                           mul(derivative(p, i), derivative(q, i))))
    return out


def exact_polynomial_checks():
    rows = []
    for m in range(2, 9):
        x = []
        for i in range(m):
            powers = [0]*m
            powers[i] = 1
            x.append({tuple(powers): Q(1)})
        first, second = {}, {}
        for variable in x:
            first = add(first, variable)
        for i, j in combinations(range(m), 2):
            second = add(second, mul(x[i], x[j]))
        v = scale(Q(1, 2), first)
        pairs = math.comb(m, 2)
        assert expectation(mul(first, first)) == m
        assert expectation(mul(second, second)) == pairs
        assert expectation(mul(first, second)) == 0
        assert expectation(mul(v, mul(first, second))) == pairs
        assert expectation(gamma(first, first, x)) == 12*m
        assert expectation(gamma(second, second, x)) == 24*pairs
        assert expectation(mul(v, gamma(first, second, x))) == 12*pairs
        for delta in (Q(1, 2), Q(1, 7)):
            f = add(first, scale(delta, second))
            f2 = mul(f, f)
            grad2 = gamma(f, f, x)
            variance = expectation(f2)
            energy = expectation(grad2)
            variance_prime = expectation(mul(v, f2))
            energy_prime = expectation(mul(v, grad2))
            slope = energy_prime/energy - variance_prime/variance
            expected = -2*delta**3*pairs**2 / (
                (m+2*delta**2*pairs)*(m+delta**2*pairs))
            assert slope == expected < 0
            assert energy == 12*m + 24*delta**2*pairs
            assert variance == m + delta**2*pairs
            rows.append({'m': m, 'delta': str(delta),
                         'rayleigh': str(energy/variance),
                         'log_rayleigh_derivative': str(slope)})
    return rows


def incidence_checks():
    rows = []
    for side in (6, 9):
        sites, _, faces, _ = geometry(side)
        selected = {6*j for j, x in enumerate(sites)
                    if all(t % 3 == 0 for t in x)}
        edges = {int(e) for p in selected for e in faces[p]}
        assert len(selected) == (side//3)**4
        assert len(edges) == 4*len(selected)
        # Every action term outside the selection has an independent Haar
        # edge not occurring in any selected observable. Its expectation
        # against any polynomial in selected traces is therefore zero.
        overlaps = [sum(int(e) in edges for e in f)
                    for p, f in enumerate(faces) if p not in selected]
        assert max(overlaps) == 1
        rows.append({'side': side, 'selected_plaquettes': len(selected),
                     'external_action_terms': len(overlaps),
                     'max_external_edge_overlap': max(overlaps)})
    return rows


def asymptotic_checks():
    rows = []
    for k in (2, 4, 8, 16, 32, 64):
        eps = Q(1, k)
        m = k**8
        rayleigh = 12*(1+2*eps**2)/(1+eps**2)
        residual = 12*eps/(1+eps**2)
        slope_squared = 2*eps**6*(m-1)/(
            (1+eps**2)**2*(1+2*eps**2)**2)
        # The slope is negative, and its magnitude grows linearly in k.
        assert Q(1, 2)*k*k < slope_squared < 2*k*k
        assert 12 < rayleigh < 12+12*eps**2
        assert residual < 12*eps
        rows.append({'k': k, 'lattice_side': 3*k*k,
                     'rayleigh': float(rayleigh),
                     'normalized_residual': float(residual),
                     'log_rayleigh_derivative': -math.sqrt(float(slope_squared))})
    return rows


def main():
    polynomial_rows = exact_polynomial_checks()
    incidence = incidence_checks()
    asymptotic = asymptotic_checks()
    print(json.dumps({'status': 'passed',
                      'exact_polynomial_cases': len(polynomial_rows),
                      'incidence_checks': incidence,
                      'asymptotic_checks': asymptotic,
                      'physical_gap_proved': False,
                      'exact_gap_derivative_bounded': False,
                      'lean_verified': False}, indent=2))


if __name__ == '__main__':
    main()
