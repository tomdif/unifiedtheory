#!/usr/bin/env python3
"""Exact SU(2) loop-coefficient checks and true one-cycle Perron diagnostics.

The continuum four-dimensional spectrum is not computed or certified.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
from itertools import product
from pathlib import Path
import json
import numpy as np
import sympy as sp
from scipy.special import iv

ROOT = Path(__file__).resolve().parents[1]
R = sp.Rational


def mul(a, b):
    w, x, y, z = a
    v, r, s, t = b
    return (w*v-x*r-y*s-z*t, w*r+x*v+y*t-z*s,
            w*s-x*t+y*v+z*r, w*t+x*s-y*r+z*v)


def inv(a):
    return (a[0], -a[1], -a[2], -a[3])


def word(edges):
    out = (1, 0, 0, 0)
    for q in edges:
        out = mul(out, q)
    return out


def exact_loop_case(u, v):
    basis = [tuple(int(k == j) for k in range(4)) for j in range(4)]
    cubature = basis+[tuple(-x for x in q) for q in basis]
    for q in u+v:
        assert sum(x*x for x in q) == 1
    assert sum((sp.Matrix(q)*sp.Matrix(q).T for q in cubature),
               sp.zeros(4)) / 8 == sp.eye(4)/4
    mats = []
    for ue, ve in zip(u, v):
        mats.append(sp.Matrix(8, 8, lambda i, j:
            mul(mul(mul(inv(ue), cubature[i]), ve), inv(cubature[j]))[0]))
    integrated = sp.trace(mats[0]*mats[1]*mats[2]*mats[3])/8**4
    expected = (2*word(u)[0])*(2*word(v)[0])/256
    assert integrated == expected
    # A selected forest has a leaf with zero fundamental Haar average.
    assert all(a*sp.ones(8, 1) == sp.zeros(8, 1) for a in mats)
    assert all(sp.ones(1, 8)*a == sp.zeros(1, 8) for a in mats)
    return dict(kind='exact_nonabelian_original_fourcycle_gauge_integral',
                coefficient=str(integrated), expected=str(expected),
                each_vertex_degree_two_cubature_exact=True,
                forest_leaf_integrals_zero=True)


def cycles(n):
    verts = list(product(range(n), repeat=3))
    adjacent = {}
    for x in verts:
        neighbors = []
        for axis in range(3):
            for step in (-1, 1):
                y = list(x)
                y[axis] = (y[axis]+step) % n
                neighbors.append(tuple(y))
        adjacent[x] = set(neighbors)
    found = set()
    for a in verts:
        for b in adjacent[a]:
            for c in adjacent[b]-{a}:
                for d in (adjacent[c] & adjacent[a])-{b}:
                    walk = (a, b, c, d)
                    rotations = [walk[k:]+walk[:k] for k in range(4)]
                    reverse = tuple(reversed(walk))
                    rotations += [reverse[k:]+reverse[:k] for k in range(4)]
                    found.add(min(rotations))
    winding = [c for c in found if sum(len({x[j] for x in c}) > 1
                                      for j in range(3)) == 1]
    assert len(found) == 3*n**3+(3*n*n if n == 4 else 0)
    assert len(winding) == (3*n*n if n == 4 else 0)
    return dict(kind='exact_periodic_spatial_fourcycle_count', side=n,
                elementary_plaquettes=3*n**3, winding_cycles=len(winding),
                total_unoriented_simple_fourcycles=len(found))


def symbolic_perron_case():
    pi = sp.Matrix([[R(1, 10), R(1, 5), R(3, 10), R(2, 5)]])
    chi = sp.Matrix([[2, 0], [1, -1], [-1, R(1, 2)], [R(1, 2), 2]])
    A = chi*chi.T
    mu = pi*chi
    a = A*pi.T
    abar = (pi*a)[0]
    v = a-abar*sp.ones(4, 1)
    assert (pi*v)[0] == 0
    assert a == chi*mu.T
    assert abar == sum(x*x for x in mu)
    # At first order epsilon, the normalized positive integral equation is
    # (1+epsilon*abar)(1+epsilon*v)=1+epsilon*A1+O(epsilon^2).
    assert abar*sp.ones(4, 1)+v == a
    F = sp.Matrix([R(2, 3), -1, R(3, 4), R(1, 5)])
    response = 2*(pi.multiply_elementwise(F.T)*v)[0]
    covariance_sum = sum(mu[j]*((pi.multiply_elementwise(F.T)*chi[:, j])[0]
                         -(pi*F)[0]*mu[j]) for j in range(chi.cols))
    assert response == 2*covariance_sum
    return dict(kind='exact_weighted_Perron_and_complete_source_first_response',
                original_weight=[str(x) for x in pi],
                cycle_means=[str(x) for x in mu],
                eigenvalue_coefficient=str(abar),
                normalized_state_coefficient=[str(x) for x in v],
                source_response=str(response))


def actual_onecycle_cases(beta_s):
    # Gauge-invariant quotient of an original graph consisting of four
    # links in a cycle. Haar conjugacy measure is (2/pi)sin(theta)^2 dtheta.
    n = 72
    theta = np.pi*np.arange(1, n+1)/(n+1)
    weights = 2*np.sin(theta)**2/(n+1)
    characters = np.sin(np.outer(theta, np.arange(1, 18)))/np.sin(theta)[:, None]
    w = np.exp(beta_s*np.cos(theta)/2)
    pis = weights*w*w
    pis /= pis.sum()
    mean = pis@characters[:, 1]
    v = mean*(characters[:, 1]-mean)
    rows = []
    for b in (.08, .12, .18):
        multipliers = iv(np.arange(1, 18), b)/iv(1, b)
        C = (characters*multipliers**4)@characters.T
        q = np.sqrt(weights)*w
        K = q[:, None]*C*q[None, :]
        vals, vecs = np.linalg.eigh(K)
        h = vecs[:, -1]
        if h.sum() < 0:
            h = -h
        assert h.min() > 0
        true_pi = h*h
        eps = b**4/256
        relative = true_pi/pis
        error = np.max(np.abs(relative-1-2*eps*v))
        # Direct diagonalization comparison has the correct sixth-order
        # scale; it does not certify quadrature error or continuous spectra.
        assert error < .01*b**6+3e-13
        r = h/q
        r /= pis@r
        A = np.outer(characters[:, 1], characters[:, 1])
        actual_rho = np.max(np.abs(C-1-eps*A))
        delta = eps*np.max(np.abs(A))+actual_rho
        assert delta < .25
        assert np.max(np.abs(r-1-eps*v)) <= 4*actual_rho+20*delta**2+3e-13
        assert error <= 8*actual_rho+88*delta**2+3e-13
        rows.append(dict(kind='original_SU2_singlecycle_true_Perron_quadrature',
                         spatial_beta=beta_s, temporal_beta=b, nodes=n,
                         spin_labels_retained=17,
                         relative_vacuum_response_error=float(error),
                         error_divided_by_b6=float(error/b**6),
                         exact_positive_kernel_perturbation_inequality_passed=True,
                         continuous_spectrum_certified=False))
    return rows


def main():
    I = (sp.Integer(1), 0, 0, 0)
    x = (R(3, 5), R(4, 5), 0, 0)
    y = (R(5, 13), 0, R(12, 13), 0)
    z = (R(8, 17), 0, 0, R(15, 17))
    assert mul(x, y) != mul(y, x)
    checks = [exact_loop_case([I]*4, [I]*4),
              exact_loop_case([x, y, z, inv(x)], [y, z, x, inv(y)]),
              exact_loop_case([x, y, inv(x), inv(y)], [z, x, inv(z), inv(x)]),
              cycles(4), cycles(6), symbolic_perron_case()]
    for beta_s in (0., 1., 4.):
        checks.extend(actual_onecycle_cases(beta_s))
    result = dict(status='PASS', checks=checks, high_level_checks=len(checks),
                  exact_rational_SU2_loop_checks=3, exact_graph_checks=2,
                  exact_weighted_Perron_coefficient_checks=1,
                  numerical_original_onecycle_checks=9,
                  temporal_small_coupling_only=True,
                  four_dimensional_continuum_gap_proved=False)
    path = ROOT/'tmp/ym-temporal-loop-perron-response-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'checks'}, indent=2))


if __name__ == '__main__':
    main()
