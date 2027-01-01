#!/usr/bin/env python3
"""Exact finite-positive-transfer audit; no Yang--Mills spectral claim."""
from itertools import product
from pathlib import Path
import json
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]


def run():
    checks = []
    def record(name, **details):
        checks.append(dict(name=name, pass_check=True, **details))

    e = sp.Matrix([1, 1, 1])
    u = sp.Matrix([1, -1, 0])
    v = sp.Matrix([1, 1, -2])
    P0, Pu, Pv = e*e.T/3, u*u.T/2, v*v.T/6
    R = u*v.T
    assert P0+Pu+Pv == sp.eye(3)
    for P, Q in product([P0, Pu, Pv], repeat=2):
        assert P*Q == (P if P == Q else sp.zeros(3))
    record('exact_orthogonal_projection_resolution')

    for den in [8, 64, 1024]:
        q = sp.Rational(1, den)
        T = P0+q*Pu/2+q*Pv
        D = q*(sp.eye(3)+P0)/4
        S = T-D
        assert T*e == e and T == T.T and S == S.T
        assert all(x > 0 for x in T) and all(x > 0 for x in S)
        assert all(x >= 0 for x in D)
        assert S == (1-q/2)*P0+q*Pu/4+3*q*Pv/4
        assert D == q*P0/2+q*Pu/4+q*Pv/4
        assert D*T.inv() == q*P0/2+Pu/2+Pv/4
        record('positive_dominated_transfer_'+str(den),
               absolute_error=str(q/2), relative_error='1/2',
               original_Perron_normalization_retained=True)

        c = 1/((q/2)*q**4)
        L = 6
        A = T*(c*R)*T**4
        Z = sp.trace(T**12)
        Aprime = S*(c*R)*T**4
        assert A == R and Aprime == R/2
        assert sp.trace((T**6).T*A) == 0
        norm = sp.trace(A.T*A)/Z
        error = sp.trace((A-Aprime).T*(A-Aprime))/Z
        assert norm == 12/Z and error == norm/4
        assert error > (q/2)**2*norm
        record('complete_source_relative_error_'+str(den),
               norm_squared=str(norm), error_fraction='1/4',
               false_absolute_bound_ratio=str(error/((q/2)**2*norm)))

        for k in [0, 1, 2, 3]:
            Ak = T**(1+k)*(c*R)*T**(4-k)
            Ask = S**(1+k)*(c*R)*T**(4-k)
            assert Ak == R/sp.Integer(2)**k
            assert Ask == Ak/sp.Integer(2)**(1+k)
            assert sp.trace(A.T*Ak)/Z == norm/sp.Integer(2)**k
            assert sp.trace((Ak-Ask).T*(Ak-Ask)) == (
                1-sp.Rational(1, 2)**(1+k))**2*sp.trace(Ak.T*Ak)
        record('safe_positive_frequency_and_buffers_'+str(den),
               safe_shifts=[0, 1, 2, 3], positive_frequency='log(2)',
               all_zero_frequency_components_absent=True)

        # A noncommuting B tests the actual relative inequality, not only R.
        B = sp.Matrix([[1, 2, -1], [3, 0, 2], [-2, 1, 4]])
        lhs = sp.trace((D*B).T*(D*B))
        rhs = sp.trace((T*B).T*(T*B))/4
        assert lhs <= rhs
        assert sp.trace((D*u).T*(D*u)) == sp.trace((T*u).T*(T*u))/4
        # Projecting to the vacuum avoids unbounded inverse; verify (8)
        # by its two squared component estimates without floating roots.
        App = S*T.inv()*P0*B
        low_error = P0*B-App
        assert sp.trace(low_error.T*low_error) <= (q/2)**2*sp.trace((P0*B).T*(P0*B))
        assert B-App == (sp.eye(3)-P0)*B+low_error
        record('relative_form_and_bounded_inverse_'+str(den),
               noncommuting_test=True, sharp_relative_constant='1/2')

        if den == 8:
            # Independently integrate the COMPLETE original six-slab half
            # path. This uses 3^7=2187 paths, including the endpoint sum.
            kernel = sp.zeros(3)
            count = 0
            F = sp.Matrix(3, 3, lambda i, j: c*R[i, j]/T[i, j])
            for x in product(range(3), repeat=L+1):
                weight = sp.prod(T[x[t], x[t+1]] for t in range(L))
                kernel[x[0], x[L]] += weight*F[x[1], x[2]]
                count += 1
            assert kernel == R and count == 2187
            nu = sp.Matrix(3, 3, lambda i, j: (T**6)[i, j]**2/Z)
            f = sp.Matrix(3, 3, lambda i, j: R[i, j]/(T**6)[i, j])
            assert sum(nu) == 1
            assert sum(nu[i, j]*f[i, j]**2 for i, j in product(range(3), repeat=2)) == norm
            record('independent_original_half_path_and_boundary_isometry',
                   enumerated_paths=count, common_original_normalizer=True)

    # Set inclusion (9), tested exactly with nontrivial positive/negative
    # differences and a genuine rank-mixed complete HS matrix.
    energies = [0, 2, 5, 9]
    AA = sp.Matrix([[1, 2, 0, 3], [4, -2, 1, 0], [1, 0, 3, -1], [2, 5, 1, 4]])
    for cutoff, omega in [(1, 2), (3, 2), (4, 4)]:
        left = sum(AA[i, j]**2 for i, j in product(range(4), repeat=2)
                   if energies[i] > cutoff+omega)
        right = sum(AA[i, j]**2 for i, j in product(range(4), repeat=2)
                    if energies[j] > cutoff)
        diff = sum(AA[i, j]**2 for i, j in product(range(4), repeat=2)
                   if energies[i]-energies[j] > omega)
        assert left <= right+diff
    record('exact_right_index_plus_difference_tail_inclusion', cases=3)

    result = dict(status='PASS', high_level_checks=len(checks), checks=checks,
                  previous_operator_norm_theorem_invalidated=False,
                  uniform_source_relative_implication_refuted=True,
                  actual_calibrated_YM_source_family_simulated=False,
                  continuum_mass_gap_proved=False, Lean_formalized=False)
    out = ROOT/'tmp/ym-source-relative-localization-diagnostic.json'
    out.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=len(checks), output=str(out))))


if __name__ == '__main__':
    run()
