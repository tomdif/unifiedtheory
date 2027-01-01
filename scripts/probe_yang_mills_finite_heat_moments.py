#!/usr/bin/env python3
"""Exact finite heat data shared by gapped and gapless spectral models.

These are abstract positive spectral measures, not Yang--Mills measures.
See tmp/ym-next-finite-heat-moments-audit.txt for the all-degree proof,
positivity certificate, and scope limits. All checks below are rational.
"""
import json

import sympy as s


def build(degree):
    r = s.Rational(1, 2)

    def base(k):
        return r**k/(k+1)

    def tail(k):
        return s.Rational(2, (k+1)*(k+2))

    gram = s.Matrix(degree+1, degree+1, lambda i, j: base(i+j))
    coefficients = gram.inv()*s.Matrix([tail(i) for i in range(degree+1)])
    cap = sum(abs(coefficients[j])*r**j for j in range(degree+1))
    assert cap >= 1
    epsilon = 1/(2*cap)
    assert 0 < epsilon <= s.Rational(1, 2)

    def modified(k):
        core_correction = sum(coefficients[j]*base(k+j)
                              for j in range(degree+1))
        return base(k)-epsilon*core_correction+epsilon*tail(k)

    assert modified(0) == 1
    assert all(modified(k) == base(k) for k in range(degree+1))
    # On [0,r], |q(x)| <= sum_j |c_j| r^j = cap. Hence the
    # core density 1-epsilon*q lies in [1/2,3/2] everywhere.
    assert epsilon*cap == s.Rational(1, 2)

    tested_degree = (degree-1)//2
    size = tested_degree+1
    localizing = s.Matrix(size, size,
                         lambda i, j: r*modified(i+j)-modified(i+j+1))
    determinants = [localizing[:k, :k].det() for k in range(1, size+1)]
    assert all(det > 0 for det in determinants)

    witness = None
    for d in range(tested_degree+1, 201):
        violation = modified(2*d+1)-r*modified(2*d)
        if violation > 0:
            witness = d
            break
    assert witness is not None
    result = {
        "matched_moments": f"0 through {degree}",
        "tail_weight_exact": str(epsilon),
        "certified_core_density_lower": "1/2",
        "largest_checked_polynomial_degree": tested_degree,
        "localizing_matrix_positive_definite": True,
        "higher_monomial_witness_degree": witness,
        "higher_moment_ratio_exact": str(modified(2*witness+1)/modified(2*witness)),
        "ratio_exceeds_claimed_support_endpoint": "1/2",
    }
    if degree == 3:
        result["q_coefficients_in_ascending_order"] = [str(c) for c in coefficients]
    return result


def main():
    print(json.dumps({
        "models": "positive abstract spectral measures, not Yang-Mills",
        "arithmetic": "exact rational",
        "cases": [build(n) for n in (1, 3, 7, 11)],
        "both_models_obey_inverse_square_constant": 2,
        "gapped_model_energy_threshold": "log(2)",
        "modified_model_energy_threshold": 0,
        "nonlinear_yang_mills_bound_proved": False,
        "lean_verified": False,
    }, indent=2))


if __name__ == '__main__':
    main()
