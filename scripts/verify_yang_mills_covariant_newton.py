#!/usr/bin/env python3
"""Exact operator checks, a priori constants, and benchmark membership.

No PDE or search-termination proof is executed here. Those analytic arguments
are in YANG_MILLS_COVARIANT_NEWTON.md. This file checks their finite algebra,
rational/exponential majorants, and connections to the preserved input audits.
"""
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import random
import yang_mills_fourier_2d as a
from yang_mills_integer_convolution import install

ROOT = Path(__file__).resolve().parents[1]


def vector_dt(v):
    return [a.dt(p, F(1)) for p in v]


def polynomial_time_pair(pair, coefficients):
    return [[a.add(*(a.shift_time(a.scale(p, c), j) for j, c in enumerate(coefficients)))
             for p in vector] for vector in pair]


def operator_checks():
    install()
    raw = json.loads((ROOT/'data/yang_mills_linear_correction_candidates.json').read_text())
    initial = a.read_node(raw['initial'])
    u = polynomial_time_pair(initial, [F(1), F(1, 7), F(-1, 13)])
    psi = polynomial_time_pair(initial, [F(1, 11), F(-1, 17)])[1]
    v = polynomial_time_pair(initial, [F(1, 3), F(1, 5), F(1, 19)])[0]
    curvature, gradient = a.geometry(u)
    residual = a.pair_add([vector_dt(vec) for vec in u], a.pair_scale(gradient, -1),
                          a.pair_scale([a.covariant(u, psi, k) for k in range(2)], -1))
    def operator(vector):
        return a.vadd(vector_dt(vector), a.bracket(psi, vector),
                      a.vscale(a.vadd(*(a.covariant(u, a.covariant(u, vector, k), k)
                                       for k in range(2))), -1))
    checks = 0
    for k in range(2):
        direct = a.vadd(operator(a.covariant(u, v, k)), a.vscale(a.covariant(u, operator(v), k), -1))
        fk = curvature if k == 0 else a.vscale(curvature, -1)
        curvature_term = a.vscale(a.bracket(fk, a.covariant(u, v, 1-k)), 2)
        defect_term = a.bracket(residual[k], v)
        assert direct == a.vadd(defect_term, curvature_term)
        assert direct != curvature_term
        checks += 2
    return checks


def bochner_checks():
    rng = random.Random(20261109)
    def vec():
        return [F(rng.randrange(-9, 10), rng.randrange(1, 10)) for _ in range(3)]
    def dot(u, v):
        return sum(x*y for x, y in zip(u, v))
    def bracket(u, v):
        return [2*(u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3]) for i in range(3)]
    for _ in range(100):
        curvature, r1, r2 = vec(), vec(), vec()
        sections = [vec(), vec()]
        gradients = [[vec(), vec()], [vec(), vec()]]  # spatial index, section index
        z = sum(dot(v, v) for v in sections)
        y = sum(dot(v, v) for row in gradients for v in row)
        cross_curvature = 8*sum(dot(gradients[0][i], bracket(curvature, gradients[1][i])) for i in range(2))
        cross_residual = 2*sum(dot(gradients[k][i], bracket([r1, r2][k], sections[i]))
                               for k in range(2) for i in range(2))
        assert cross_curvature**2 <= 64*dot(curvature, curvature)*y**2
        assert cross_residual**2 <= 16*(dot(r1, r1)+dot(r2, r2))*y*z
    return 200


def main():
    check_count = operator_checks()+bochner_checks()
    duration, mbar, epsilon, eta = F(1, 10), F(1, 10), F(1, 800), F(16)
    m0, aa, bb, q = F(49, 500), F(11, 100), F(7, 10), F(1, 40)
    root_upper = F(317, 1000)
    assert root_upper**2 >= duration
    alpha_upper = duration*a.exp_upper(4*mbar*duration)*(1+eta*epsilon)
    beta_upper = 2*root_upper*a.exp_upper(4*mbar*duration+epsilon*duration*root_upper)*(1+eta*epsilon)
    assert alpha_upper < aa and beta_upper < bb
    c = eta+6*aa*bb+4*aa**3*epsilon
    assert c < 17 and 17*epsilon < q
    curvature_cap = m0+F(3, 2)*bb*epsilon/(1-q)+aa**2*epsilon**2/(1-q**2)
    assert F(3, 2)**2 > 2 and curvature_cap < mbar
    assert a.tube_slack(F(0), duration, mbar, epsilon, epsilon/5) > 0
    # The necessity example is flat but has large time residual. Its final
    # covariant gradient is 2N exp(-4N^2/(2N^4+1)) >= N, for N >= 2.
    counterexamples = []
    for n in (2, 4, 16, 64):
        exponent = F(4*n*n, 2*n**4+1)
        assert exponent <= F(1, 2)
        gradient_lower = 2*n*(1-exponent)  # exp(-x) >= 1-x
        assert gradient_lower >= n
        counterexamples.append({'N': n, 'curvature': '0', 'residual': str(n**5),
                                'final_covariant_gradient_lower': str(gradient_lower)})
    old_audit = json.loads((ROOT/'data/yang_mills_linear_correction_audit.json').read_text())
    assert old_audit['status'] == 'PASS'
    candidate_path = ROOT/'data/yang_mills_linear_correction_candidates.json'
    assert old_audit['candidate_sha256'] == hashlib.sha256(candidate_path.read_bytes()).hexdigest()
    membership = []
    for certificate in old_audit['certificates']:
        assert F(certificate['duration']) == duration
        assert F(certificate['initial_error']['rational']) == 0
        curvature = F(certificate['M']['rational'])
        residual = F(certificate['R']['rational'])
        defect = F(certificate['S']['rational'])
        assert curvature <= m0 and residual <= epsilon
        assert defect <= eta*residual**2
        membership.append({'time_blocks': certificate['time_segments'],
                           'initial_curvature_upper': str(curvature), 'initial_residual_upper': str(residual),
                           'first_linear_solve_meets_acceptance_rule': True,
                           'automatic_correction_norm_upper': str(aa*residual),
                           'automatic_covariant_derivative_upper': str(bb*residual)})
    spectral = json.loads((ROOT/'data/yang_mills_spectral_second_audit.json').read_text())
    assert spectral['status'] == 'PASS'
    r1 = F(spectral['certificates'][0]['R']['rational'])
    s2 = F(spectral['S2']['rational'])
    assert s2 <= eta*r1**2
    assert F(spectral['W_all_time']['rational']) <= aa*r1
    assert F(spectral['D_U_w_all_time']['rational']) <= bb*r1
    bounds = []
    for k in range(6):
        residual_bound = epsilon*q**(2**k-1)
        bounds.append({'corrections': k, 'residual_upper': str(residual_bound),
                       'scientific_display': format(float(residual_bound), '.9e'),
                       'unit_rectangle_trace_error_upper_before_path_quadrature': str(F(4, 5)*residual_bound)})
    output = {'status': 'PASS', 'scope': 'Exact checks supporting the analytic covariance-aware Newton theorem; no full formal PDE proof or efficient automatic solver claimed.',
              'exact_operator_and_bochner_checks': check_count,
              'thresholds': {'T': str(duration), 'M_initial': str(m0), 'R_initial': str(epsilon),
                             'M_cap': str(mbar), 'linear_residual_acceptance_constant': str(eta),
                             'Z_over_R': str(aa), 'D_over_R': str(bb), 'quadratic_constant': '17',
                             'geometric_ratio': str(q)},
              'verified_majorants': {'alpha_upper': a.bound_record(alpha_upper),
                                     'beta_upper': a.bound_record(beta_upper),
                                     'C_upper': a.bound_record(c),
                                     'all_iteration_curvature_upper': a.bound_record(curvature_cap)},
              'flat_counterexamples_to_omitting_background_residual': counterexamples,
              'existing_benchmark_membership': membership,
              'existing_second_correction_meets_acceptance_rule': True,
              'worst_case_bounds': bounds}
    (ROOT/'data/yang_mills_covariant_newton_audit.json').write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps({key: output[key] for key in ['status', 'exact_operator_and_bochner_checks', 'thresholds',
                                                  'worst_case_bounds']}, indent=2))


if __name__ == '__main__':
    main()
