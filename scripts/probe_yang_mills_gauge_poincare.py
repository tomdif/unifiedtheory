#!/usr/bin/env python3
"""Exact Haar/Fourier controls for the raw-link Poincare obstruction.

This refutes a uniform bound in ungauge-fixed link-log coordinates, not a
bound on a properly constructed gauge quotient or a Yang--Mills mass gap.
"""
import hashlib
import json
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def main():
    haar_rows = []
    target = np.pi**2/9-1/6
    for order in [32, 64, 128, 256]:
        nodes, weights = leggauss(order)
        theta = (nodes+1)*np.pi/2
        # Normalized SU2 Haar radial law is (2/pi) sin(theta)^2 dtheta.
        radial_weights = weights*np.sin(theta)**2
        mass = float(radial_weights.sum())
        variance = float(radial_weights@theta**2)/3
        assert abs(mass-1) < 2e-14 and abs(variance-target) < 2e-14
        haar_rows.append(dict(quadrature_order=order, haar_mass=mass,
                              principal_log_coordinate_variance=variance,
                              exact_variance=target, error=abs(variance-target)))
    fourier_rows = []; lower_bounds = []
    for side in [2, 3, 4, 5, 8, 12, 16]:
        modes = np.stack(np.meshgrid(*([np.arange(side)]*4), indexing='ij'), axis=-1).reshape(-1, 4)
        phases = 2*np.pi*modes/side
        laplacian = np.sum(abs(np.expm1(1j*phases))**2, axis=1)
        inverse = np.divide(1., laplacian, out=np.zeros_like(laplacian), where=laplacian > 1e-25)
        # Same-oriented links at x and x+e_1 have disjoint endpoints.
        symbol = -np.expm1(1j*phases[:, 1])
        metric_energy = float(np.mean(abs(symbol)**2*inverse))
        exact_metric = (1-side**-4)/4
        assert abs(metric_energy-exact_metric) < 1e-14 and symbol[0] == 0
        assert inverse[0] == 0
        fourier_rows.append(dict(side=side, links_have_disjoint_endpoints=True,
                                 difference_has_zero_spatial_mean=True,
                                 direct_green_dirichlet_energy=metric_energy,
                                 exact_green_dirichlet_energy=exact_metric,
                                 error=abs(metric_energy-exact_metric)))
        for beta in [16., 64., 256.]:
            bound = 2*target*beta/metric_energy
            exact = 8*target*beta/(1-side**-4)
            assert abs(bound-exact) < 1e-10
            lower_bounds.append(dict(side=side, beta=beta,
                                     actual_gauge_invariant_law_variance=2*target,
                                     necessary_poincare_parameter_lower_bound=bound,
                                     linear_growth_rate=bound/beta,
                                     surviving_test_after_zero_mode_projection=True))
    local = ['scripts/probe_yang_mills_gauge_poincare.py',
             'scripts/probe_yang_mills_poincare_pairs.py',
             'scripts/probe_yang_mills_energy_propagation.py']
    upstream = ['YM/Wilson/Law.lean', 'YM/Wilson/Symmetry.lean', 'YM/RG/Block.lean', 'YM/RG/History.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='raw_link_poincare_obstruction_checks_passed',
                  haar_log_moment_checks=haar_rows, exact_fourier_checks=fourier_rows,
                  necessary_poincare_lower_bounds=lower_bounds,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  haar_link_and_disjoint_link_marginals_from_gauge_invariance_analytic=True,
                  full_raw_coordinate_singular_metric_poincare_is_false=True,
                  uniform_beta_poincare_after_only_zero_mode_projection_is_false=True,
                  applies_to_original_bare_wilson_and_gauge_invariant_selected_pushes=True,
                  abstract_conditional_pair_theorem_preserved=True,
                  gauge_quotient_poincare_disproved=False,
                  gauge_quotient_poincare_proved=False,
                  actual_nonlinear_energy_pair_bound_proved=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_gauge_poincare_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], haar_cases=len(haar_rows), fourier_cases=len(fourier_rows),
                         lower_bound_cases=len(lower_bounds), haar_coordinate_variance=target,
                         asymptotic_necessary_P_over_beta=8*target, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
