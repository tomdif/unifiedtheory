#!/usr/bin/env python3
"""Check a joint Wilson remainder budget and the missing mixed-moment input.

The Wilson estimate is an analytic application of chessboard bounds, not a
numerical Wilson integral or Lean proof. The rotation example is an exact
countermodel to an inference from moment bounds, not a Yang--Mills field.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.special import logsumexp

from probe_yang_mills_chessboard_energy import LOWER, UPPER

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def budget(length, depth, cutoff=.25, tilt=.25):
    radius = (depth+3)*length
    spacing = 2*depth+9
    width, colors = length*spacing, 6*spacing**4
    a = 10*math.sqrt(8*radius)
    bond = 2*a+math.sqrt(length)
    k = max(2.5, 2/cutoff)
    link_constant = 4*k*bond*bond+4*a*math.sqrt(length)+2*length+4
    box_side = 2*radius+length
    tree = 3*box_side*4*box_side*(box_side+1)**3
    remainder_constant = link_constant*tree
    cap = 2+length**2
    source = tilt/colors
    kappa = (3*(math.log(UPPER)-1.5*math.log(1-2*tilt))
             +4*(1.5*math.log(24)-math.log(LOWER)))
    c0 = length**4*kappa/6
    log_constant = math.log(8)+2*math.log(remainder_constant)+c0-2*math.log(source)
    scaled_coefficient_ceiling = source/(2*cap*remainder_constant)
    assert math.isclose(width**4/colors, length**4/6)
    assert 2*radius+length < width
    checks = 0
    for residue in range(spacing):
        start = length*residue-radius
        for cell in range(2):
            root = length*residue+width*cell
            lo, hi = root-radius, root+radius+length
            cell_lo = start+width*cell
            assert cell_lo <= lo <= hi < cell_lo+width
            reflected = (width-1-(hi-cell_lo), width-1-(lo-cell_lo))
            assert 0 <= reflected[0] <= reflected[1] < width
            checks += 1
    minimum_period = 2*width*math.ceil((2*length**4)/(2*width))
    assert length**4/minimum_period <= .5
    return dict(block_length=length, rolls=depth, predictor_cutoff=cutoff,
                radius=radius, box_side=box_side, cell_width=width, face_colors=colors,
                original_link_remainder_constant=link_constant,
                tree_energy_constant=tree, curvature_remainder_constant=remainder_constant,
                remainder_cap=cap, source_coefficient=source,
                joint_source_log_prefactor_per_face=c0,
                log_remainder_mgf_constant=log_constant,
                scaled_exponent_coefficient_ceiling=scaled_coefficient_ceiling,
                compatible_period_with_beta_power_at_most_half=minimum_period,
                beta_power=length**4/minimum_period,
                one_dimensional_placement_checks=checks)


def dependent_subset_checks():
    """Exercise the product reduction on dependent finite probability laws.

    All subset source moments are computed; single-site tails are not used
    in their place. These artificial laws test the reduction only.
    """
    rng = np.random.default_rng(2026111336)
    records = []
    n, states = 6, 64
    masks = np.array(list(itertools.product([0, 1], repeat=n)), dtype=int)[1:]
    for case in range(8):
        probability = rng.uniform(.1, 1., states); probability /= probability.sum()
        common = rng.normal(size=(states, 2))
        mixing = rng.normal(size=(2, n))
        normalized_q = (common@mixing)**2/4
        source, eta, constant, cap = .2, .1, .3, 1.
        subset_logs = logsumexp(np.log(probability)[:, None]
                               +source*normalized_q@masks.T, axis=0)
        c0 = float(np.max(subset_logs/masks.sum(axis=1)))
        for beta in [2., 16., 128.]:
            q = normalized_q/beta
            remainder = np.minimum(cap, constant*q)
            sigma = source*beta/(4*cap*constant)
            assert sigma*cap*constant/beta+eta <= source
            observed = float(logsumexp(np.log(probability)+sigma*np.sum(remainder**2, axis=1)))
            log_excess_bound = math.log(2*sigma*constant**2/(beta**2*eta**2))+c0
            product_bound = n*float(np.logaddexp(0., log_excess_bound))
            exponential_bound = n*math.exp(log_excess_bound)
            assert observed <= product_bound+1e-12 <= exponential_bound+1e-12
            records.append(dict(case=case, beta=beta, coordinates=n, probability_states=states,
                                all_nonempty_subsets=len(masks), source_log_constant=c0,
                                actual_log_mgf=observed, product_log_bound=product_bound,
                                exponential_log_bound=exponential_bound,
                                actual_wilson_law=False))
    return records


def rotation_countermodel():
    """Exact low moments of the 24 proper signed permutation matrices.

    The analytic SO(3)-invariant example uses a Haar rotation of an oriented
    orthonormal frame. This finite ensemble checks the same low moments;
    the discrete ensemble itself is not claimed SO(3)-invariant.
    """
    rotations = []
    for permutation in itertools.permutations(range(3)):
        for signs in itertools.product([-1, 1], repeat=3):
            matrix = np.zeros((3, 3), dtype=int)
            for i, j in enumerate(permutation):
                matrix[j, i] = signs[i]
            if round(np.linalg.det(matrix)) == 1:
                rotations.append(matrix)
    rotations = np.array(rotations)
    assert len(rotations) == 24
    a, b, c = rotations[:, :, 2], rotations[:, :, 0], rotations[:, :, 1]
    assert np.array_equal(np.cross(b, c), a)
    for v in [a, b, c]:
        assert np.array_equal(v.sum(axis=0), np.zeros(3, dtype=int))
        assert np.array_equal(v.T@v, 8*np.eye(3, dtype=int))
    for v, w in [(a, b), (a, c), (b, c)]:
        assert np.array_equal(v.T@w, np.zeros((3, 3), dtype=int))
    third = np.einsum('na,nb,nc->abc', a, b, c)
    eye = np.eye(3, dtype=int)
    epsilon = np.array([[[int(np.dot(eye[i], np.cross(eye[j], eye[k])))
                         for k in range(3)] for j in range(3)] for i in range(3)])
    assert np.array_equal(third, 4*epsilon)
    rows = []
    for n in [2, 4, 16, 64, 256, 1024]:
        t = Fraction(1, n)
        leading, residual, mixed = t*t, t**4, t**3
        output = leading+2*mixed+residual
        needed_drop = Fraction(n*n)-1/output
        assert output == (t+t*t)**2
        assert needed_drop == Fraction(n*n*(2*n+1), (n+1)**2)
        if n >= 4:
            assert output > Fraction(1, n*n-1)
        rows.append(dict(beta=n*n, leading_second_moment=str(leading),
                         remainder_second_moment=str(residual),
                         mixed_moment=str(mixed), output_second_moment=str(output),
                         necessary_coupling_drop=str(needed_drop),
                         necessary_drop_over_sqrt_beta=float(needed_drop/n)))
    return dict(exact_rotations=24, first_moments_zero=True,
                individual_covariance='I/3', pairwise_cross_covariances_zero=True,
                third_tensor='epsilon_abc/6', pointwise_cross_product_equals_leading=True,
                haar_rotation_gives_SO3_invariant_analytic_example=True,
                discrete_ensemble_SO3_invariant=False, actual_yang_mills_law=False,
                cases=rows,
                exact_joint_remainder_mgf='exp(sigma*|S|/beta^2)',
                exact_joint_input_energy_mgf='exp(3*tau*|S|)',
                conclusion='Uniform joint remainder moments, common-color rotation symmetry, and pairwise covariance data do not imply an O(beta^-2) mixed moment.')


def main():
    paths = ['scripts/probe_yang_mills_wilson_joint_remainder.py',
             'scripts/probe_yang_mills_chessboard_energy.py',
             'scripts/probe_yang_mills_prediction_remainder.py',
             'external/yang_mills/PredictionLoopRemainder.lean']
    upstream = ['YM/RG/Patch.lean','YM/RG/Block.lean','YM/Cells/Chess.lean',
                'YM/Cells/Certificate.lean','YM/Cells/Interior.lean','YM/RG/History.lean']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='wilson_joint_remainder_reduction_checks_passed',
                  budgets=[budget(l,j) for l,j in [(3,4),(3,16),(7,4),(15,16)]],
                  dependent_subset_checks=dependent_subset_checks(),
                  mixed_moment_countermodel=rotation_countermodel(),
                  source_sha256={p:sha(ROOT/p) for p in paths},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  actual_wilson_all_branch_joint_remainder_argument_analytic=True,
                  new_argument_lean_verified=False,
                  evolved_law_bound_proved=False, common_gauge_linear_proxy_proved=False,
                  actual_predictor_mixed_moment_bound_proved=False, mass_gap_proved=False,
                  limitations=[
                      'The actual Wilson estimate follows analytically from the prior chessboard and finite-remainder arguments; the tests do not simulate that law.',
                      'The remainder uses a face-specific tree gauge, so the leading transported curvatures are not asserted to form one common-gauge field.',
                      'The exponent range and constants depend strongly on geometry and predictor cutoff.',
                      'The rotation countermodel is not a Yang--Mills field or counterexample to a mass gap.',
                      'A summable marginal remainder cost at fixed source does not control mixed moments or allow iteration under unknown evolved laws.'])
    (ROOT/'data/yang_mills_wilson_joint_remainder_diagnostic.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], subset_cases=len(report['dependent_subset_checks']),
                          exact_rotations=report['mixed_moment_countermodel']['exact_rotations'],
                          log_mgf_constants=[r['log_remainder_mgf_constant'] for r in report['budgets']],
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
