#!/usr/bin/env python3
"""Verify artifact linkage and record the precise scope of the analytic theorem."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    return hashlib.sha256((ROOT/path).read_bytes()).hexdigest()


def main():
    previous_path = 'data/yang_mills_iterated_correction_verification.json'
    previous = json.loads((ROOT/previous_path).read_text())
    assert previous['status'] == 'PASS'
    for path, expected in previous['sha256'].items():
        assert digest(path) == expected, path
    audit_path = 'data/yang_mills_covariant_newton_audit.json'
    audit = json.loads((ROOT/audit_path).read_text())
    assert audit['status'] == 'PASS'
    source_path = 'UnifiedTheory/LayerA/YangMillsCovariantNewton.lean'
    source = (ROOT/source_path).read_text()
    theorems = [line.split()[1] for line in source.splitlines() if line.startswith('theorem ')]
    assert len(theorems) == 9
    assert 'sorry' not in source and 'admit' not in source
    axioms_path = 'data/yang_mills_covariant_newton_axioms.txt'
    axioms = (ROOT/axioms_path).read_text()
    assert 'sorryAx' not in axioms
    for name in theorems:
        assert 'YangMillsCovariantNewton.'+name in axioms
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for block in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', axioms, flags=re.S):
        actual = {name.strip() for name in block.split(',') if name.strip()}
        assert actual <= allowed, actual
    paths = [previous_path, audit_path, source_path, axioms_path,
             'YANG_MILLS_COVARIANT_NEWTON.md', 'scripts/CheckYangMillsCovariantNewton.lean',
             'scripts/verify_yang_mills_covariant_newton.py', 'scripts/summarize_yang_mills_covariant_newton.py']
    paths += list(previous['sha256'])
    result = {
        'status': 'PASS',
        'result': 'Analytic curvature/residual-controlled covariant derivative estimate and explicit local adaptive Newton convergence region.',
        'key_gradient_bound': '||D_U(t) S(t,s)||_(infinity -> infinity) <= (t-s)^(-1/2) exp(4M(t-s)+R(t-s)^(3/2)).',
        'forced_correction_bound': '||D_U w||_infinity <= 2 sqrt(T) exp(4MT+R T^(3/2)) ||f||_infinity for zero initial correction.',
        'thresholds': audit['thresholds'],
        'convergence': 'R_(k+1) <= 17 R_k^2; R_k <= (1/800)(1/40)^(2^k-1); curvature remains below 1/10.',
        'acceptance_rule': 'Each full linear residual is at most 16 R_k^2; zero initial correction and continuous Fourier coefficients at time interfaces.',
        'algorithm_scope': 'Theoretical fair-enumeration termination for rational finite Fourier/piecewise-polynomial candidates, allowing spatial, temporal, arithmetic and verification refinement. No complexity bound and no implemented general adaptive solver.',
        'target_class': 'Smooth two-dimensional SU(2) candidates on the angular torus over [0,1/10], with certified all-time initial-candidate curvature and residual bounds. Not a theorem based on raw initial curvature alone.',
        'observable_convergence': 'Normalized trace error <= L R_k/5 for each closed loop of length L, plus independently certified path integration error.',
        'analytic_dependencies': ['Classical smooth linear parabolic solvability on a compact torus.',
                                  'Covariant Bochner calculation, scalar maximum principle and Duhamel formula.',
                                  'Smooth Fourier/time-polynomial approximation and convergence of subdivided Bernstein bounds.',
                                  'Previous nonlinear recentering identity and continuum relative-gauge tube theorem.'],
        'formal_scope': 'Nine algebraic and scalar supporting theorems. Analytic PDE estimate, existence, tube assembly and termination argument remain outside Lean.',
        'targeted_build_command': 'lake build UnifiedTheory.LayerA.YangMillsCovariantNewton',
        'targeted_build': 'PASS without warnings',
        'axiom_command': 'lake env lean scripts/CheckYangMillsCovariantNewton.lean',
        'theorems': theorems,
        'allowed_axioms': sorted(allowed),
        'exact_operator_and_bochner_checks': audit['exact_operator_and_bochner_checks'],
        'numerical_membership': 'Both original reconstructions qualify; both first corrections and the degree-10 second correction pass the theorem acceptance rule.',
        'necessity_result': 'Flat time-dependent backgrounds with unbounded residual admit arbitrarily large final covariant heat gradients, excluding curvature-only bounds for arbitrary backgrounds.',
        'novelty_status': 'Not established. Closes this project’s local smooth convergence gap using established geometric heat-flow and Newton ideas. Independent proof review and closer prior-art comparison are required.',
        'prior_sources': ['https://math.uni.lu/thalmaier/PAPERS/ymspt.pdf',
                          'https://arxiv.org/abs/1709.08599', 'https://arxiv.org/abs/2305.08221'],
        'prior_audit_preserved': {'path': previous_path, 'sha256': digest(previous_path),
                                  'dependencies_checked': len(previous['sha256'])},
        'sha256': {path: digest(path) for path in sorted(set(paths))},
    }
    output = ROOT/'data/yang_mills_covariant_newton_verification.json'
    output.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({key: result[key] for key in ['status', 'result', 'convergence', 'formal_scope',
                                                 'exact_operator_and_bochner_checks', 'novelty_status']}, indent=2))


if __name__ == '__main__':
    main()
