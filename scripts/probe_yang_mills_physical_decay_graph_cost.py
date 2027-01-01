#!/usr/bin/env python3
"""Primary-source and exact graph-cost checks; no simulated YM spectrum."""
from pathlib import Path
import hashlib
import json
import subprocess
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT/'tmp/ym-20261028-upstream'
REV = '55ba9fc36293b3f4d52c6b1f813169a0be76ee98'
PREFIX = 'submissions/openai-20261028/submission/YM/'


def run():
    checks = []
    def record(name, **kw):
        checks.append(dict(name=name, status='PASS', **kw))

    required = {
        'Distribution/Tests.lean': ['def q : ℝ := 2 * Real.pi', 'def pref', 'Module.finrank'],
        'EveryPhase/Polynomials.lean': ['def reverseP', 'theorem star_operator', 'def boundedWord',
                                      'HasCompactSupport', 'refine ⟨4*r+1'],
        'EveryPhase/Average.lean': ['def pulse', 'lemma pulse_positive', 'lemma pulse_lower',
                                  'lemma two_average'],
        'EveryPhase/Light.lean': ['def fee', '(2^3 * volume.real', 'theorem annulus',
                                'theorem dyadic', '(2*M)*u^2', 'light_bound', 'reverseP'],
        'EveryPhase/Decay.lean': ['theorem inverse_square', 'light_bound L w h', 'D*Real.Gamma 3'],
    }
    hashes = {}
    for rel, tokens in required.items():
        gitrel = PREFIX+rel
        data = (UPSTREAM/gitrel).read_bytes()
        pinned = subprocess.check_output(['git', '-C', str(UPSTREAM), 'show', REV+':'+gitrel])
        assert data == pinned
        text = data.decode()
        assert all(token in text for token in tokens)
        hashes[gitrel] = hashlib.sha256(data).hexdigest()
    record('five_primary_files_match_pinned_revision', revision=REV, sha256=hashes,
           scope='Source dataflow audit; not a Lean replay')

    r, T, E, t, B = sp.symbols('r T E t B', positive=True)
    V1 = 4*sp.pi/3
    annulus = sp.simplify((V1*r**3)*8*V1*(2*sp.pi)/(2*sp.pi)**3)
    assert annulus == sp.Rational(32, 9)*r**3
    assert 2*annulus == sp.Rational(64, 9)*r**3
    record('exact_original_annulus_and_dyadic_constants', annulus='32 R^3/9', low_band='64 R^3/9')

    rescaled = sp.simplify(sp.Rational(64, 9)*(4*r/T+1)**3*T**2)
    assert rescaled == sp.Rational(64, 9)*(4*r+T)**3/T
    derivative = sp.factor(sp.diff((4*r+T)**3/T, T))
    assert sp.simplify(derivative-2*(4*r+T)**2*(T-2*r)/T**2) == 0
    assert sp.simplify(rescaled.subs(T, 2*r)) == 768*r**2
    c = sp.symbols('c', positive=True)
    assert sp.simplify((768*(c*r)**2)*(E/c)**2-768*r**2*E**2) == 0
    record('normalized_time_test_rescaling_and_optimum', duration='2r', optimized_coefficient='768 r^2',
           dilation_symmetry_of_theory_assumed=False)

    integral = sp.integrate(E**2*sp.exp(-t*E), (E, 0, sp.oo))
    assert integral == 2/t**3
    assert 768*2 == 1536
    assert sp.simplify(768*r**2*(1/(2*r))**2) == 192
    record('global_tail_extension_and_layer_cake', heat_coefficient='1536 r^2/t^2',
           threshold_tail_factor=192)

    delta, norm, reverse = sp.symbols('delta norm reverse', real=True)
    bound = (1-delta)**2/(768*r**2*E**2)-(1+delta)**2
    assert sp.simplify(768*r**2*E**2*((1+delta)**2+bound)-(1-delta)**2) == 0
    m = 1/(16*sp.sqrt(3)*r*sp.sqrt(1+B**2))
    assert sp.simplify(768*r**2*(1+B**2)*m**2) == 1
    # m is strictly below 1/(2r): denominator squared >=768 r^2>4r^2.
    assert sp.simplify((1/m)**2-4*r**2-4*r**2*(192*B**2+191)) == 0
    record('low_band_approximation_cost_and_conditional_gap_constant',
           mass='1/(16 sqrt(3) r sqrt(1+B^2))', uniform_B_proved=False)

    # Check the anti-linear word-reversal coefficient convention directly.
    I = sp.I
    V = sp.Matrix([[1, I, 2], [2-I, 3, -I], [I, 1+I, 1], [0, 2, 1-I]])
    W = sp.Matrix([[2, 1+I, -I], [I, 2-I, 1], [1, 0, 3+I], [1-I, 2, I]])
    coeff = sp.Matrix([1+I, 2-I, -1+2*I])
    G, K = V.conjugate().T*V, W.conjugate().T*W
    psi, chi = V*coeff, W*coeff.conjugate()
    assert sp.simplify((psi.conjugate().T*psi)[0]-(coeff.conjugate().T*G*coeff)[0]) == 0
    assert sp.simplify((chi.conjugate().T*chi)[0]-(coeff.conjugate().T*K.T*coeff)[0]) == 0
    record('actual_adjoint_coefficient_gram_transpose', dimension=3,
           scope='Exact complex algebra; vectors not claimed to be a YM realization')

    C = sp.Matrix([[1, I, 0], [0, 2, 1-I], [I, 0, 1]])
    assert C.det() != 0
    Gnew = C.conjugate().T*G*C
    Knew = C.T*K*C.conjugate()
    assert sp.simplify(Knew.T-C.conjugate().T*K.T*C) == sp.zeros(3)
    newcoeff = C.inv()*coeff
    oldratio = (coeff.conjugate().T*K.T*coeff)[0]/(coeff.conjugate().T*G*coeff)[0]
    newratio = (newcoeff.conjugate().T*Knew.T*newcoeff)[0]/(newcoeff.conjugate().T*Gnew*newcoeff)[0]
    assert sp.simplify(oldratio-newratio) == 0
    scalar = 2+3*I
    scaledpsi, scaledchi = scalar*psi, sp.conjugate(scalar)*chi
    scaledratio = (scaledchi.conjugate().T*scaledchi)[0]/(scaledpsi.conjugate().T*scaledpsi)[0]
    assert sp.simplify(scaledratio-oldratio) == 0
    record('coefficient_basis_and_source_amplitude_invariance', scalar='2+3i')

    ratios = []
    for rho in [sp.Rational(1,2), sp.Rational(99,100), sp.Rational(9999,10000)]:
        H = sp.Matrix([[1, I*rho], [-I*rho, 1]])
        assert H.det() > 0
        cc = sp.Matrix([1,I])
        normal = (cc.conjugate().T*H*cc)[0]
        backward = (cc.conjugate().T*H.T*cc)[0]
        assert normal == 2*(1-rho) and backward == 2*(1+rho)
        assert backward/normal == (1+rho)/(1-rho)
        ratios.append(str(backward/normal))
    record('individual_selfadjoint_cost_does_not_control_complex_span', squared_ratios=ratios,
           scope='Gram identity only; no invented field-theory counterexample')

    old = ROOT/'tmp/ym-swarm-bridge-observer-verification.json'
    prior = json.loads(old.read_text())
    assert len(prior['sha256']) == 23
    assert all(hashlib.sha256((ROOT/p).read_bytes()).hexdigest() == h for p,h in prior['sha256'].items())
    result = dict(status='PASS', high_level_checks=len(checks), checks=checks,
                  prior23_hashes_unchanged=True, uniform_observed_adjoint_cost_proved=False,
                  actual_observed_physical_decay_proved=False, continuum_mass_gap_proved=False,
                  new_Lean_replay=False)
    out = ROOT/'tmp/ym-physical-decay-graph-cost-diagnostic.json'
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=len(checks), output=str(out))))


if __name__ == '__main__':
    run()
