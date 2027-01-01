#!/usr/bin/env python3
"""Check a certified automatic-control candidate on actual axial line tags.

We evaluate one finite-reference candidate, giving an upper bound on the
automatic minimum. We do not replace the original tag or input laws, and
make no uniform moment or mass-gap claim. A small case independently
evaluates the actual paths and all positive-weight connector samples.
"""
from __future__ import annotations

import hashlib
import importlib.util
import itertools
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
AXIS_SCRIPT = ROOT/'scripts/probe_yang_mills_axis_frame.py'
SPEC = importlib.util.spec_from_file_location('axis_diagnostic', AXIS_SCRIPT)
AXIS = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(AXIS)


def direct_route_check(length, depth, roots, expected_means, expected_masses):
    radius, theta = (depth+3)*length, math.pi/((depth+3)*length)
    p = AXIS.roll_probability(length, depth)
    origins = [(0, 0, 0, 0), (length, 0, 0, 0),
               (length, length, 0, 0), (0, length, 0, 0)]
    bonds = [(0, 1, 0), (1, 2, 1), (3, 2, 0), (0, 3, 1)]

    def raw_route(origin, root0, x):
        at = AXIS.shift(origin, 0, root0)
        target = tuple(a+b for a, b in zip(origin, x))
        value = 0.
        for i in (1, 2, 3, 0):
            direction = 1 if target[i] >= at[i] else -1
            while at[i] != target[i]:
                if direction == 1:
                    value += AXIS.phase(at, i, theta)
                    at = AXIS.shift(at, i)
                else:
                    at = AXIS.shift(at, i, -1)
                    value -= AXIS.phase(at, i, theta)
        return value

    centers = [raw_route(o, root, (0, 0, 0, 0)) for o, root in zip(origins, roots)]

    def connector_phases(x):
        frames = [raw_route(o, root, x)-c for o, root, c in zip(origins, roots, centers)]
        values = []
        for source, target, direction in bonds:
            global_x = tuple(a+b for a, b in zip(origins[source], x))
            segment = sum(AXIS.phase(AXIS.shift(global_x, direction, k), direction, theta)
                          for k in range(length))
            values.append(frames[source]+segment-frames[target])
        return np.asarray(values)

    # This sample misses the physical axis in every endpoint patch.
    reference = connector_phases((0, 0, 1, 0))
    assert abs(np.exp(1j*(reference[0]+reference[1]-reference[2]-reference[3]))-1) < 1e-12
    means, masses = np.zeros(4, dtype=complex), np.zeros(4)
    half = depth*(length//2)
    for x in itertools.product(range(-half, half+1), repeat=4):
        weight = math.prod(float(p[n % len(p)]) for n in x)
        difference = connector_phases(x)-reference
        means += weight*np.exp(1j*difference)
        masses += weight*(AXIS.chord(difference) > 1e-10)
    np.testing.assert_allclose(means, expected_means, atol=3e-13)
    np.testing.assert_allclose(masses, expected_masses, atol=3e-13)
    assert radius >= 21


def one_case(depth):
    length, cutoff = 3, .1
    radius = (depth+3)*length
    theta, angle = math.pi/radius, math.pi/(depth+3)
    p = AXIS.roll_probability(length, depth)
    a, b = float(p[0]**3), float(p[0]**2*p[length])
    tolerance = a/10
    # All nontrivial connector phases are integer multiples of theta.
    # Thus this positive tolerance has exactly the same exceptional sets
    # as tolerance zero on this family.
    assert 0 < tolerance < 2*math.sin(theta/2)
    chi = math.exp(depth*math.log1p(-4/3*math.sin(theta/2)**2))
    real_defect = -2*(a+b)*math.sin(angle/2)**2
    imaginary = (a-b)*math.sin(angle)
    averaged_error = real_defect**2+imaginary**2
    directional_error = 4*math.sin(math.atan2(imaginary, 1+real_defect)/2)**2

    def mass_at(n):
        return float(p[n % len(p)]) if abs(n) <= depth else 0.

    cases = []
    for roots in itertools.product([0, radius, radius//2, -radius//2], repeat=4):
        r0, r1, r2, r3 = roots
        defects = np.array([
            a*np.expm1(1j*theta*(length-r0+r1)),
            a*(chi*np.exp(-1j*theta*r1)-1)+b*(chi*np.exp(1j*theta*r2)-1),
            b*np.expm1(1j*theta*(length-r3+r2)),
            a*(chi*np.exp(-1j*theta*r0)-1)+b*(chi*np.exp(1j*theta*r3)-1)])
        means = 1+defects
        dispersions = -2*defects.real-np.abs(defects)**2
        assert dispersions.min() >= -1e-14
        best_costs = 1-np.abs(means)
        assert best_costs.max() < cutoff
        squared_dispersion = float(np.dot(dispersions, dispersions))
        previous = min(2*averaged_error+(50+4/cutoff**2)*squared_dispersion,
                       2*directional_error+(200+4/cutoff**2)*squared_dispersion)
        masses = np.array([
            a*int((length-r0+r1) % (2*radius) != 0),
            a*(1-mass_at(r1))+b*(1-mass_at(r2)),
            b*int((length-r3+r2) % (2*radius) != 0),
            a*(1-mass_at(r0))+b*(1-mass_at(r3))])
        candidate = float((64+16/cutoff**2)*np.dot(masses, masses))
        positive_candidate = float(16*np.sum((tolerance+2*masses)**2)
                                   +4/cutoff**2*np.sum((tolerance**2/2+2*masses)**2))
        phases = np.angle(means)
        loop_chord_square = 4*math.sin((phases[0]+phases[1]-phases[2]-phases[3])/2)**2
        assert loop_chord_square <= min(previous, candidate, positive_candidate)+1e-18
        cases.append(dict(longitudinal_roots=list(roots),
                          previous_refined_control=float(previous),
                          zero_tolerance_candidate_control=candidate,
                          positive_tolerance_candidate_control=positive_candidate,
                          combined_control_certified_upper=min(float(previous), positive_candidate),
                          candidate_over_previous=positive_candidate/previous,
                          actual_best_prediction_loop_chord_squared=loop_chord_square,
                          largest_best_bond_cost=float(best_costs.max())))
        if depth == 4 and roots == (radius,)*4:
            direct_route_check(length, depth, roots, means, masses)
    best = min(cases, key=lambda c: c['candidate_over_previous'])
    assert best['candidate_over_previous'] < 1
    return dict(block_length=length, averaging_depth=depth, radius=radius,
                predictor_cutoff=cutoff, positive_tolerance=tolerance,
                tested_eligible_axis_last_tag_tuples=len(cases),
                strict_candidate_improvements=sum(c['candidate_over_previous'] < 1 for c in cases),
                best_candidate=best)


def main():
    cases = [one_case(depth) for depth in [4, 16, 64, 256, 1024, 4096, 16384]]
    report = dict(schema_version=1, status='automatic_candidate_checks_passed',
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  axis_script_sha256=hashlib.sha256(AXIS_SCRIPT.read_bytes()).hexdigest(),
                  numpy_version=np.__version__, axis_family_lean_verified=False,
                  exact_automatic_minimum_computed=False, mass_gap_proved=False,
                  wilson_or_evolved_law_estimate=False,
                  scope='Actual commuting SU2 axis field, original center-normalized axis-last tags at all four vertices of the origin (0,1) plaquette. Every such tag is eligible for axial_factor=16; frame_cut<=2 forces fallback. The reference sample (0,0,1,0) misses both axis sampling sets, so its connector field supplies the flat reference used by the automatic construction. We evaluate this one candidate at zero and at the positive tolerance p(0)^3/10. Each is an upper bound on the corresponding finite minimum. The displayed predictor_cut=.1 is a diagnostic parameter, not a claim about a prescribed selected history. No tag probabilities are altered.',
                  formulas='With a=p(0)^3, b=p(0)^2*p(L), theta=pi/R, chi=phi(theta)^J, and roots r0,r1,r2,r3 at the oriented plaquette vertices, the four connector means relative to the flat reference are 1+a*(exp(i*theta*(L-r0+r1))-1); 1+a*(chi*exp(-i*theta*r1)-1)+b*(chi*exp(i*theta*r2)-1); 1+b*(exp(i*theta*(L-r3+r2))-1); and 1+a*(chi*exp(-i*theta*r0)-1)+b*(chi*exp(i*theta*r3)-1). Exceptional masses at tolerance zero are computed from the exact integer phases, not floating-point equality tests.',
                  verification='All 256 listed root tuples per scale use the exact means and actual refined-control formulas. All nontrivial phases are integer multiples of theta; the positive tolerance is strictly below chord(theta), so its exceptional sets equal those at tolerance zero on this field. A separate full enumeration at L=3,J=4, roots all R, computes original directed paths, center normalization, translated endpoint frames, and every positive-weight sample; it checks both means and exceptional masses. Finite comparisons demonstrate strict improvement at a positive tolerance, not an all-scale input-law moment estimate.',
                  cases=cases)
    path = ROOT/'data/yang_mills_automatic_control_diagnostic.json'
    path.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
