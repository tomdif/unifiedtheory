#!/usr/bin/env python3
"""Check raw quadratic kernels and a logarithmic Gaussian proxy obstruction.

The analytic arguments are in external/yang_mills/README.md. Polynomial
quaternion jets and finite sums are diagnostics, not Lean certificates or
bounds for the evolving Yang--Mills law.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_linearized_blocking import qinv
from probe_yang_mills_prediction_quadratic import exp_jet, jet_product, normalized_jet_mean
from probe_yang_mills_predictor_branch import roll_marginal
from probe_yang_mills_quadratic_integral import uniform_characteristic

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def segment(p, length):
    return length*uniform_characteristic(p, length)*np.exp(.5j*(length-1)*p)


def roll_symbol(p, length, depth):
    return np.prod(uniform_characteristic(p, length)**depth, axis=-1)


def face_pair(p, q, i, j):
    return (1+np.exp(1j*p[..., j]))*(1+np.exp(1j*q[..., i]))-2


def raw_pair(p, q, length, depth, i=0, j=1):
    k = p+q
    predicted = (segment(p[..., i], length)*segment(q[..., j], length)
                 *roll_symbol(p, length, depth)*roll_symbol(q, length, depth)
                 *face_pair(length*p, length*q, i, j))
    transported = (roll_symbol(k, length, depth)*segment(k[..., i], length)
                   *segment(k[..., j], length)*face_pair(p, q, i, j))
    return predicted, transported, predicted-transported


def direct_jets(p, q, length, depth, i, j, input_axes=None):
    """Explicit original roll samples, ordered fine links, and tile sums.

    Inputs are complexified plane waves in distinct link/color directions.
    Jets are polynomial identities; complexification is only a checking aid.
    """
    locations, marginal = roll_marginal(length, depth)
    index = np.array(list(itertools.product(range(len(locations)), repeat=4)))
    samples, weights = locations[index], np.prod(marginal[index], axis=1)
    eye = np.eye(4, dtype=int)
    m, n = (i, j) if input_axes is None else input_axes

    def link(points, axis):
        vectors = np.zeros((len(points), 3), dtype=complex)
        if axis == m:
            vectors[:, 0] = np.exp(1j*(points@p))
        if axis == n:
            vectors[:, 1] = np.exp(1j*(points@q))
        return exp_jet(vectors)

    def line(points, axis):
        return jet_product([link(points+a*eye[axis], axis) for a in range(length)])

    bonds = [line(samples, i), line(samples+length*eye[i], j),
             line(samples+length*eye[j], i), line(samples, j)]
    means = [normalized_jet_mean(weights, bond) for bond in bonds]
    predicted = jet_product([means[0], means[1], qinv(means[2]), qinv(means[3])])[2, 3]
    transported = 0j
    for a, b in itertools.product(range(length), repeat=2):
        origin = samples+a*eye[i]+b*eye[j]
        face = jet_product([link(origin, i), link(origin+eye[i], j),
                            qinv(link(origin+eye[j], i)), qinv(link(origin, j))])
        transported += weights@face[:, 2, 3]
    return predicted, transported, len(samples)


def kernel_checks():
    rng = np.random.default_rng(2026111332)
    rows = []
    for length, depth in [(3, 2), (3, 4), (5, 2)]:
        modes = [(rng.uniform(-1, 1, 4), rng.uniform(-1, 1, 4)),
                 (np.zeros(4), rng.uniform(-1, 1, 4))]
        p = rng.uniform(-.1, .1, 4)
        modes += [(p, -p), (p/100, p/200)]
        for i, j in [(0, 1), (1, 3)]:
            for p, q in modes:
                predicted, transported, count = direct_jets(p, q, length, depth, i, j)
                target_p, target_t, target_r = raw_pair(p, q, length, depth, i, j)
                error = float(max(abs(predicted-target_p), abs(transported-target_t),
                                  abs(predicted-transported-target_r)))
                assert error < 2e-11
                rows.append(dict(block_length=length, rolls=depth, face=[i, j],
                                 first_mode=p.tolist(), second_mode=q.tolist(),
                                 original_roll_samples=count, jet_error=error,
                                 input_axes=[i, j], satisfies_patch_depth=depth>=4))
        # Both colors on one direction also have ordered-segment areas.
        p, q = modes[0]
        for axis in [0, 1]:
            observed, _, count = direct_jets(p, q, length, depth, 0, 1, (axis, axis))
            other = 1-axis
            orientation = 1 if axis == 0 else -1
            lp = segment(p[axis], length)*roll_symbol(p, length, depth)
            lq = segment(q[axis], length)*roll_symbol(q, length, depth)
            target = orientation*((np.exp(1j*length*p[other])-np.exp(1j*length*q[other]))*lp*lq
                                  -np.expm1(1j*length*(p[other]+q[other]))
                                  *roll_symbol(p+q, length, depth)
                                  *segment_area(np.array(p[axis]), np.array(q[axis]), length))
            error = float(abs(observed-target))
            assert error < 2e-11
            rows.append(dict(block_length=length, rolls=depth, face=[0, 1],
                             first_mode=p.tolist(), second_mode=q.tolist(),
                             original_roll_samples=count, jet_error=error,
                             input_axes=[axis, axis], satisfies_patch_depth=depth>=4))
    return rows


def annulus_checks():
    rng = np.random.default_rng(2026111333)
    rows = []
    eta, inner, outer = .1, 100., .1
    for length, depth in [(2001, 4), (10001, 4), (100001, 16), (1000001, 64)]:
        unit = rng.normal(size=(2048, 4)); unit /= np.linalg.norm(unit, axis=1)[:, None]
        radius = np.exp(rng.uniform(np.log(inner/length), np.log(outer), len(unit)))
        p = radius[:, None]*unit
        k = rng.uniform(-eta, eta, size=p.shape)/(length*np.sqrt(depth))
        q = k-p
        predicted, transported, remainder = raw_pair(p, q, length, depth)
        ratio = float(np.min(np.abs(remainder)/length**2))
        assert ratio >= 1
        rows.append(dict(block_length=length, rolls=depth, pairs=len(p),
                         minimum_remainder_over_L_squared=ratio,
                         maximum_predicted_over_L_squared=float(np.max(np.abs(predicted))/length**2),
                         minimum_transported_over_L_squared=float(np.min(np.abs(transported))/length**2),
                         analytic_integral_lower_bound=eta**4/(32*np.pi**6*depth**2)
                         *np.log(outer*length/inner)))
    return rows


def one_site_variance(length):
    """Exact finite momentum sum, evaluated in floating point by slices.

    One coarse site, fine period L. W(p)=0 exactly at every nonzero
    fine-grid mode. The only transported total momentum is zero.
    The omitted input zero mode is never divided by its Laplacian.
    """
    grid = 2*np.pi*np.arange(-(length//2), length//2+1)/length
    q1, q2, q3 = np.meshgrid(grid, grid, grid, indexing='ij')
    partial = 4*(np.sin(q1/2)**2+np.sin(q2/2)**2+np.sin(q3/2)**2)
    total = 0.
    for p0 in grid:
        laplace = partial+4*np.sin(p0/2)**2
        coefficient = (1+np.exp(1j*q1))*(1+np.exp(-1j*p0))-2
        summand = np.divide(np.abs(coefficient)**2, laplace**2,
                            out=np.zeros_like(laplace), where=laplace>0)
        total += float(summand.sum())
    value = total/length**4
    return dict(block_length=length, coarse_period=1, fine_period=length,
                mixed_component_variance_times_beta_squared=value,
                value_minus_leading_log=value-np.log(length)/(2*np.pi**2),
                frame_curl_identically_zero=True, predicted_quadratic_identically_zero=True)


def segment_area(p, q, length):
    """Direct ordered segment commutator coefficient, including exact zeros."""
    first_p, first_q = np.zeros_like(p, dtype=complex), np.zeros_like(q, dtype=complex)
    result = np.zeros_like(p, dtype=complex)
    for b in range(length):
        ep, eq = np.exp(1j*b*p), np.exp(1j*b*q)
        result += first_p*eq-first_q*ep
        first_p += ep; first_q += eq
    return result


def segment_area_checks():
    rng = np.random.default_rng(2026111334)
    rows = []
    for length in [3, 7, 31, 127, 511]:
        p, q = rng.uniform(-np.pi, np.pi, size=(2, 2048))
        p = np.r_[p, 0., 1e-10/length, .31, .31]
        q = np.r_[q, 0., -.31, -.31, -.31+1/length]
        area = segment_area(p, q, length)
        rho = lambda x:1/(1+length*np.abs(x))
        ratio = np.abs(area)/(length**2*(rho(p)+rho(q)))
        # Analytic envelope follows separately from the two ordered sums.
        assert np.max(ratio) <= 4*np.pi
        reverse = segment_area(q, p, length)
        assert np.max(np.abs(area+reverse)) == 0
        rows.append(dict(block_length=length, pairs=len(p), maximum_envelope_ratio=float(ratio.max())))
    return rows


def main():
    sources = ['scripts/probe_yang_mills_raw_quadratic.py',
               'scripts/probe_yang_mills_prediction_quadratic.py',
               'scripts/probe_yang_mills_predictor_branch.py',
               'scripts/probe_yang_mills_linearized_blocking.py',
               'scripts/probe_yang_mills_quadratic_integral.py']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='raw_quadratic_checks_passed', kernel_checks=kernel_checks(),
                  continuum_annulus_checks=annulus_checks(),
                  one_site_variances=[one_site_variance(l) for l in [3, 7, 15, 31, 63, 127]],
                  segment_area_checks=segment_area_checks(),
                  leading_log_coefficient=1/(2*np.pi**2),
                  source_sha256={p:sha(ROOT/p) for p in sources},
                  upstream_source_sha256={p:sha(PIN/p) for p in
                                          ['YM/RG/Patch.lean','YM/RG/Block.lean',
                                           'YM/Lattice/Path.lean','YM/Lattice/Site.lean']},
                  logarithmic_proxy_obstruction_analytic=True,
                  quadratic_output_upper_argument_analytic=True,
                  new_analytic_arguments_lean_verified=False,
                  actual_evolving_law_bound_proved=False, mass_gap_proved=False,
                  limitations=[
                      'The divergent quantity is the quadratic remainder relative to transported fine nonlinear curvature, not the coarse output itself.',
                      'The comparison field has independent link directions and colors with massless Gaussian covariance and omitted constant mode.',
                      'Finite numerical checks are not an interval proof or Lean certificate of the analytic bounds.',
                      'Some algebra checks use J=2 outside the original Patch depth contract; J=4 checks and all stated upper bounds use the original admissible depth.',
                      'No full nonlinear remainder, higher-order covariance closure, actual Yang--Mills law, or physical spectral gap is established.'])
    (ROOT/'data/yang_mills_raw_quadratic_diagnostic.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], kernel_cases=len(report['kernel_checks']),
                          one_site_variances=report['one_site_variances'], mass_gap_proved=False)))


if __name__ == '__main__':
    main()
