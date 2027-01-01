#!/usr/bin/env python3
"""Test the explicit axial-reference forcing before pursuing its moment bound.

The input comparison law is a commuting 4D Gaussian link potential with
covariance delta_mu_nu*(-Delta)^+/beta, not Wilson or an evolved YM law.
Actual coordinate paths determine an exact integer loop current. Numerical
Fourier evaluations check a lower bound that is analytic for every period.
"""
from __future__ import annotations

from collections import defaultdict
import hashlib
import importlib.util
import itertools
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DEPENDENCY = ROOT/'scripts/probe_yang_mills_axis_frame.py'
SPEC = importlib.util.spec_from_file_location('axis_rolls', DEPENDENCY)
AXIS = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(AXIS)
ZERO = (0, 0, 0, 0)
REFERENCE_ORDER = (0, 1, 2, 3)
ORDERS = list(itertools.permutations(range(4)))


def add_route(current, start, end, order, factor=1):
    x = list(start)
    for i in order:
        while x[i] != end[i]:
            if x[i] < end[i]:
                current[(tuple(x), i)] += factor
                x[i] += 1
            else:
                x[i] -= 1
                current[(tuple(x), i)] -= factor
    assert tuple(x) == tuple(end)


def one_case(radius, x):
    d = 2*radius+1
    assert math.ceil(radius/2) <= x[0] <= radius and all(x[j] != 0 for j in [1, 2, 3])
    points = list(itertools.product(range(-radius, radius+1), repeat=4))
    denominator = 24*len(points)
    counts = defaultdict(int)
    add_route(counts, ZERO, x, REFERENCE_ORDER, denominator)
    for y in points:
        add_route(counts, ZERO, y, REFERENCE_ORDER, -24)
        for order in ORDERS:
            add_route(counts, x, y, order)
    counts = {e: c for e, c in counts.items() if c}
    divergence, totals = defaultdict(int), [0]*4
    for (site, axis), value in counts.items():
        endpoint = list(site); endpoint[axis] += 1
        divergence[site] += value
        divergence[tuple(endpoint)] -= value
        totals[axis] += value
    assert all(v == 0 for v in divergence.values()) and totals == [0]*4
    axis_values = []
    for n in range(x[0]):
        actual = counts.get(((n, 0, 0, 0), 0), 0)/denominator
        expected = (radius+n+1)/d*(1-1/(4*d**3))
        np.testing.assert_allclose(actual, expected, atol=2e-14)
        assert actual**2 >= 1/5
        axis_values.append(actual)
    norm_squared = sum(c*c for c in counts.values())/denominator**2
    assert norm_squared >= x[0]/5 >= radius/10
    # The box embeds without overlap in this small diagnostic torus. The
    # analytic bound also applies to arbitrarily larger compatible periods.
    period = 2*radius+3
    current = np.zeros((4,)+(period,)*4)
    for (site, axis), value in counts.items():
        current[(axis,)+tuple(n % period for n in site)] += value/denominator
    np.testing.assert_allclose(np.sum(current**2), norm_squared, atol=1e-12)
    spectrum = np.sum(np.abs(np.fft.fftn(current, axes=(1, 2, 3, 4)))**2, axis=0)
    eigen = 4*np.sin(np.pi*np.arange(period)/period)**2
    laplace = (eigen[:, None, None, None]+eigen[None, :, None, None]
               +eigen[None, None, :, None]+eigen[None, None, None, :])
    assert spectrum.flat[0] < 1e-20
    variance = float(np.sum(np.divide(spectrum, laplace, out=np.zeros_like(spectrum),
                                     where=laplace > 0))/period**4)
    assert variance >= norm_squared/16-1e-12 >= radius/160-1e-12
    return dict(radius=radius, sample_point=x, diagnostic_period=period,
                enumerated_paths=denominator, nonzero_current_edges=len(counts),
                positive_axis_coefficients=axis_values, averaged_loop_current_norm_squared=norm_squared,
                beta_times_linearized_forcing_variance=variance,
                variance_lower_from_current=norm_squared/16,
                universal_class_variance_lower=radius/160,
                valid_stepdata_sizes=False)


def main():
    cases = [one_case(r, x) for r, x in [
        (1, (1, 1, 1, 1)), (2, (1, 1, -1, 2)),
        (3, (2, -2, 1, 3)), (4, (2, -1, 4, 3))]]
    scales = []
    for depth in [4, 16, 64, 256, 1024, 4096, 16384]:
        length, radius = 3, (depth+3)*3
        d = 2*radius+1
        mass = (radius-math.ceil(radius/2)+1)*(2*radius)**3/d**4
        assert mass >= 2/27
        # Paley-Zygmund for one roll coordinate: E S^4 <= 3(E S^2)^2
        # and symmetry give P(S>=sqrt(Var(S)/2))>=1/24.
        step_variance = (length**2-1)/12
        step_fourth = (length**2-1)*(3*length**2-7)/240
        variance = depth*step_variance
        fourth = depth*step_fourth+3*depth*(depth-1)*step_variance**2
        assert fourth <= 3*variance**2
        threshold = math.sqrt(variance/2)
        prob = AXIS.roll_probability(length, depth)
        assert prob.max() <= 1/length+1e-13
        positive_mass = float(prob[math.ceil(threshold):depth*(length//2)+1].sum())
        assert positive_mass >= 1/24-1e-13
        weighted_mass = positive_mass*(1-float(prob[0]))**3
        assert weighted_mass >= 1/81-1e-13
        scales.append(dict(block_length=length, averaging_depth=depth, radius=radius,
                           qualifying_uniform_site_fraction=mass,
                           uniform_high_beta_log_moment_lower_per_exponent_coefficient=radius/(14580*math.pi),
                           roll_variance=variance, roll_fourth_moment=fourth,
                           positive_roll_threshold=threshold,
                           positive_roll_tail_mass=positive_mass,
                           qualifying_weighted_site_mass=weighted_mass,
                           weighted_high_beta_log_moment_lower_per_exponent_coefficient=threshold/(262440*math.pi)))
    report = dict(schema_version=1, status='row_forcing_gaussian_obstruction_checks_passed',
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  dependency_sha256={str(DEPENDENCY.relative_to(ROOT)):
                                     hashlib.sha256(DEPENDENCY.read_bytes()).hexdigest()},
                  numpy_version=np.__version__, lean_verified=False,
                  nonabelian_wilson_law=False, actual_evolved_law=False, mass_gap_proved=False,
                  actual_predicted_loop_moment_refuted=False,
                  actual_wilson_forcing_moment_refuted=False,
                  uniform_forcing_gaussian_moment_refuted_analytically=True,
                  weighted_forcing_gaussian_moment_refuted_analytically=True,
                  model='Commuting SU2 phases from a periodic real Gaussian link potential with covariance delta_mu_nu*(-Delta)^+/beta and zero modes removed.',
                  forcing='Use the center-rooted axial reference in order (0,1,2,3). The closed-loop current J_xyk is route(0,x,reference)+route(x,y,k)-route(0,y,reference). Averaging inverse outgoing and incoming transports gives F_x=average_(y,k) exp(-i*circulation(J_xyk))-1, because reversing the coordinate order reverses the path. Write G=uniform_average_x |F_x|.',
                  current='K_x=average_(y,k) J_xyk. If x_0>=ceil(R/2) and x_1,x_2,x_3 are all nonzero, its coefficient on edge ((n,0,0,0),0), 0<=n<x_0, is exactly ((R+n+1)/(2R+1))*(1-1/(4*(2R+1)^3)). Its square is >=1/5, so ||K_x||^2>=R/10. The current is conserved and has zero constant mode in each direction.',
                  axis_counting='The reference route 0->x contributes 1. The averaged reference route 0->y contributes -(R-n)/d. A route x->y can traverse the physical transverse-zero axis only if axis zero is last (probability 1/4) and all three target transverse coordinates are zero (probability d^-3). It then crosses this edge backward when y_0<=n, contributing -(R+n+1)/(4*d^4). These sum to the stated coefficient.',
                  variance='Every nonzero four-dimensional lattice Laplacian eigenvalue is <=16. Thus beta*Var(circulation(K_x))>=||K_x||^2/16>=R/160, for every nonoverlapping ambient period, including arbitrarily large valid YM buffers.',
                  high_beta_argument='For each fixed finite patch and torus, sqrt(beta)*F_x converges in L1 to -i*X_x, where X_x is the beta=1 Gaussian circulation of K_x. The chord bound |exp(i*t)-1|<=|t| supplies domination. Qualifying x have uniform fraction at least 2/27. Therefore lim_{beta->infinity} beta*(E G)^2 >= (2/27)^2*(2/pi)*(R/160)=R/(14580*pi). Jensen gives liminf log E exp(t*beta*G^2)>=t*R/(14580*pi) for every t>0.',
                  weighted_argument='Let W=sum_x original_roll_weight(x)*|F_x|. A one-coordinate J-fold odd L-block roll has variance v=J*(L^2-1)/12 and fourth moment <=3*v^2. Cauchy-Schwarz (Paley-Zygmund) and symmetry give P(S>=sqrt(v/2))>=1/24. Each transverse coordinate is nonzero with probability >=1-1/L>=2/3, since convolution does not increase the maximum point mass. Hence the independent roll mass with x_0>=a=sqrt(J*(L^2-1)/24) and all transverse coordinates nonzero is >=1/81. The exact current coefficient argument gives Var(X_x)>=x_0/80>=a/80 there. Consequently lim beta*(E W)^2 >= a/(262440*pi), and liminf log E exp(t*beta*W^2)>=t*a/(262440*pi). Since a>=L*sqrt(J)/sqrt(27), this diverges as L*sqrt(J) grows, even with the original weights.',
                  small_branch='For fixed finite geometry and any positive frame cutoff, all finitely many reference-loop phases tend to zero as beta->infinity. Thus the actual usesMin condition eventually holds almost surely under the scaled Gaussian coupling. Multiplying G by the usesMin indicator has the same high-beta L1 limit. This does not identify a Wilson or evolved input law.',
                  interpretation='The analytic frame bootstrap remains valid, but separately requiring a uniform exponential moment of either its uniform or its original-roll-weighted forcing term is too strong in this Gaussian comparison model, even with arbitrarily large beta for each radius. The reference-path fluctuations must be cancelled across neighboring frames and actual connectors before taking norms. This does not refute the actual predictor loop, the refined/automatic cost, or a Wilson/evolved-law moment.',
                  cases=cases, valid_scale_analytic_lower_bounds=scales)
    out = ROOT/'data/yang_mills_row_forcing_diagnostic.json'
    out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], current_cases=len(cases),
                          valid_scale_bounds=len(scales), output=str(out)), indent=2))


if __name__ == '__main__':
    main()
