#!/usr/bin/env python3
"""Check the capped moment reduction and the need for joint energy control.

The coherent Gaussian example is a scalar countermodel to inference from
coordinate tails alone. Its capped statistic is not an actual YM connector,
and its law is neither Wilson nor a pushed Yang-Mills measure.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import log_ndtr

ROOT = Path(__file__).resolve().parents[1]


def log_excess(a):
    assert a > 0
    return math.log(math.expm1(a)) if a < 40 else a+math.log1p(-math.exp(-a))


def pointwise_checks():
    rng = np.random.default_rng(2026111302)
    smallest_margin = math.inf
    for _ in range(2000):
        b, t, beta, eta, q = 10**rng.uniform([-4, -4, -3, -5, -5], [2, 2, 4, 1, 3])
        d = rng.uniform(.001, 1)*min(1., b*q)
        lhs = log_excess(t*beta*d*d)
        rhs = math.log(2*t*b*b/(beta*eta*eta))+(t*b+eta)*beta*q
        assert lhs <= rhs+1e-9
        smallest_margin = min(smallest_margin, rhs-lhs)
    return dict(cases=2000, minimum_log_margin=smallest_margin)


def coherent_moment(n, b, t, beta):
    # All N standardized coordinates equal one Z~N(0,1).
    # Q=N Z^2/beta and D=min(1,bQ). Set x=|Z|/sqrt(2).
    threshold = beta/(2*b*n)
    root = math.sqrt(threshold)
    peak = max(0., t*beta-threshold)

    def integrand(x):
        return math.exp(t*beta*(x*x/threshold)**2-x*x-peak)*2/math.sqrt(math.pi)

    integral, error = quad(integrand, 0, root, epsabs=2e-13, epsrel=2e-13,
                           points=[root/2], limit=250)
    assert integral > 0 and error < 2e-10
    log_inside = peak+math.log(integral)
    log_tail = t*beta+math.log(2)+float(log_ndtr(-math.sqrt(2*threshold)))
    log_moment = float(np.logaddexp(log_inside, log_tail))
    assert log_moment >= -2e-12 and log_moment >= log_tail-1e-13
    rate = max(0., t-1/(2*b*n))
    if beta == 4096 and rate > 0:
        assert abs(log_moment/beta-rate) < .002
    result = dict(coordinates=n, b=b, t=t, beta=beta,
                  log_capped_moment=log_moment, log_saturated_tail_lower=log_tail,
                  asymptotic_exponential_rate=rate,
                  normalized_log_moment=log_moment/beta,
                  same_coordinate_tail_as_independent_gaussian=True)
    if t*b < 1/(2*n):
        eta = (1/(2*n)-t*b)/2
        linear_moment = (1-2*(t*b+eta)*n)**-.5
        upper_excess = 2*t*b*b/(beta*eta*eta)*linear_moment
        assert log_moment <= math.log1p(upper_excess)+2e-12
        result.update(linear_energy_parameter=t*b+eta,
                      linear_energy_moment=linear_moment,
                      capped_excess_upper=upper_excess,
                      beta_times_excess=beta*math.expm1(log_moment),
                      asymptotic_beta_times_excess=3*t*b*b*n*n)
    return result


def curvature_covariance():
    """d*(-Delta)^+*d* is a projection on nonzero Fourier modes.

    This is the periodic real Gaussian 1-form comparison, with its constant
    modes removed. It is not a statement about the nonlinear Wilson law.
    """
    faces = list(itertools.combinations(range(4), 2))
    rows = []
    for period in [3, 4, 5, 8]:
        max_projection_error, max_spectral_error = 0., 0.
        rank = 0
        for momentum in itertools.product(range(period), repeat=4):
            d = np.exp(2j*np.pi*np.array(momentum)/period)-1
            eigen = float(np.vdot(d, d).real)
            if eigen < 1e-25:
                continue
            wedge = np.zeros((6, 4), dtype=complex)
            for row, (i, j) in enumerate(faces):
                wedge[row, j], wedge[row, i] = d[i], -d[j]
            covariance = wedge@wedge.conj().T/eigen
            max_projection_error = max(max_projection_error, float(np.linalg.norm(covariance@covariance-covariance)))
            values = np.linalg.eigvalsh(covariance)
            expected = np.array([0., 0., 0., 1., 1., 1.])
            max_spectral_error = max(max_spectral_error, float(np.max(np.abs(values-expected))))
            np.testing.assert_allclose(values, expected, atol=3e-14)
            rank += int(np.sum(values > .5))
        assert rank == 3*(period**4-1)
        rows.append(dict(period=period, nonzero_fourier_modes=period**4-1,
                         real_curvature_covariance_rank=rank,
                         max_projection_error=max_projection_error,
                         max_eigenvalue_error=max_spectral_error,
                         energy_mgf_radius=.5))
    return rows


def main():
    pointwise = pointwise_checks()
    curvature = curvature_covariance()
    cases = [coherent_moment(n, .1, .2, beta)
             for n in [1, 4, 16, 32, 64] for beta in [16, 64, 256, 1024, 4096]]
    scales = []
    for j in [4, 16, 64, 256, 1024]:
        length, radius = 3, (j+3)*3
        coordinates = (2*radius+length+1)**4
        b, t = 1/math.sqrt(j), .01
        # b here models only the asymptotic power, not the actual geometric
        # constant from the ribbon estimate. Increasing that constant makes
        # this coordinate-tail inference weaker.
        scales.append(dict(averaging_depth=j, illustrative_coordinates=coordinates,
                           illustrative_b=b, t=t,
                           coordinate_tail_only_energy_radius=1/(2*coordinates),
                           required_linear_parameter_strictly_above=t*b,
                           coherent_countermodel_rate=t-1/(2*b*coordinates)))
    upstream = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
    reviewed = ['YM/PhysicalNext/WEIGHTED_GAUSSIAN_MARGINAL_LIMIT_45C/'+p
                for p in ['Sweep/Funds.lean', 'Price.lean', 'Hot.lean']]
    reviewed.append('YM/SectorTools/PHYSICAL_GAUSSIAN_INSERTION/Laplace.lean')
    report = dict(schema_version=1, status='capped_moment_checks_passed',
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  reviewed_upstream_revision='55ba9fc36293b3f4d52c6b1f813169a0be76ee98',
                  reviewed_upstream_sha256={p: hashlib.sha256((upstream/p).read_bytes()).hexdigest()
                                           for p in reviewed},
                  reviewed_upstream_modules_freshly_lean_replayed=False,
                  pointwise=pointwise, cases=cases, illustrative_scale_table=scales,
                  gaussian_curvature_covariance=curvature,
                  analytic_reduction='For beta>0, eta>0, b,t,Q>=0, and 0<=D<=min(1,bQ): exp(t*beta*D^2)-1 <= [2*t*b^2/(beta*eta^2)]*exp((t*b+eta)*beta*Q). This follows from exp(a)-1<=a exp(a), D^2<=bQ, D^2<=b^2 Q^2 and z^2<=2exp(z). Integration preserves this explicit bound under the stated integrability hypothesis.',
                  coherent_countermodel='Let Y_i=Z for all i<=N, with Z standard Gaussian. Every coordinate has the same Gaussian marginal and tail as an independent standard Gaussian vector, but sum_i Y_i^2=N Z^2. Its energy MGF is (1-2sN)^(-1/2) for s<1/(2N), and infinite for s>=1/(2N). For Q=N Z^2/beta and D=min(1,bQ), lim_(beta->infinity) beta^-1 log E exp(t beta D^2)=max(0,t-1/(2bN)). Thus coordinate Gaussian tails cannot alone provide a dimension-independent energy-MGF radius or the desired capped moment.',
                  proof_of_rate='On Z^2>=beta/(bN), D=1 and Gaussian tail asymptotics give lower rate t-1/(2bN); the moment is also >=1. Below the threshold, set u=bN Z^2/beta in [0,1]. The exponent rate t*u^2-u/(2bN) is convex, so its maximum is at 0 or 1. The Gaussian integral adds only subexponential factors, giving the matching upper rate.',
                  independent_comparison='Independent standard Gaussian coordinates have energy MGF (1-2s)^(-N/2), finite for s<1/2 independently of N. Its large prefactor can in principle be paid by beta for a fixed local geometry, unlike loss of the admissible exponent radius. This does not establish such a joint estimate for the actual law.',
                  curvature_comparison='For the commuting periodic Gaussian 1-form with covariance (-Delta)^+/beta, put F=dA. At every nonzero momentum, beta*Cov(F)=W W*/lambda is a rank-three orthogonal projection, where W is wedge multiplication by the forward-difference vector and lambda is its squared norm. Thus any set of m plaquette components has covariance operator <=1/beta and E exp(s beta sum F_p^2)<=(1-2s)^(-m/2) for 0<=s<1/2, independently of ambient volume. This analytic Gaussian statement supplies the missing MGF radius in that comparison model only; it is not a Wilson/evolved-law theorem.',
                  guarded_connector_gaussian_corollary='Compact commuting link variables obtained from these Gaussian potentials satisfy chord(plaquette)<=|F_p| without linearization. Combining Qbox<=sum_local F_p^2 with the analytic both-minimizing-branch bound D<=b Qbox and the proved cap D<=1 gives E exp(t beta (1_A D)^2)<=1+32*t*b^2*2^m/beta whenever t*b<=1/8, using eta=1/4. This is an analytic comparison-model corollary for the actual guarded connector, not a full Lean theorem and not a Wilson/evolved-law estimate. The frame-fallback event and averaged loop term are not controlled.',
                  uncapped_warning='Replacing the bounded statistic by b^2 Q^2 globally would give a positive quartic Gaussian exponent and an infinite moment at every beta. Retaining the original cap is essential.',
                  upstream_distinction='Savings supplies coordinate tails. Hot.shifted_heat supplies a joint Gaussian exponential at heat=1/(8*(1+Kread*E)), obtained from covariance entry bounds and a cardinality cap. Separately, PhysicalGaussianInsertion.cloud_laplace gives a quadratic Gaussian exponential bound at any supplied counting covariance ceiling, with K*w_i<=1/4 and bound exp(2*K*sum_i w_i). These do not by themselves prove a joint curvature-energy MGF for the nonlinear evolving YM law.',
                  actual_wilson_or_evolved_law=False,
                  actual_connector_moment_refuted=False,
                  uniform_actual_law_moment_proved=False,
                  mass_gap_proved=False)
    out = ROOT/'data/yang_mills_capped_moment_diagnostic.json'
    out.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], pointwise_cases=pointwise['cases'],
                          exact_integral_cases=len(cases), curvature_periods=len(curvature), output=str(out)), indent=2))


if __name__ == '__main__':
    main()
