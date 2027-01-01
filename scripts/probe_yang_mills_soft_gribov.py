#!/usr/bin/env python3
"""Small-amplitude, low-action gauge-chart horizons in actual Wilson boxes.

Negative Faddeev--Popov directions are not physical excitations. This
does not infer a physical gap, its absence, or the probability of a horizon.
"""
import argparse
import json
import math

import numpy as np
from scipy import linalg
from scipy.optimize import brentq
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_pinned_transfer import geometry
from check_yang_mills_transverse_jacobian import orbit_derivative
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv


def charged_eigenvalue(n, theta):
    h = math.pi/n
    if theta == 0:
        return 6*(1-math.cos(h))
    return 2*theta*(math.cos(theta)-math.cos(h))/math.sin(theta)+4*(1-math.cos(h))


def constant_checks():
    rows = []
    for n in (3, 4, 5, 6):
        d = geometry(n); theta = 2*math.pi/n
        X = np.zeros((d['count'], 3)); X[::3, 2] = theta
        D = np.kron(d['D'].toarray(), np.eye(3))
        F = D.T@orbit_derivative(X, d)
        actual = float(linalg.eigvalsh(F)[0]); predicted = charged_eigenvalue(n, theta)
        error = abs(actual-predicted)
        assert error < 2e-12 and actual < 0
        horizon = brentq(lambda t: charged_eigenvalue(n, t), math.pi/n, theta, xtol=1e-14)
        assert math.pi/n < horizon < theta
        # Complete identity-exterior spatial plaquette inventory.
        full = np.zeros(len(d['keys'])); full[:d['count']:3] = theta
        face = d['faces']; phases = full[face[:, 0]]+full[face[:, 1]]-full[face[:, 2]]-full[face[:, 3]]
        action = float(2*np.sum(np.sin(phases/2)**2))
        exact_action = 8*n*n*math.sin(theta/2)**2
        assert abs(action-exact_action) < 2e-12
        rows.append(dict(side=n, amplitude=theta, exact_minimum=predicted,
                         matrix_minimum=actual, eigenvalue_error=error,
                         first_horizon=horizon, scaled_horizon=n*horizon,
                         actual_spatial_action=action))
    for n in (12, 24, 48, 96, 192, 384):
        horizon = brentq(lambda t: charged_eigenvalue(n, t), math.pi/n, 2*math.pi/n, xtol=1e-14)
        rows.append(dict(side=n, first_horizon=horizon, scaled_horizon=n*horizon,
                         asymptotic_scaled_horizon=math.sqrt(3)*math.pi,
                         negative_witness=charged_eigenvalue(n, 2*math.pi/n)))
    return rows


def bump(s):
    t = np.clip(abs(s)-1, 0, 1)
    return 1-3*t*t+2*t*t*t


def compact_field(L):
    assert L % 2 == 0 and L >= 4
    n = 6*L; center = 3*L; scale = 2*math.pi
    s = (np.arange(n)-center)/L
    phi = bump(s); chi = s*phi
    potential = scale*phi[:, None, None]*chi[None, :, None]*phi[None, None, :]
    X0 = potential-np.roll(potential, 1, axis=1)
    X1 = np.roll(potential, 1, axis=0)-potential
    return n, center, scale, X0, X1


def local_rayleigh(L, n, center, X0, X1):
    theta = 2*math.pi/L; h = math.pi/L
    j = np.arange(L+1); sine = np.sin(h*j); sine[[0, -1]] = 0
    a = (sine*np.exp(-1j*theta*j))[:, None, None]*sine[None, :, None]*sine[None, None, :]
    start = center-L//2; sub = tuple(slice(start, start+L) for _ in range(3))
    localX = [X0[sub], X1[sub], np.zeros((L, L, L))]
    assert np.max(abs(localX[0]-theta)) < 2e-14
    assert np.max(abs(localX[1])) < 2e-14
    source = a[:L, :L, :L]; norm2 = float(np.sum(abs(a)**2))
    assert abs(norm2-L**3/8) < 3e-10
    mean = np.sum(a)/n**3
    total = 0.; periodic_total = 0.; bare = 0.
    for mu in range(3):
        target = [slice(0, L)]*3; target[mu] = slice(1, L+1)
        da = source-a[tuple(target)]; ha = source+a[tuple(target)]
        x = localX[mu]; b = np.ones_like(x)
        np.divide(x, np.tan(x), out=b, where=abs(x) > 1e-14)
        energy = b*abs(da)**2
        total += float(np.sum(energy-np.real(np.conj(da)*(1j*x*ha))))
        periodic_total += float(np.sum(energy-np.real(np.conj(da)*(1j*x*(ha-2*mean)))))
        bare += float(np.sum(abs(da)**2))
    expected = charged_eigenvalue(L, theta)
    error = abs(total/norm2-expected)
    assert error < 3e-13 and total < 0
    assert abs(periodic_total-total) < 3e-10
    return dict(pinned_FP_Rayleigh=total/norm2, exact_inner_eigenvalue=expected,
                exact_eigenvalue_error=error, relative_FP_Rayleigh=total/bare,
                periodic_mean_zero_FP_Rayleigh=periodic_total/(norm2-n**3*abs(mean)**2),
                mean_removal_form_error=abs(periodic_total-total))


def quaternion_checks(X0, X1, phases):
    n = len(X0); rng = np.random.default_rng(2026111616+n); samples = 48
    base = rng.integers(0, n, size=(samples, 3)); errors = []
    def field(points, mu):
        if mu == 2:
            return np.zeros(len(points))
        return (X0 if mu == 0 else X1)[tuple((points % n).T)]
    for index, (mu, nu) in enumerate(((0, 1), (0, 2), (1, 2))):
        after_mu = base.copy(); after_mu[:, mu] += 1
        after_nu = base.copy(); after_nu[:, nu] += 1
        angles = [field(base, mu), field(after_mu, nu), field(after_nu, mu), field(base, nu)]
        links = []
        for angle in angles:
            vectors = np.zeros((samples, 3)); vectors[:, 2] = angle; links.append(qexp(vectors))
        word = qmul(qmul(qmul(links[0], links[1]), qinv(links[2])), qinv(links[3]))
        expected = 2*np.sin(phases[index][tuple(base.T)]/2)**2
        error = float(np.max(abs(1-word[:, 0]-expected)))
        assert error < 3e-15; errors.append(error)
    return max(errors)


def gaussian_cost(X0, X1, quadratic):
    """Positive-frequency transverse Gaussian vacuum rate, without beta.

    This evaluates a quadratic form at one field, not a probability of
    the horizon event or the interacting Wilson vacuum wavefunctional.
    """
    n = len(X0)
    frequency = np.sin(math.pi*np.fft.fftfreq(n))**2
    last = np.sin(math.pi*np.fft.rfftfreq(n))**2
    lam = 4*(frequency[:, None, None]+frequency[None, :, None]+last[None, None, :])
    weight = np.full(n//2+1, 2.); weight[[0, -1]] = 1.
    density = np.zeros_like(lam)
    for field in (X0, X1):
        fourier = np.fft.rfftn(field, norm='ortho')
        assert abs(fourier[0, 0, 0]) < 1e-10
        density += abs(fourier)**2*weight[None, None, :]
    norm2 = float(np.sum(X0*X0)+np.sum(X1*X1))
    curl_error = abs(float(.5*np.sum(lam*density))-quadratic)
    assert curl_error < 1e-9*(1+quadratic)
    rate = float(np.sum(np.sqrt(lam+lam*lam/4)*density))
    upper = math.sqrt(2*norm2*quadratic)+quadratic
    lower = 4*norm2/n
    assert lower <= rate <= upper
    return dict(positive_frequency_Gaussian_rate=rate,
                Gaussian_rate_lower=lower, Gaussian_rate_upper=upper,
                Fourier_curl_energy_error=curl_error)


def compact_checks(L):
    n, center, scale, X0, X1 = compact_field(L)
    divergence = X0-np.roll(X0, 1, axis=0)+X1-np.roll(X1, 1, axis=1)
    divergence_error = float(np.max(abs(divergence))); del divergence
    assert divergence_error < 3e-14
    phases = [np.roll(X1, -1, axis=0)-X1-np.roll(X0, -1, axis=1)+X0,
              X0-np.roll(X0, -1, axis=2), X1-np.roll(X1, -1, axis=2)]
    action = float(sum(2*np.sum(np.sin(p/2)**2) for p in phases))
    quadratic = float(sum(np.sum(p*p)/2 for p in phases))
    maxfield = float(max(np.max(abs(X0)), np.max(abs(X1))))
    maxcurl = float(max(np.max(abs(p)) for p in phases))
    assert maxfield < math.pi and maxfield <= 4*scale/L+1e-13
    assert action <= quadratic+1e-10
    # Bounds from |phi'|<=3/2, |phi''|<=6, |chi'|<=4, |chi''|<=15.
    analytic = 84807*scale**2/L
    assert quadratic <= analytic and maxcurl <= 27*scale/L**2+1e-13
    for X in (X0, X1):
        assert np.max(abs(X[[0, -1], :, :])) == 0
        assert np.max(abs(X[:, [0, -1], :])) == 0
        assert np.max(abs(X[:, :, [0, -1]])) == 0
    return dict(inner_side=L, outer_side=n, maximum_link_log=maxfield,
                maximum_plaquette_log=maxcurl, actual_Wilson_spatial_action=action,
                quadratic_action_upper=quadratic, analytic_action_upper=analytic,
                action_times_inner_side=action*L,
                l2_norm=float(math.sqrt(np.sum(X0*X0)+np.sum(X1*X1))),
                l3_norm=float((np.sum(abs(X0)**3)+np.sum(abs(X1)**3))**(1/3)),
                l4_norm=float((np.sum(X0**4)+np.sum(X1**4))**.25),
                full_divergence_error=divergence_error,
                original_quaternion_action_error=quaternion_checks(X0, X1, phases),
                **local_rayleigh(L, n, center, X0, X1),
                **gaussian_cost(X0, X1, quadratic))


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--scales', type=int, nargs='+', default=[8, 12, 16, 24])
    args = parser.parse_args(); rows = []
    with threadpool_limits(limits=1):
        constants = constant_checks()
        for L in args.scales:
            row = compact_checks(L); rows.append(row); print(json.dumps(row), flush=True)
    path = ROOT/'tmp/ym-soft-gribov-diagnostic.json'
    path.write_text(json.dumps(dict(status='PASS', constant_background_cases=constants,
        compact_Wilson_cases=rows,
        limitations=['Gauge-fixing eigenvalues, not physical transfer eigenvalues.',
                     'No horizon probability, continuum mass bound, or mass-gap counterexample.',
                     'The all-scale claims are analytic; numerical checks are finite.']), indent=2)+'\n')


if __name__ == '__main__':
    main()
