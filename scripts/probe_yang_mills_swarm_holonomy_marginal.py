#!/usr/bin/env python3
"""Exact seam algebra and normalized-fiber identities; no Wilson-vacuum surrogate.

Continuous and finite positive-density models below test normalization identities
and projection pitfalls only. They do not compute the unknown Wilson vacuum.
"""
import json
import math
import numpy as np
from scipy.special import roots_chebyu
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv


def product(links):
    q = np.array([1., 0., 0., 0.])
    for u in links:
        q = qmul(q, u)
    return q


def seam_cases():
    rng = np.random.default_rng(2026112201)
    rows = []
    for n in (4, 5, 8):
        links = qexp(rng.normal(size=(3, n, 3)))
        hol = np.array([product(loop) for loop in links])
        prefixes = np.array([product(loop[:-1]) for loop in links])
        reconstruction = qmul(qinv(prefixes), hol)
        err = np.max(np.abs(reconstruction-links[:, -1]))
        assert err < 3e-15
        for j in range(9):
            v = np.eye(9)[j].reshape(3, 3)
            moved = links.copy()
            moved[:, -1] = qmul(moved[:, -1], qexp(.37*v))
            actual = np.array([product(loop) for loop in moved])
            expected = qmul(hol, qexp(.37*v))
            error = np.max(np.abs(actual-expected))
            assert error < 3e-15
            rows.append(dict(n=n, direction=j, reconstruction_error=float(err),
                             exact_seam_flow_error=float(error)))
        # A nonclass-function involving all three holonomies tests every edge.
        coef = rng.normal(size=(3, 4))
        def fun(ls):
            return sum(float(c @ product(loop)) for c, loop in zip(coef, ls))
        step = 1e-6
        energy = 0.
        for mu in range(3):
            for e in range(n):
                for color in range(3):
                    z = np.eye(3)[color]*step
                    p, m = links.copy(), links.copy()
                    p[mu, e] = qmul(p[mu, e], qexp(z))
                    m[mu, e] = qmul(m[mu, e], qexp(-z))
                    energy += ((fun(p)-fun(m))/(2*step))**2
        holenergy = sum(float(c@c-(c@h)**2) for c, h in zip(coef, hol))
        metric_error = abs(energy-n*holenergy)/(1+n*holenergy)
        assert metric_error < 3e-9
        rows.append(dict(n=n, auxiliary_full_gradient=energy,
                         n_times_holonomy_gradient=n*holenergy,
                         auxiliary_metric_relative_error=metric_error))
    return rows


def continuous_fiber_cases():
    # (H0,H3) is uniform in the unit disk under S3 Haar. The remaining
    # sphere coordinate y=Re R has density (2/pi)sqrt(1-y^2).
    radial, rw = np.polynomial.legendre.leggauss(42)
    radial = (radial+1)/2
    rw = rw/2
    theta = np.arange(144)*2*math.pi/144
    x = (np.sqrt(radial)[:, None]*np.cos(theta)).ravel()
    z = (np.sqrt(radial)[:, None]*np.sin(theta)).ravel()
    hw = np.broadcast_to(rw[:, None]/len(theta), (len(radial), len(theta))).ravel()
    y, yw = roots_chebyu(72)
    yw = yw*2/math.pi
    rows = []
    for a, b in ((.3, .7), (1.1, .8), (.5, 2.0)):
        raw = np.exp(2*a*x[:, None]+2*b*z[:, None]*y)
        normalizer = float(hw @ (raw @ yw))
        density = raw/normalizer
        marginal = density @ yw
        conditional = density/marginal[:, None]
        ey = (conditional*y) @ yw
        u = -a*z[:, None]+b*x[:, None]*y
        um = -a*z+b*x*ey
        uf = u-um[:, None]
        def mean(f):
            return float(hw @ ((density*f) @ yw))
        def fiber_mean(f):
            return (conditional*f) @ yw
        total = mean(u*u)
        marginal_cost = float(hw @ (marginal*um*um))
        fiber_cost = mean(uf*uf)
        error = abs(total-marginal_cost-fiber_cost)
        centering = np.max(np.abs(fiber_mean(uf)))
        assert error < 2e-13 and centering < 2e-14
        # Explicit normalized k_H derivative, including d sqrt(m).
        step = 1e-6
        def k(t):
            xt, zt = x*math.cos(t)-z*math.sin(t), z*math.cos(t)+x*math.sin(t)
            d = np.exp(2*a*xt[:, None]+2*b*zt[:, None]*y)
            return np.sqrt(d/(d @ yw)[:, None])
        kd = (k(step)-k(-step))/(2*step)
        derivative_error = float(np.max(np.abs(kd-np.sqrt(conditional)*uf)))
        assert derivative_error < 2e-8
        F = 1+.4*z
        XF = .4*x
        weighted_left = mean(F[:, None]**2*uf**2)
        weighted_right = (abs(a)+abs(b))*float(hw @ (marginal*F**2))
        weighted_right += float(hw @ (marginal*XF**2))
        assert weighted_left <= weighted_right+1e-12
        # Full score is centered given R, but its H-marginal need not be.
        r_marginal = hw @ density
        full_given_r = (hw @ (density*(2*u)))/r_marginal
        marginal_given_r = (hw @ (density*(2*um[:, None])))/r_marginal
        assert np.max(np.abs(full_given_r)) < 2e-13
        noncentering = float(yw @ (r_marginal*marginal_given_r**2))
        assert noncentering > 1e-4
        rows.append(dict(model="positive smooth density, not Wilson vacuum", a=a, b=b,
            total_fisher_quarter=total, marginal_fisher_quarter=marginal_cost,
            normalized_fiber_cost=fiber_cost, orthogonal_split_error=error,
            conditional_fiber_centering_error=float(centering),
            normalized_fiber_derivative_error=derivative_error,
            weighted_source_cost=weighted_left, weighted_source_bound=weighted_right,
            projected_score_conditional_noncentering_squared=noncentering))
        # Exact invariant divergence-source integration by parts for W=chi_ad.
        W = 4*x*x-1
        gradW2 = 64*x*x*(1-x*x)
        g = -8*W[:, None]+16*x[:, None]*(a*(1-x[:, None]**2)-b*y*x[:, None]*z[:, None])
        pairing = mean(g*W[:, None])
        energy = float(hw @ (marginal*gradW2))
        source_mean = mean(g)
        pairing_error = abs(pairing+energy)
        info = mean(4*(a*a+b*b*y*y-(a*x[:, None]+b*z[:, None]*y)**2))
        source_square = mean(g*g)
        assert abs(source_mean) < 2e-12 and pairing_error < 3e-12
        assert source_square <= 1152+32*info
        rows.append(dict(model="positive smooth density, not Wilson vacuum", a=a, b=b,
            invariant_divergence_mean=source_mean, source_pairing=pairing,
            negative_gradient_energy=-energy, integration_by_parts_error=pairing_error,
            source_squared_norm=source_square, source_information_bound=1152+32*info))
    return rows


def compression_cases():
    # An exactly enumerated Q8 positive transfer tests disintegration and memory.
    # It is explicitly NOT the full lattice Wilson transfer or its vacuum.
    group = np.concatenate((np.eye(4), -np.eye(4)))
    mul = np.empty((8, 8), dtype=int)
    for i in range(8):
        for j in range(8):
            mul[i, j] = int(np.argmin(np.linalg.norm(group-qmul(group[i], group[j]), axis=1)))
    pairs = [(i, j) for i in range(8) for j in range(8)]
    labels_r = np.array([i for i, j in pairs])
    labels_h = np.array([mul[i, j] for i, j in pairs])
    assert len(set(zip(labels_r, labels_h))) == 64
    re1 = np.array([group[i, 0] for i, j in pairs])
    re2 = np.array([group[j, 0] for i, j in pairs])
    reh = group[labels_h, 0]
    rows = []
    for beta in (.4, 1.2, 2.0):
        dot = np.array([[group[i]@group[k]+group[j]@group[l]
                         for k, l in pairs] for i, j in pairs])
        w = np.exp(.4*reh+.3*re1+.2*re2)
        K = w[:, None]*np.exp(beta*dot)*w[None, :]/64
        ev, vec = np.linalg.eigh(K)
        assert ev[0] > -1e-13
        h = abs(vec[:, -1]); pi = h*h
        S = K/ev[-1]
        def embedding(labels):
            marginal = np.bincount(labels, weights=pi, minlength=8)
            J = np.zeros((64, 8))
            J[np.arange(64), labels] = h/np.sqrt(marginal[labels])
            return J, marginal
        J, marginal = embedding(labels_h)
        JR, _ = embedding(labels_r)
        PH = J.T@S@J
        true_two = J.T@S@S@J
        memory = true_two-PH@PH
        exact_memory = J.T@S@(np.eye(64)-J@J.T)@S@J
        error = float(np.linalg.norm(memory-exact_memory))
        assert error < 2e-15
        assert np.linalg.eigvalsh(memory)[0] > -2e-15
        assert np.linalg.norm(memory) > 1e-5
        F = 4*reh*reh-1
        sigma = (np.eye(64)-JR@JR.T)@(h*F)
        projected = J@J.T@sigma
        assert np.linalg.norm(JR.T@sigma) < 3e-15
        noncentering = float(np.linalg.norm(JR.T@projected))
        assert noncentering > 1e-3
        constant_error = float(np.linalg.norm(PH@np.sqrt(marginal)-np.sqrt(marginal)))
        assert constant_error < 2e-15
        rows.append(dict(model="Q8 positive transfer, not lattice Wilson", beta=beta,
            seam_bijection_size=64, compressed_stationarity_error=constant_error,
            two_step_memory_norm=float(np.linalg.norm(memory)),
            exact_memory_identity_error=error,
            marginal_source_conditional_noncentering=noncentering))
    return rows


def main():
    with threadpool_limits(limits=1):
        groups = dict(seam=seam_cases(), continuous_fiber=continuous_fiber_cases(),
                      finite_projection=compression_cases())
    report = dict(status="PASS", counts={k: len(v) for k, v in groups.items()},
        total_high_level_checks=sum(map(len, groups.values())), cases=groups,
        scope="Seam algebra and source/disintegration identities; models explicitly labeled. No unknown Wilson vacuum or continuum mass computed.")
    target = ROOT/"tmp/ym-swarm-holonomy-marginal-diagnostic.json"
    target.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k != "cases"}))


if __name__ == "__main__":
    main()
