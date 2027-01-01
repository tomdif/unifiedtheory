#!/usr/bin/env python3
"""Finite tests for the growing-box, periodic-slab and shell comparisons.

Power accounting and clipped sign averages are exact. Matrix tests are numerical.
"""
import argparse
from fractions import Fraction as F
import itertools
import json
import os
from pathlib import Path

for var in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[var] = '1'

import numpy as np

OUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_growing_box_gap.json'


def powers():
    # N = b^a, m = b^s, k = b^t, u = b^(-h). Logarithms excluded.
    s, t, h = F(1, 5), F(2, 5), F(1, 6)
    def at(a):
        v, w, goal = 3*a, 3*a+t, a+1-t
        assert 2*t <= v and a > h and 2*h < F(1, 2)
        costs = {
            'vacuum_background': w-2*a, 'vacuum_low_modes': w-4*h,
            'vacuum_low_cubic': w-h-F(1, 2), 'vacuum_covariance': w-a+h-F(1, 2),
            'vacuum_concentration': w+2*h-1, 'vacuum_quartic': w-1,
            'open_taylor': v+s-F(1, 2), 'open_interlace': v+s-a,
            'diagonal_prices': v-a/2, 'affine_cross': v+(s+1)/2-2*a,
            'affine_square': v+s+1-4*a, 'return_clock': v-s,
            'scalar_mass': v-2*s, 'shell_tail': v-3*s,
            'endpoint_rotation': v+s/2-a, 'endpoint_rotation_square': v+s-2*a,
            'endpoint_difference': v-t, 'pins_and_jacobian': w-2*a,
            'winding_kinetic': 1+v-2*a-t, 'mean_spatial_cross': v+t/2-a,
            'electric_end': v+F(1, 2)-a-t, 'electric_difference': v+F(1, 2)-2*a,
            'mean_cubic': v+(t-1)/2, 'bridge_remainder': w-1,
        }
        assert max(costs.values()) == goal, costs
        return dict(target=str(goal), powers={k: str(x) for k, x in costs.items()},
                    active=[k for k, x in costs.items() if x == goal])
    result = {str(a): at(a) for a in (F(3, 10), F(2, 5))}
    # The two opposing costs already force 5a <= 2 to obtain exponent at most one.
    # V/m <= b gives s >= 3a-1.  mV/N <= b gives s <= 1-2a.
    assert 3*F(2, 5)-1 == 1-2*F(2, 5)
    return result


def periodic_costs():
    """Exponent audit for (S1). All bounds are affine in the side exponent."""
    s, t, h, cutoff = F(1, 4), F(5, 12), F(1, 6), F(1, 4)
    def at(a):
        v, w, goal = 3*a, 3*a+t, a+1-t
        assert 2*t <= v and a > cutoff and a >= h
        terms = {
            'high_orbit': s+v-2*a, 'low_volume': s+v-3*cutoff,
            'short_taylor': s+v-F(1,2), 'fixed_end_mean': v+s/2-a,
            'gaussian_source': v-2*a+2*cutoff, 'endpoint_chart': v-s,
            'endpoint_net': 3*s, 'low_price': v-cutoff,
            'vacuum_background': w-2*a, 'vacuum_low_modes': w-4*h,
            'vacuum_low_cubic': w-h-F(1,2), 'vacuum_covariance': w-a+h-F(1,2),
            'vacuum_concentration': w+2*h-1, 'vacuum_quartic': w-1,
            'mass_regularizer': v-2*s, 'endpoint_rotation_square': v+s-2*a,
            'endpoint_difference': v-t, 'pins_and_jacobian': w-2*a,
            'winding_kinetic': 1+v-2*a-t, 'mean_spatial_cross': v-a,
            'electric_end': v+F(1,2)-a-t, 'electric_difference': v+F(1,2)-2*a,
            'mean_cubic': v+(t-1)/2, 'bridge_remainder': w-1,
        }
        assert max(terms.values()) == goal
        return dict(target=str(goal), powers={k: str(x) for k, x in terms.items()},
                    active=[k for k, x in terms.items() if x == goal])
    assert 3*t-s == 3*t+s-F(1,2) == 1
    return {str(a): at(a) for a in (F(2,5), F(5,12))}


def shell_costs():
    """Exact powers in (A). At a=1/2 this does not account for any logs."""
    def at(a):
        t = F(1, 2)
        goal, v, w = a+t, 3*a, 4*a
        assert t <= v and t >= a
        short = {
            'short_orbit': w-2*a, 'low_count': a, 'endpoint_chart': v-a,
            'endpoint_net': 3*a/2, 'short_cubic': w-1, 'short_background': w-2*a,
            'harmonic_cross': v-a, 'low_price': v-a, 'scalar_mass': v-2*a,
        }
        long = {
            'bridge_holonomies': 1+v-2*a-t, 'bridge_chart': t+v-2*a,
            'long_pressure': t+v-2*a, 'bridge_remainder': t+v-1,
            'bridge_mean': v-a, 'endpoint_difference': v-t,
        }
        assert max(short.values()) == 2*a <= goal
        assert max(long.values()) == goal
        assert long['bridge_holonomies'] == long['long_pressure']
        return dict(target=str(goal), powers={k: str(x) for k, x in {**short, **long}.items()})
    return {str(a): at(a) for a in (F(1,6), F(5,12), F(49,100), F(1,2))}


def divergence_modes():
    """Check (C), its normalization, and the two different sine bases."""
    worst, sine, decoupling, count = 0., 0., 0., 0
    for m in (2, 3, 6, 15, 32, 47):
        dt = np.diff(np.eye(m+1), axis=0)
        for s in (1/16, 3/8, 1., 1.5, 2.75, 3.4):
            grad = np.vstack((s*np.eye(m+1), dt))
            curl = np.hstack((dt, -s*np.eye(m)))
            a = grad.T@grad
            b = curl@curl.T
            mat = grad@grad.T+curl.T@curl
            block = np.zeros_like(mat)
            block[:m+1, :m+1] = a
            block[m+1:, m+1:] = b
            decoupling = max(decoupling, np.max(abs(block-mat)))
            # Gaussian integral times inverse orbit and two endpoint densities
            # after removing the (2 pi) powers must be exactly 1/s.
            logdet = lambda x: np.linalg.slogdet(x)[1]
            err = -.5*logdet(mat)+logdet(a)-2*np.log(s)+np.log(s)
            worst = max(worst, abs(err))
            for matrix in (a[1:-1,1:-1], b):
                dim = len(matrix)
                grid = np.arange(1, dim+1)
                tau = np.pi*grid/(dim+1)
                q = np.sqrt(2/(dim+1))*np.sin(np.outer(grid,tau))
                lam = s*s+4*np.sin(tau/2)**2
                sine = max(sine, np.max(abs(matrix@q-q*lam)),
                           np.max(abs(q.T@q-np.eye(dim))))
            count += 1
    assert worst < 5e-12 and max(sine, decoupling) < 2e-12
    return dict(checked_modes=count, log_det_error=worst, basis_error=sine,
                decoupling_error=decoupling)


def zero_spatial_variance():
    """Regulated Neumann time links and Dirichlet spatial links, long slab."""
    largest = 0.
    for k in (4, 12, 32, 64, 120):
        dt = np.diff(np.eye(k+1), axis=0)
        interior = dt[:,1:-1]
        # Only interior sites enter the lower divergence. The regulator on
        # constant links is k^(-2) times the orthogonal projection J/k.
        spatial = interior.T@interior
        temporal = interior@interior.T+np.ones((k,k))/k**3
        d = np.diag(np.linalg.inv(spatial))
        n = np.diag(np.linalg.inv(temporal))
        t = np.arange(1,k)
        assert max(abs(d-t*(k-t)/k)) < 1e-9
        assert min(n) >= k and max(n) <= 2*k
        largest = max(largest, max(n)/k)
    return dict(maximum_variance_per_tick=largest, tested_durations=5)


def shell_symmetry():
    """Exact sign averages after separate, nonlinear field and curl clips."""
    rng = np.random.default_rng(7519)
    n = 128
    u, v, w, x, y, z, axis = rng.integers(-12, 13, size=(7,n,3))
    def evaluate(a, b, c):
        return np.sum(a*(np.cross(axis,b)+np.cross(b,c)), axis=1)
    base = evaluate(u,v,w)
    total = np.zeros_like(base)
    for signs in itertools.product((-1,1), repeat=3):
        dx = np.clip(x*signs, -3, 3)
        dy = np.clip(y*signs, -5, 5)
        dz = np.clip(z*signs, -5, 5)
        total += evaluate(u+dx, v+dy, w+dz)-base
    assert not np.any(total)
    return dict(increments=n, sign_patterns=8, maximum_absolute_sum=int(max(abs(total))))


def slab_modes():
    """Check the longitudinal trial, projection and integral on nonzero modes."""
    for j in range(2, 80):
        u = [(1-F(t,j))*(1-F(3*t,j-1)) for t in range(j+1)]
        assert sum(u) == u[-1] == 0 and u[0] == 1
    worst, min_ratio, count = 0., 1., 0
    for m in (8, 19, 41):
        dt = np.diff(np.eye(m+1), axis=0)
        for s in (0.0625, .125, .25, .3, .7, 1., 2., 3.4):
            j = max(2, int(np.ceil(1/s)))
            if 2*j > m:
                continue
            grad = np.vstack((s*np.eye(m+1), dt))
            curl = np.hstack((dt, -s*np.eye(m)))
            proj = grad@np.linalg.solve(grad.T@grad, grad.T)
            precision = curl.T@curl+proj
            assert np.max(abs(curl@grad)) < 1e-14
            min_ratio = min(min_ratio, np.linalg.eigvalsh(precision)[0]/(s*s))
            # Integrate longitudinal endpoints too. Using a_t=s h_t, B=dh+eta
            # gives det M = det(grad'*grad) / s^2 for one real spatial mode.
            check = np.linalg.slogdet(precision)[1]-np.linalg.slogdet(grad.T@grad)[1]+2*np.log(s)
            worst = max(worst, abs(check))
            a = np.zeros(m+1)
            v = np.arange(j+1)
            a[:j+1] = (1-v/j)*(1-3*v/(j-1))
            z = np.r_[a,s*np.cumsum(a)[:-1]]
            assert np.max(abs(grad.T@z)) < 1e-12
            # Use the cheaper zero-interior trial on stiff modes instead of
            # forcing a two-layer divergence-free pulse for all frequencies.
            pulse_cost = np.linalg.norm(curl@z)**2
            endpoint_cost = precision[0, 0]
            assert (pulse_cost if s < .5 else endpoint_cost) < 16*s
            count += 1
    assert worst < 1e-10 and min_ratio >= .08
    return dict(checked_modes=count, determinant_error=worst, coercivity_ratio=min_ratio)


def spectral_products():
    worst = 0.
    for n in (4, 6, 8, 12):
        p = 4*np.sin(np.arange(n)*np.pi/n)**2
        lam = p[:, None, None]+p[None, :, None]+p[None, None, :]
        w = 2*np.arcsinh(np.sqrt(lam.ravel()[1:])/2)
        prod = lam[..., None]+p
        prod[0, 0, 0, 0] = 1
        analytic = 2*np.log(n)+n*w.sum()+2*np.log1p(-np.exp(-n*w)).sum()
        worst = max(worst, abs(np.log(prod).sum()-analytic)/n**4)
    assert worst < 2e-13
    return worst


def pinned_chart():
    # A 3^3 periodic spatial cross-section and four ticks, scalar color.
    b, m = 3, 4
    coords = list(itertools.product(range(b), repeat=3))
    idx = {key:i for i,key in enumerate(itertools.product(range(1,m),coords))}
    rows = []
    for t, x in itertools.product(range(m), coords):
        dest = [(t+1,x)]
        if t:
            dest.extend((t,x[:i]+((x[i]+1)%b,)+x[i+1:]) for i in range(3))
        for j in dest:
            row = np.zeros(len(idx))
            if t:
                row[idx[t,x]] = -1
            if j in idx:
                row[idx[j]] = 1
            rows.append(row)
    d = np.stack(rows)
    pins = [0, 7, 16, 31, 51, 68, 72]
    free = [i for i in range(len(idx)) if i not in pins]
    df = d[:, free]
    # Dirichlet harmonic extension with each pin vector a column.
    ext = np.eye(len(idx))[:, pins]
    ext[free] = -np.linalg.solve(df.T@df, df.T@d@ext)
    assert np.max(abs(ext)) <= 1+1e-13
    err = float(np.max(abs(df.T@d@ext)))
    basis = np.linalg.qr(d, mode='complete')[0][:, len(idx):]
    jac = np.column_stack([basis, d@ext, df])
    diff = abs(np.linalg.slogdet(jac)[1]-.5*np.linalg.slogdet(d.T@d)[1])
    assert max(diff, err) < 2e-12
    return dict(rows=len(rows), pins=len(pins), orthogonality_error=err, log_jacobian_error=diff)


def mul(x, y):
    return np.r_[x[0]*y[0]-x[1:]@y[1:], x[0]*y[1:]+y[0]*x[1:]+np.cross(x[1:], y[1:])]


def expq(y):
    n = np.linalg.norm(y)
    return np.r_[np.cos(n), np.sinc(n/np.pi)*y]


def inv(x):
    return x*np.array([1, -1, -1, -1])


def moving_reference():
    rng = np.random.default_rng(812)
    n, ticks = 7, 11
    axis = np.array([0., 0., 1.])
    worst = drift = 0.
    for bits in itertools.product((0, 1), repeat=3):
        beta = np.pi*np.array(bits)
        def gauge(x):
            return expq(-axis*(beta@x)/n)
        for i in range(3):
            a = rng.normal(size=3)
            a /= np.linalg.norm(a)
            for value in (0, 2, n-1):
                x = np.array([1, 2, 3])
                x[i] = value
                y = x.copy()
                y[i] = (value+1) % n
                g = gauge(x)
                seam = -1 if value == n-1 and bits[i] else 1
                adj = mul(mul(g, np.r_[0., a]), inv(g))[1:]
                prev = None
                for t in range(ticks+1):
                    left = mul(mul(g, seam*expq(t*a/(ticks*n))), inv(gauge(y)))
                    right = mul(expq(t*adj/(ticks*n)), expq(axis*beta[i]/n))
                    worst = max(worst, np.linalg.norm(left-right))
                    if prev is not None:
                        drift = max(drift, np.linalg.norm(mul(left, inv(prev))-expq(adj/(ticks*n))))
                    prev = left
    assert max(worst, drift) < 2e-13
    return dict(sign_choices=8, seam_error=worst, time_face_error=drift)


def two_times():
    rng = np.random.default_rng(617)
    x = rng.random((27, 22))
    # Test both branches in §8 on positive kernels with a tunable holding rate.
    fast = x@x.T+550*np.eye(len(x))
    vals = np.linalg.eigvalsh(fast)
    q_fast = vals[-2]/vals[-1]
    assert q_fast**3 <= .9 and 1-q_fast >= .1/3
    t = x@x.T+8000*np.eye(len(x))
    val, vec = np.linalg.eigh(t)
    p, q = t/val[-1], val[-2]/val[-1]
    h, psi = abs(vec[:, -1]), vec[:, -2]
    k, m = 8, 3
    short, long = np.linalg.matrix_power(p, m), np.linalg.matrix_power(p, k)
    assert q**m > .9
    ratio = psi/h
    form = .5*np.sum(long*np.outer(h,h)*(ratio[:,None]-ratio[None,:])**2)
    err = abs(float(form)-(1-q**k))
    assert err < 1e-12
    g = np.sqrt(np.diag(short))
    loss = max(0., np.log(np.max(np.outer(g,g)/long)))
    assert np.all(short <= np.outer(g,g)+1.e-14)
    assert g@g <= np.exp(loss)+1e-10
    assert 1-q >= .98*np.exp(-4*loss)/(4*k)
    return dict(m=m, k=k, fast_short_ratio=q_fast**m, slow_short_ratio=q**m, dirichlet_error=err)


def run():
    return dict(exponents=powers(), periodic_exponents=periodic_costs(),
                shell_exponents=shell_costs(),
                checks=dict(slab=slab_modes(), divergence=divergence_modes(),
                clipped_shell=shell_symmetry(), long_variance=zero_spatial_variance(),
                periodic_error_per_site=spectral_products(),
                pinned=pinned_chart(), moving=moving_reference(), spectral=two_times()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable all checks.')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true')
    report = json.dumps(run(), indent=2, allow_nan=False)+'\n'
    if ap.parse_args().write:
        OUT.write_text(report)
    print(report, end='')
