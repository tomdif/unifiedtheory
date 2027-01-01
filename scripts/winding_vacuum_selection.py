#!/usr/bin/env python3
"""Check the finite return-filtered transfer and the fermion extension.

See WINDING_VACUUM_SELECTION.md. Read-only unless --write is passed.
"""
if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')

import os
for name in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[name] = '1'

import argparse
import itertools
import json
import math
from pathlib import Path
from fractions import Fraction as F
from free_shape_bridge import exact_table

import numpy as np

from conserved_flux_shapes import G, arm, arm_spectrum, moment, temporal

OUTPUT = Path(__file__).resolve().parents[1] / 'data' / 'winding_vacuum_selection.json'
J = 3.
C = .5 * .5 * .2**2 / 2
D = 2 * J * (math.sqrt(2) - 1)


def ring(fermion, twist):
    """Full Fock space. Drop the Jordan-Wigner strings for hard-core bosons."""
    size = 16
    lower = np.zeros((4, size, size))
    for j in range(4):
        bit = 1 << j
        for m in range(size):
            if m & bit:
                left = bin(m & (bit - 1)).count('1') if fermion else 0
                lower[j, m - bit, m] = (-1)**left
    h = np.zeros((size, size))
    for j in range(4):
        hop = lower[j].T @ lower[(j + 1) % 4]
        bond = J * (np.eye(size) - (twist if j == 3 else 1) * (hop + hop.T))
        assert np.linalg.eigvalsh(bond)[0] >= -1e-13
        h += bond
    levels = np.linalg.eigvalsh(h)
    if fermion:
        # Independent one-particle Fourier diagonalization with all occupations.
        eps = [-2 * J * math.cos((2*k + int(twist < 0)) * math.pi/4) for k in range(4)]
        fock = sorted(4*J + np.dot(eps, bits)
                      for bits in itertools.product((0, 1), repeat=4))
        np.testing.assert_allclose(levels, fock, atol=1e-13, rtol=0)
    n = np.array([bin(m).count('1') for m in range(size)])
    occupied = []
    for j in range(5):
        block = h[n == j, :][:, n == j]
        if np.linalg.eigvalsh(block)[0] < levels[0] + 1e-10:
            occupied.append(j)
    first = np.flatnonzero(levels > levels[0] + 1e-10)[0]
    return dict(energy=float(levels[0]), degeneracy=int(first),
                particle_numbers=occupied, gap=float(levels[first] - levels[0]),
                free_energy_beta_one=float(-np.log(np.exp(-levels).sum())))


def spectrum():
    f = [ring(True, t) for t in (1, -1)]
    b = [ring(False, t) for t in (1, -1)]
    assert abs(f[0]['energy'] - f[1]['energy'] - D) < 1e-12
    assert f[1]['particle_numbers'] == [2] and f[1]['degeneracy'] == 1
    assert b[0]['energy'] < b[1]['energy']
    arms = [arm_spectrum(w, 18) for w in range(7)]
    drift = max(abs(arm_spectrum(w, 10)[key] - a[key])
                for w, a in enumerate(arms) for key in ('ground', 'gap'))
    assert drift < 1e-10
    delta = [float(a['ground'] - arms[0]['ground']) for a in arms]
    low, high = 23 * G**2/8, 3 * G**2
    assert all(low*w*w - 1e-11 <= e <= high*w*w + 1e-11 for w, e in enumerate(delta))

    def minimize(rings):
        benefit = rings[0]['energy'] - rings[1]['energy']
        values = sorted((dx + dy - ((x % 2) + (y % 2)) * benefit + 2*C*x*y, x, y)
                        for x, dx in enumerate(delta) for y, dy in enumerate(delta))
        return dict(value=values[0][0], magnitudes=list(values[0][1:]),
                    next_infimum_difference=values[1][0] - values[0][0])

    # Half-line inequality after imposing psi(0)=0 and an independent Rayleigh trial.
    h = 1 / (2*G**2)
    diag = lambda k: G**2*(2*k*k-k+3) + 2*h
    lower = min(diag(1) - h/4, diag(2) - 5*h, diag(3) - 2*h)
    trial = (4*diag(-1) + 36*diag(0) + 9*diag(1) - 60*h) / 49
    assert lower > 4 and trial < 3 and arms[1]['gap'] > lower - trial
    assert .413 < D - high - C < D - delta[1] - C < D - low - C < .5
    center = sorted((d - (w % 2)*D + C*w*w, w) for w, d in enumerate(delta))
    assert [w for _, w in center[:2]] == [1, 0]
    assert minimize(f)['magnitudes'] == [1, 1] and minimize(b)['magnitudes'] == [0, 0]
    return dict(g=G, hopping=J, marker_coefficient=C, fermions=f, hard_core_bosons=b,
                ring_order=['periodic', 'antiperiodic'], odd_benefit=D,
                odd_benefit_ring_only_beta_one=f[0]['free_energy_beta_one']-f[1]['free_energy_beta_one'],
                arm_unit_excess=delta[1], gauge_cutoff_drift_10_18=drift,
                shape_infima_fermions=minimize(f), shape_infima_bosons=minimize(b),
                gauge_trial=trial, half_line_lower=lower, unit_gauge_gap=arms[1]['gap'],
                gap_center=D - delta[1] - C, gap_center_bounds=[D - high - C, D - low - C])


def clock(M):
    step = 2 * G**2 * moment(M, 1)**4
    _, _, ell = temporal(step, 3)
    return dict(hops=M, step=step, y=G*math.sqrt(step), unit_upper=6*ell[1], triple_lower=ell[3],
                margin=min(D, ell[3]) - 6*ell[1] - 2*C)


def closed_trace(M, N, cut):
    """Contract all 18 links with two return labels held fixed over N time slices.

    Include charged vertices, including the shared origin. The cutoff is on
    each of the 16 free links. Each index represents a periodic time history.
    """
    step = clock(M)['step']
    mu = temporal(step, cut)[0]
    b = np.array([moment(M, i) for i in range(4*cut + 3)])
    histories = np.array(list(itertools.product(range(-cut, cut+1), repeat=N)))
    totals = np.array(list(itertools.product(range(-2*cut, 2*cut+1), repeat=N)))
    weight = np.prod(mu[abs(histories)] * b[abs(histories - np.roll(histories, 1, axis=1))], axis=1)

    def kernel(diff):
        return np.prod(b[abs(diff)], axis=-1)

    B = kernel(histories[:, None] - histories[None, :])
    E = kernel(totals[:, None] - histories[None, :])
    # s is the shortcut, a,b,c the bypass, i,j,k,l the returns before w.
    bypass = (weight[:, None] * B) @ (weight[:, None] * B) * weight[None, :]
    sums = histories[:, None] + histories[None, :] + 2*cut
    index = np.ravel_multi_index(np.moveaxis(sums, -1, 0), (4*cut+1,)*N)
    # Histories of s+a and s+c use the same indexing.
    arms = {}
    for w in (0, 1, -1):
        tail = kernel(histories - w)
        for _ in range(3):
            tail = B @ (weight * tail)
        tail = E @ (weight * tail)
        outgoing = weight[:, None] * (tail[index] @ bypass.T)
        arms[w] = mu[abs(w)]**N * np.bincount(index.ravel(), outgoing.ravel(),
                                               minlength=len(totals))
    if N == 1 and cut == 1:
        # Compare with direct enumeration using the actual incidence matrix.
        inc = np.zeros((8, 9), dtype=int)
        for j, (u, v) in enumerate(arm(1)):
            inc[u, j], inc[v, j] = 1, -1
        for w in arms:
            states = np.array([z + (w,) for z in itertools.product(range(-1, 2), repeat=8)])
            density = np.prod(mu[abs(states)], axis=1)*np.prod(b[abs(states @ inc[1:].T)], axis=1)
            q = states[:, 0]+states[:, 1]
            np.testing.assert_allclose(arms[w], np.bincount(q+2, density), atol=1e-12, rtol=1e-12)

    def trace(i, j):
        return float(arms[i] @ kernel(totals[:, None] + totals[None, :] - i - j) @ arms[j])

    zero = trace(0, 0)
    one, same, opposite = [trace(*pair)/zero for pair in [(1, 0), (1, 1), (1, -1)]]
    # Numerical diagnostics. Hard truncation need not preserve the exact inequalities.
    assert one < mu[1]**N and same <= opposite + 1e-12 and opposite < mu[1]**(2*N)
    assert one**2 <= opposite + 1e-12
    return dict(hops=M, slices=N, cutoff=cut, one=one, same=same, opposite=opposite,
                opposite_upper=mu[1]**(2*N), opposite_lower=mu[1]**(12*N))


def free_eight_moments():
    """Rational endpoint enclosures via the existing zeta formula."""
    base = exact_table(8)
    floor = 10**35
    zlo, zhi = base['Z']
    assert 0 < zlo < zhi < 1 and 38 < 64/(5*zhi) < 64/(5*zlo) < 39
    lo, hi = [F(1), base['r'][0]], [F(1), base['r'][1]]
    for j in range(2, 180):
        # sum of ninth powers on every other integer, zero at j=0,1
        u = (64*j**10 - 960*j**8 + 6272*j**6 - 19840*j**4 + 24384*j**2)//5
        u -= 1984*(j % 2)
        assert u == 256*sum(i**9 for i in range(j-1, 0, -2))
        lo.append((u/zhi + int(j % 2 == 0))/(j*j - 1)**8)
        hi.append((u/zlo + int(j % 2 == 0))/(j*j - 1)**8)
    return ([F(math.floor(t*floor), floor) for t in lo],
            [F(math.ceil(t*floor), floor) for t in hi])


def angular_certificate(lo, hi):
    """Verify positivity of the duplicated angular kernel for the free driver."""
    # For j>=8 use (1-15/j^2)*C/j^6 <= b_j <= C/j^6, C<39.
    # The same estimate at j=6,7 follows from the exact polynomial.
    for j in (6, 7):
        assert lo[j]*j**6 >= 38*(1-F(15, j*j)) and hi[j]*j**6 < 39
    last = len(hi)-1
    # Integral bound on all remaining positive moments.
    s = [sum(j**k*hi[j] for j in range(1, last+1)) + F(39, (5-k)*last**(5-k))
         for k in range(3)]
    assert 1 + 2*s[0] < F(12, 5) and s[1] < F(9, 10)
    assert lo[1] > 4*hi[2]
    toeplitz = 1 - 2*hi[1] + 2*lo[2] - 2*(s[0]-hi[1]-hi[2])
    assert toeplitz > F(1, 10)
    assert 2*(16*s[0]+3*s[2])/48**2 < F(1, 50)
    assert min(lo[:6]) > F(18, 10000)
    assert F(39*3**6, 24**6) < 4*F(95, 100)*F(18, 10000)
    # A rational Gram witness for the two normalized finite heads.
    size, scale = 88, 10**8
    residuals = []
    for p in (0, 1):
        h = np.zeros((size, size))
        for i in range(size):
            for j in range(i+1):
                t, a, b = i+j+p, 2*i+p, 2*j+p
                assert hi[t]**2 <= 4*lo[a]*lo[b]
                v = round(scale*float(lo[t]*lo[i-j])/math.sqrt(float(lo[a]*lo[b])))
                # Verify the proposed coefficient to within one scale unit.
                assert max(0, v-1)**2*hi[a]*hi[b] <= (scale*lo[t]*lo[i-j])**2
                assert (scale*hi[t]*hi[i-j])**2 <= (v+1)**2*lo[a]*lo[b]
                h[i, j] = h[j, i] = v
        # The integer witness and residual are checked independently of the proposal.
        h = h.astype(np.int64)
        target = h - np.eye(size, dtype=np.int64)*(8*scale//100)
        L = np.rint(np.linalg.cholesky(target/scale)*scale).astype(np.int64)
        assert abs(L).max() <= scale and abs(target).max() <= 2*scale
        assert (size+2)*scale**2 < 2**63
        error = target*scale - L@L.T
        worst = max(sum(abs(int(x)) for x in row) for row in error) + size*scale
        assert 1000*worst < scale**2
        residuals.append(worst)
    return dict(head_size=size, window=64, witness_scale=scale,
                residual_numerators=residuals, residual_denominator=scale**2)


def strip_certificate(lo, hi):
    """Five free links after the Ginibre deletion. Certify both Perron bounds."""
    g = F(83, 100)
    root = F(141421356237, 10**11)
    assert root**2 < 2 < (root+F(1, 10**11))**2
    rlo = 1-(root+F(1, 10**11))*g*g*hi[1]**2
    rhi = 1-root*g*g*lo[1]**2
    assert 0 < rlo < rhi < 1

    def mu(r, n):
        return r**n*(1+n*(1-r*r)/(1+r*r))

    assert F(112, 1000) < 2*g*g*lo[1]**4 < 2*g*g*hi[1]**4 < F(113, 1000)
    assert mu(rlo, 1) > F(949, 1000) and mu(rhi, 3) < F(732, 1000)
    z = F(235, 100)*F(112, 1000)
    assert F(949*218, 1000*269)*(1+z+z*z/2+z**3/6) > 1
    u = F(268, 1000)
    assert u+u*u/2 > F(268, 100)*F(113, 1000)

    # If any current reaches 5 in the zero block, both paths to zero
    # have cumulative variation at least 5. Bound each by independently
    # distributing five units over its length.
    assert all(hi[j+1] < lo[j] for j in range(8))
    assert F(39, 9**6) < lo[5]

    def path(length, distance):
        if length == 1:
            return hi[distance]
        return max(hi[i]*path(length-1, distance-i) for i in range(distance+1))

    outside = max(path(j, 5)*path(6-j, 5) for j in range(1, 6))
    assert outside*F(12, 5)**5 < F(7, 1000)

    # Integer arithmetic in units of 1/S. The transfer action uses
    # five nine-term contractions. Check all overflow bounds before use.
    S = 10**9
    k = np.arange(-4, 5)
    idx = np.indices((9,)*5) - 4
    bounds = {}
    for w in (0, 1):
        def qarray(vals, upper):
            fn = math.ceil if upper else math.floor
            return np.array([fn(x*S) for x in vals], dtype=np.int64)

        def weights(upper):
            b = qarray(hi[:9] if upper else lo[:9], upper)
            m = qarray([mu(rhi if upper else rlo, j) for j in range(5)], upper)
            assert max(b.max(), m.max()) <= S and min(b.min(), m.min()) >= 0
            factors = list(m[abs(idx)]) + list(b[abs(np.diff(idx, axis=0))])
            factors += [b[abs(idx[0]-w)], b[abs(idx[-1]-w)]]
            v = factors[0]
            for a in factors[1:]:
                v = (v*a + (S-1 if upper else 0))//S
            return v, b[abs(k[:, None]-k)]

        def contract(v, B, rounding=None):
            for _ in range(5):
                if rounding is not None:
                    assert 9*S*int(v.max())+S < 2**63
                v = np.tensordot(v, B, axes=(0, 0))
                if rounding is not None:
                    v = (v+rounding)//S
            return v

        K, B = weights(True)
        v = np.ones(K.shape)
        for _ in range(45):
            v = contract(v*(K/S), B/S)
            v /= v.max()
        a = np.maximum(100000, np.rint(v*10**8).astype(np.int64))
        assert 0 < a.min() <= a.max() <= 10**8
        high = (K*a+S-1)//S
        if w == 0:
            out = contract(high, B, S-1)
            assert np.all(100*out <= 268*a)
            bounds['zero_upper'] = 2.69  # including the omitted tail
        else:
            K, B = weights(False)
            low = K*a//S
            out = contract(low, B, 0)
            numerator = sum(int(t)*int(z) for t, z in zip(low.flat, out.flat))
            denominator = sum(int(t)*int(z) for t, z in zip(high.flat, a.flat))
            assert 100*numerator > 218*denominator > 0
            bounds['unit_lower'] = 2.18
    return dict(**bounds, states=9**5, free_arm_upper=2.35,
                triple_lower=2.68, selection_margin_lower=.125)


def eight_hops():
    lo, hi = free_eight_moments()
    # The shape-weighted driver has a different first harmonic.
    from shape_transfer_gap import moments, clock_returns
    lower, upper = moments()
    p, q = [clock_returns(lower, upper, j, 1024)[8] for j in (0, 1)]
    places = 10**6
    weighted = [(q[0]*places//p[1])/places, (1+(q[1]*places//p[0]))/places]
    return dict(free_b1=[math.floor(lo[1]*places)/places, math.ceil(hi[1]*places)/places],
                weighted_b1=weighted, angular=angular_certificate(lo, hi),
                strip=strip_certificate(lo, hi))


def run():
    clocks = [clock(M) for M in (8, 10, 12, 16, 24, 32, 48)]
    assert clocks[0]['margin'] < 0 < min(z['margin'] for z in clocks[1:])
    traces = [closed_trace(8, n, k) for n, k in
              [(1, 1), (1, 4), (1, 8), (1, 16), (2, 3), (2, 5), (2, 7)]]
    return dict(spectrum=spectrum(), clocks=clocks, traces=traces, eight=eight_hops())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    options = parser.parse_args()
    result = json.dumps(run(), indent=2, allow_nan=False) + '\n'
    if options.write:
        OUTPUT.write_text(result)
    print(result, end='')
