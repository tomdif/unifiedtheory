#!/usr/bin/env python3
"""Algebra diagnostics for the ordered joint physical-time construction.

The positive finite transfer models below test reflection/time identities;
they are NOT the accepted nonlinear RG or a stationary-chain substitute
for the note's original-torus, mesh-first continuum proof. The normalized
SU2 noise parameter checks use the actual final-output penalty density.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
from fractions import Fraction as F
from pathlib import Path
import json
import numpy as np
import sympy as sp
from scipy.special import roots_jacobi, iv

ROOT = Path(__file__).resolve().parents[1]


def halo_case(start, block_sizes, delta):
    a = [F(1)]
    for L in block_sizes:
        assert L >= 3 and L % 2 == 1
        a.append(a[-1] / L)
    # Worst allowed increase of J; faster increases are never used.
    J = [start + j for j in range(len(a))]
    H = [a[j]*(F(3, 2)*(J[j]+4)+F(3, 4)) for j in range(len(a))]
    h = [a[j]*(J[j]+4) for j in range(len(block_sizes))]
    for j in range(len(block_sizes)):
        assert H[j] >= h[j]+H[j+1]
        assert a[j] / a[-1] == int(a[j] / a[-1])
        assert int(a[j] / a[-1]) % 2 == 1
    for j in range(len(block_sizes)):
        for k in range(j+1, len(a)):
            assert H[j]-sum(h[j:k], F()) >= H[k]
            # Fine approximant's support has the original positive slack.
            pulled_min = H[j]+delta-sum(h[j:k], F())
            assert pulled_min >= H[k]+delta
    k = next(i for i, ai in enumerate(a) if ai < delta)
    assert H[k]+delta-a[k] > H[k]
    return dict(kind='exact_halo_slack_and_odd_clock', start_J=start,
                blocks=block_sizes, excess_margin=str(delta),
                backward_shift_level=k, final_spacing=str(a[-1]))


def shift(poly, n):
    return {tuple(t+n for t in word): c for word, c in poly.items()}


def reflect(poly):
    return {tuple(-t for t in word): c for word, c in poly.items()}


def expectation(word, P, period=None):
    # Exact original ring weight prod P(x_t,x_(t+1)), normalized by tr(P^T),
    # or the infinite stationary transfer diagnostic with uniform pi.
    counts = {}
    for t in word:
        if period is not None:
            t %= period
        counts[t] = counts.get(t, 0)+1
    times = sorted(t for t, count in counts.items() if count % 2)
    if not times:
        return sp.S.One
    Z = sp.diag(1, -1)
    if period is not None:
        M = Z
        for t, u in zip(times, times[1:]):
            M = M*(P**(u-t))*Z
        M = M*P**(period+times[0]-times[-1])
        return sp.factor(sp.trace(M)/sp.trace(P**period))
    M = sp.Matrix([[sp.Rational(1, 2), sp.Rational(1, 2)]])*Z
    for t, u in zip(times, times[1:]):
        M = M*(P**(u-t))*Z
    return sp.factor((M*sp.ones(2, 1))[0])


def bilinear(f, g, P, period):
    return sum(c*d*expectation(w+v, P, period)
               for w, c in reflect(f).items() for v, d in g.items())


def gram_shift(fs, P, period, n):
    return sp.Matrix([[bilinear(f, shift(g, n), P, period)
                       for g in fs] for f in fs])


def psd(M, tol=2e-12):
    assert M == M.T
    values = np.linalg.eigvalsh(np.array(M, dtype=float))
    assert values.min() >= -tol, values
    return float(values.min())


def reflection_case(q, step):
    P = sp.Matrix([[1+q, 1-q], [1-q, 1+q]])/2
    fs = [{(1,): 1}, {(2,): 1}, {(1, 2): 1}, {(1,): 1, (2,): 2}]
    period = 16
    assert period > 2*(2+step)
    G = gram_shift(fs, P, period, 0)
    L = gram_shift(fs, P, period, step)
    psd(G); psd(L)
    null = sp.Matrix([-1, -2, 0, 1])
    assert G*null == sp.zeros(4, 1) and L*null == sp.zeros(4, 1)
    for f in fs:
        for g in fs:
            assert bilinear(shift(f, step), shift(g, step), P, period) == \
                   bilinear(f, shift(g, 2*step), P, period)
    # The contraction check is in the separate exact stationary MODEL,
    # not inferred for a finite torus or used to establish the continuum.
    Ginf = gram_shift(fs, P, None, 0)
    G2inf = gram_shift(fs, P, None, 2*step)
    psd(Ginf-G2inf)
    assert Ginf*null == sp.zeros(4, 1)
    for n in (1, 2, 4):
        dn2 = bilinear(fs[0], shift(fs[0], 2*n*step), P, None)
        d0sq = bilinear(fs[0], fs[0], P, None)
        d2n2 = bilinear(fs[0], shift(fs[0], 4*n*step), P, None)
        assert dn2**2 <= d0sq*d2n2
    return dict(kind='exact_ring_site_and_link_RP', q=str(q), step=step,
                period=period, original_ring_normalizer=str(sp.trace(P**period)),
                null_descent_and_translation_identity=True,
                separate_stationary_model_doubling_checked=True,
                not_an_accepted_RG_or_continuum_simulation=True)


def noise_case(t, s):
    x, w = roots_jacobi(100, .5, .5)
    w /= w.sum()
    xx = np.stack(np.meshgrid(x, x, indexing='ij'), axis=-1)
    ww = w[:, None]*w[None, :]
    def kernel(par, input_value):
        # A shared latent tag and a discontinuous input branch are retained.
        branch = 1 if input_value >= 0 else -1
        centers = np.array([[branch, 1], [-branch, -1], [1, -branch]])
        weights = np.array([.2, .3, .5]) if input_value < .4 else np.array([.6, .1, .3])
        z = 2*iv(1, par)/par
        terms = np.exp(par*np.einsum('xyb,kb->xyk', xx, centers))/z**2
        return np.einsum('xyk,k->xy', terms, weights)
    differences = []
    for u in (-1., -1e-12, 0., .399999, .4, 1.):
        kt, ks = kernel(t, u), kernel(s, u)
        assert abs(np.sum(ww*kt)-1) < 3e-13
        assert abs(np.sum(ww*ks)-1) < 3e-13
        diff = float(np.sum(ww*np.abs(kt-ks)))
        assert diff <= 4*abs(t-s)+3e-13
        differences.append(diff)
    return dict(kind='actual_normalized_SU2_noise_parameter_continuity',
                t=t, s=s, output_links=2, maximum_L1=max(differences),
                analytic_bound=4*abs(t-s), shared_tags=True,
                discontinuous_input_branches_retained=True)


def spectral_case(energies, levels):
    energies = np.asarray(energies, float)
    a = np.asarray([3.**(-j) for j in range(levels)])
    T = [np.diag(np.exp(-aj*energies)) for aj in a]
    for j in range(levels):
        for k in range(j, levels):
            assert np.max(np.abs(T[j]-np.linalg.matrix_power(T[k], 3**(k-j)))) < 3e-14
    S = np.diag([1., 1., 0., 0.])
    u = np.array([.5, -.8, .6, 1.1])
    psi = S@u
    for t in (.1, .7, 2.3):
        A = np.diag(np.exp(-t*energies)-np.exp(-2*t*energies))
        assert psi@A@psi <= u@A@u+1e-15
        assert np.max(np.abs(S@A-A@S)) == 0
    reconstructed = -np.log(np.diag(T[0]))
    assert np.max(np.abs(reconstructed-energies)) < 2e-15
    return dict(kind='compatible_positive_roots_and_projected_physical_clock',
                energies=energies.tolist(), levels=levels,
                reducing_source_dimension=2, extra_joint_dimension=2,
                dyadic_projection_inequality=True)


def null_kernel_case():
    # Without the finer shifted-back approximation argument, positivity
    # and an injective SOURCE restriction alone leave an instantaneous null.
    T = np.diag([1., .6, 0.])
    S = np.diag([1., 1., 0.])
    roots = [np.diag([1., .6**(3.**(-m)), 0.]) for m in range(8)]
    for m in range(7):
        assert np.max(np.abs(np.linalg.matrix_power(roots[m+1], 3)-roots[m])) < 1e-15
    z = np.array([0., 0., 1.])
    assert np.linalg.norm(roots[-1]@z-z) == 1
    assert np.linalg.norm(S@z) == 0
    return dict(kind='necessity_of_common_kernel_elimination',
                positive_compatible_roots_are_not_enough=True,
                source_restriction_injective=True,
                missing_direction_cannot_be_approximated_by_shifted_ranges=True)


def reconstruction_case(raw):
    raw = np.asarray(raw, float)
    Phi = np.array([1., 0.])
    S = np.diag([1., 0.])
    coefficient = (raw@Phi)/(raw@raw)
    best = coefficient*raw
    joint = np.linalg.norm(Phi-best)**2
    projected_same = np.linalg.norm(Phi-S@best)**2
    ghost = np.linalg.norm((np.eye(2)-S)@best)**2
    assert abs(joint-projected_same-ghost) < 1e-15
    assert joint > 0 and np.linalg.norm(Phi-S@(raw/raw[0])) < 1e-15
    return dict(kind='joint_vs_projected_reconstruction', raw=raw.tolist(),
                best_joint_error_squared=joint, best_projected_error_squared=0.,
                same_combination_orthogonal_error_split=True)


def main():
    cases = []
    for start, blocks, delta in [
        (0, [3]*6, F(1, 20)), (3, [5, 3, 7, 3], F(1, 100)),
        (12, [3, 9, 3, 5, 3], F(1, 1000)),
        (51, [7, 5, 3, 3, 3], F(1, 500))]:
        cases.append(halo_case(start, blocks, delta))
    for q, step in [(sp.Rational(1, 5), 1), (sp.Rational(1, 2), 3),
                    (sp.Rational(4, 5), 1), (sp.Rational(9, 10), 3)]:
        cases.append(reflection_case(q, step))
    for t, s in [(.2, .31), (1., 1.04), (6., 6.02)]:
        cases.append(noise_case(t, s))
    for es in ([0., .2, .7, 1.1], [0., 0., .4, 1.2], [0., .001, .1, 2.]):
        cases.append(spectral_case(es, 5))
    cases.append(null_kernel_case())
    for raw in ([1., 1.], [1., 3.]):
        cases.append(reconstruction_case(raw))
    result = dict(status='PASS', high_level_cases=len(cases), cases=cases,
                  scope='Finite algebra diagnostics; actual limiting theorem is analytical.')
    path = ROOT/'tmp/ym-joint-physical-time-limit-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_cases=len(cases), output=str(path))))


if __name__ == '__main__':
    main()
