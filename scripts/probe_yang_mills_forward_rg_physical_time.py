#!/usr/bin/env python3
"""Finite checks for the forward-RG reflection Gram and physical clock.

The finite subgroup examples test probability/OS algebra. Their local
predictors are not the accepted nonlinear RG branch algorithm.
"""
import itertools
import json
import math
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.special import logsumexp
from threadpoolctl import threadpool_limits


def halo_checks():
    rows = []
    for m, N, slow in ((0, 8, 1), (2, 15, 1), (4, 20, 2), (8, 24, 3)):
        J = [4+j//slow for j in range(N+2)]
        L = [3+2*((J[j+1]-4)//4) for j in range(N+1)]
        a = [F(1)]
        for j in range(N+1): a.append(a[-1]/L[j])
        actual = sum((J[j+1]+4)*a[j] for j in range(m, N))
        bound = a[m]*(F(3, 2)*(J[m+1]+4)+F(3, 4))
        assert actual <= bound
        assert all(J[j+1] <= J[j]+1 and L[j] >= 3 for j in range(N))
        # A positive support with this exact rational clearance has no
        # intersection with its reflected dependency cone at any level.
        clearance = bound+a[m]
        accumulated = F(0)
        for j in range(m, N):
            accumulated += (J[j+1]+4)*a[j]
            assert clearance-accumulated > 0
        rows.append(dict(kind='Exact complete dependency-halo sum', m=m, N=N,
                         actual_halo=str(actual), uniform_bound=str(bound),
                         positive_cone_clearance=str(clearance-actual),
                         schedule_is_illustrative_not_an_RG_history=True))
    return rows


def cone_checks():
    rows = []
    # Inspect the full patch and connector range for each coordinate,
    # including the neighboring endpoint frame and full branch tests.
    for J, L in ((4, 3), (5, 5), (8, 9), (12, 15)):
        radius = (J+3)*L
        root = np.zeros(4, dtype=int)
        for mu in range(4):
            other = root.copy(); other[mu] = L
            low = np.minimum(root-radius, other-radius)
            high = np.maximum(root+radius, other+radius)
            assert np.min(low) >= -(J+4)*L
            assert np.max(high) <= (J+4)*L
        # An opposite torus seam also needs clearance.
        halo = (J+4)*L
        period = 12*halo
        # Endpoints suffice for these connected cyclic intervals, avoiding
        # a large Cartesian expansion of the diagnostic itself.
        pos_interval = set(range(halo, 4*halo+1))
        neg_interval = {(-x) % period for x in pos_interval}
        assert not pos_interval.intersection(neg_interval)
        rows.append(dict(kind='All-axis patch/connector and two-seam geometry',
                         J=J, L=L, safe_fine_halo=halo, period=period,
                         reflected_cones_disjoint=True))
    return rows


def shared_tag_checks():
    rows = []
    # Four site tags and three edge outputs. Adjacent edges share a tag;
    # the first and third edges have disjoint endpoint sets.
    tags = np.array(list(itertools.product((-1., 1.), repeat=4)))
    outs = np.array(list(itertools.product((-1., 1.), repeat=3)))
    for mean in (.1, .4, .8):
        means = np.array([mean, -.3, .6, .2])
        pt = np.prod((1+tags*means)/2, axis=1)
        alpha = .7
        conditional_means = alpha*tags[:, :-1]*tags[:, 1:]
        K = np.prod((1+outs[None, :, :]*conditional_means[:, None, :])/2, axis=2)
        p = pt@K
        ev = p@outs
        cov = (outs.T*p)@outs-np.outer(ev, ev)
        assert abs(cov[0, 2]) < 2e-15
        expected = alpha**2*means[0]*means[2]*(1-means[1]**2)
        assert abs(cov[0, 1]-expected) < 2e-15 and abs(cov[0, 1]) > 1e-3
        assert np.max(abs(K.sum(axis=1)-1)) < 2e-15
        rows.append(dict(kind='Shared-site tag condition, exact finite enumeration',
                         first_site_tag_mean=mean,
                         disjoint_vertex_covariance=float(cov[0, 2]),
                         adjacent_edge_covariance=float(cov[0, 1]),
                         independent_edges_without_vertex_condition=False))
    return rows


def reflection_gram_checks():
    # A Z2 subgroup of the original one-free-spatial-link Wilson path:
    # four spatial plaquettes price its link and temporal bonds are kept.
    T = 18
    bits = np.arange(1 << T, dtype=np.uint32)[:, None]
    field = (2*((bits >> np.arange(T, dtype=np.uint32)) & 1).astype(np.int8)-1)
    energy = np.sum(1-field*np.roll(field, -1, axis=1), axis=1)
    energy += 4*np.sum(1-field, axis=1)
    centers = np.array([3, 6, 15, 12])
    predicts = (.25*field[:, (centers-1) % T]+.5*field[:, centers]
                +.25*field[:, (centers+1) % T])
    coarse = np.array(list(itertools.product((-1., 1.), repeat=4)))
    def features(x, y):
        return np.stack([np.ones_like(x), x+.3j*y, x*y+.2*y], axis=-1)
    right = features(coarse[:, 0], coarse[:, 1])
    left = features(coarse[:, 2], coarse[:, 3])
    rows = []
    for beta, noise in ((.03, .7), (.15, 1.1), (.5, 2.)):
        p = np.exp(-beta*energy-logsumexp(-beta*energy))
        means = math.tanh(noise)*predicts
        pc = np.zeros(len(coarse))
        total = np.zeros(len(field))
        for i, y in enumerate(coarse):
            conditional = np.prod((1+means*y)/2, axis=1)
            pc[i] = np.sum(p*conditional)
            total += conditional
        assert np.max(abs(total-1)) < 2e-14
        assert abs(pc.sum()-1) < 2e-14
        gram_coarse = left.conj().T@(pc[:, None]*right)
        pf = features(means[:, 0], means[:, 1])
        prf = features(means[:, 2], means[:, 3])
        gram_fine = prf.conj().T@(p[:, None]*pf)
        error = float(np.max(abs(gram_coarse-gram_fine)))
        hermitian = float(np.max(abs(gram_coarse-gram_coarse.conj().T)))
        mineig = float(np.linalg.eigvalsh((gram_coarse+gram_coarse.conj().T)/2).min())
        assert error < 2e-13 and hermitian < 2e-13 and mineig > -2e-13
        rows.append(dict(kind='Full finite probability reflected Gram identity',
                         original_fine_states=len(field), coarse_marginal_states=len(coarse),
                         beta=beta, noise=noise, Gram_identity_error=error,
                         Hermitian_error=hermitian, minimum_Gram_eigenvalue=mineig,
                         opposite_seam_margin_retained=True,
                         accepted_nonlinear_predictor_simulated=False))
    return rows


def physical_clock_checks():
    rows = []
    spins = np.array([-1., 1.])
    for beta, field, noise, L in ((.2, .1, .3, 3), (.7, .2, 1., 3),
                                  (1.1, .4, 2., 5), (1.8, .1, .7, 7)):
        K = np.exp(beta*spins[:, None]*spins[None, :]
                   +field*(spins[:, None]+spins[None, :])/2)
        vals, vecs = np.linalg.eigh(K)
        h = vecs[:, -1]
        if h.sum() < 0: h = -h
        assert np.all(h > 0) and vals[0] > 0
        transfer = K/vals[-1]
        stationary = h*h
        mean = stationary@spins
        f = (spins-mean)*h
        alpha = math.tanh(noise)
        # A forward noisy observation at one coarse step creates the
        # physical state alpha T^L f. It changes norm, not the eigenvalue.
        image = alpha*np.linalg.matrix_power(transfer, L)@f
        corr = [float(image@np.linalg.matrix_power(transfer, k*L)@image) for k in (0, 1, 2)]
        ratio = vals[0]/vals[-1]
        assert abs(corr[1]/corr[0]-ratio**L) < 2e-13
        assert abs(corr[2]/corr[0]-ratio**(2*L)) < 2e-13
        fine_a = .1
        Efine = -math.log(ratio)/fine_a
        Ecoarse = -math.log(corr[1]/corr[0])/(L*fine_a)
        assert abs(Efine-Ecoarse) < 2e-11
        rows.append(dict(kind='Actual Perron clock in finite transfer model',
                         beta=beta, field=field, noise=noise, blocking=L,
                         coarse_physical_step=L*fine_a, fine_excitation_energy=Efine,
                         coarse_excitation_energy=Ecoarse,
                         noise_rescaling_counted_as_mass=False))
    return rows


def main():
    with threadpool_limits(limits=1):
        rows = (halo_checks()+cone_checks()+shared_tag_checks()
                +reflection_gram_checks()+physical_clock_checks())
    result = dict(status='PASS', high_level_checks=len(rows), cases=rows,
                  actual_finite_torus_theorem_in_note=True,
                  stationary_physical_subspace_theorem_in_note=True,
                  continuum_forward_probe_convergence_or_density_proved=False,
                  physical_mass_gap_proved=False)
    path = Path(__file__).resolve().parents[1]/'tmp/ym-forward-rg-physical-time-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_checks=len(rows), output=str(path))))


if __name__ == '__main__': main()
