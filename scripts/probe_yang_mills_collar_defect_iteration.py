#!/usr/bin/env python3
"""Exact conditional filter algebra and pinned Wilson scale diagnostics.

Finite center-valued Wilson cells diagnose projection identities only.
They do not replace the analytical continuous-Wilson estimates.
"""
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from scipy import linalg
from scipy.special import eval_chebyu
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_physical_sector import cell_data
from probe_yang_mills_swarm_local_innovation_sweep import conditional_projection
from probe_yang_mills_gauge_covariant_collar import forest, geometry

RNG = np.random.default_rng(20261116171)


def polynomial_filter(S, k):
    eigen, vectors = linalg.eigh(S)
    assert eigen[0] > -3e-13 and eigen[-1] < 1+3e-13
    s = np.clip(eigen, 0., 1.)
    # Preserve the exact common conditional kernel against roundoff at1.
    s[np.abs(s-1) < 2e-13] = 1.
    p = s*eval_chebyu(k-1, 2*s-1)/k
    F = (vectors*(p*p))@vectors.T
    return F


def model(beta):
    indices, spins, loops, score, perms, G = cell_data()
    mass = np.exp(beta*(score-score.max())); mass /= mass.sum()
    omega = np.sqrt(mass); I = np.eye(len(mass))
    Q = [conditional_projection(indices, mass, (i,)) for i in range(8)]
    H = 8*I-sum(Q)
    return indices, spins, mass, omega, I, Q, H


def collar_data(data, Y):
    indices, spins, mass, omega, I, Q, H = data
    J = tuple(i for i in range(8) if i not in Y)
    ring = [(0, 1), (1, 2), (2, 3), (3, 0)]
    endpoints = [ring[i % 4] for i in J]
    paths, tree, _ = forest(endpoints)
    good = np.ones(len(mass), dtype=bool)
    for e, (x, y) in enumerate(endpoints):
        if e in tree:
            continue
        word = paths[x]+[(e, 1)]+[(i, -s) for i, s in reversed(paths[y])]
        good &= np.prod(spins[:, [J[i] for i, s in word]], axis=1) == 1
    EJ = conditional_projection(indices, mass, J)
    EY = conditional_projection(indices, mass, Y)
    D = Q[Y[0]]@Q[Y[1]]-EY
    HJ = sum(I-Q[i] for i in J)
    u = float(np.min(EJ@(good*omega)/omega))
    eig = linalg.eigvalsh(HJ); gamma = float(eig[eig > 1e-9][0])
    q = float(linalg.svdvals(D*good[None, :])[0])
    alpha = (1-q*q)*u/2
    c = 2*(1-q*q)/(u*gamma)
    R = I.copy()
    for i in J:
        R = Q[i]@R
    S = R.T@R
    # Its finite model degree is4, so the general d<=14 estimate applies.
    g = 14
    return dict(J=J, D=D, HJ=HJ, EJ=EJ, R=R, S=S,
                u=u, gamma=gamma, q=q, alpha=alpha, c=c, g=g)


def finite_filter_checks():
    rows = []
    for beta in (.03, .2, .6, 1.2):
        data = model(beta); _, _, _, omega, I, Q, H = data
        z = collar_data(data, (0, 1))
        HJ, S, R, D = (z[key] for key in ('HJ', 'S', 'R', 'D'))
        g = z['g']
        reverse = g*g*(I-R@R.T)-R@HJ@R.T
        congruence = g*g*(S-S@S)-S@HJ@S
        union = 4*HJ-(I-S)
        assert linalg.eigvalsh(reverse)[0] > -2e-11
        assert linalg.eigvalsh(congruence)[0] > -2e-11
        assert linalg.eigvalsh(union)[0] > -2e-11
        k = math.ceil(math.sqrt(392/(z['u']**2*z['gamma'])))
        F = polynomial_filter(S, k)
        b = (4*k*k+2)/3
        cap = float(linalg.eigvalsh(F@HJ@F)[-1])
        assert cap <= g*g/(4*k*k)+2e-11
        assert linalg.eigvalsh(4*g*g*HJ-F@HJ@F)[0] > -2e-10
        assert np.linalg.norm(F@z['EJ']-z['EJ']) < 2e-11
        norm2 = float(linalg.svdvals(D@F)[0]**2)
        assert norm2 <= 1-z['alpha']/2+2e-11
        buffered_norm2 = float(linalg.svdvals(D@z['EJ'])[0]**2)
        assert buffered_norm2 <= 1-(1-z['q']**2)*z['u']+2e-11
        assert linalg.eigvalsh(4*b*HJ-(I-F)@(I-F))[0] > -2e-7
        assert np.linalg.norm(F@omega-omega) < 2e-11
        # Actual conditional updates need not preserve a low H spectral band.
        vals, vecs = linalg.eigh(H)
        low = vecs[:, vals < 1.9]; Pi = low@low.T
        leakage = float(linalg.norm((I-Pi)@Q[0]@Pi, 2))
        if beta >= .2:
            assert leakage > 1e-4
        rows.append(dict(beta=beta,
                         scope='Complete finite center-valued Wilson cell; not continuous spectral substitution',
                         actual_good_floor=z['u'], actual_collar_gap=z['gamma'],
                         k=k, polynomial_degree=2*k,
                         filter_energy_norm=cap, energy_ceiling=g*g/(4*k*k),
                         actual_filtered_error_norm2=norm2, norm2_ceiling=1-z['alpha']/2,
                         exact_buffered_error_norm2=buffered_norm2,
                         buffered_norm2_ceiling=1-(1-z['q']**2)*z['u'],
                         noncommuting_HJ_S=float(np.linalg.norm(HJ@S-S@HJ)),
                         actual_low_band_leakage=leakage,
                         minimum_filter_kernel_entry=float(F.min())))
    return rows


def buffered_geometry_checks():
    rows = []
    for length, times in ((2, 1), (3, 3), (3, 8)):
        geo = geometry(length, times)
        keys = geo['free']+geo['collar']
        zlo = min(key[1][2] for key in keys); zhi = max(key[1][2] for key in keys)
        tlo = min(key[0] for key in keys); thi = max(key[0] for key in keys)
        assert zlo == -1 and zhi == 1
        assert tlo == 0 and thi == times+1
        rows.append(dict(kind='Exact original buffer geometry', length=length, times=times,
                         next_complete_last_transverse_width_lower=zhi-zlo+1,
                         next_complete_time_extent_lower=thi-tlo+1,
                         outside_current_positive_families=True))
    beta = .02; j0 = 10; ratio = math.exp(-12*beta)
    u = np.exp(-12*beta*(j0+np.arange(1, 401)))
    product = float(np.exp(.5*np.log1p(-u).sum()))
    total = math.exp(-12*beta*(j0+1))/(1-ratio)
    lower = math.exp(-total/(2*(1-u[0])))
    assert 0 < lower <= product < 1
    rows.append(dict(kind='Certified growing-collar factors, not actual operator lower bounds',
                     beta=beta, initial_count=j0, terms=400,
                     finite_certified_product=product,
                     rigorous_positive_lower_on_infinite_certified_product=lower))
    return rows


def polynomial_scalar_checks():
    rows = []
    for k in (1, 2, 3, 7, 19, 71, 211):
        s = np.unique(np.r_[np.linspace(0, 1, 6001),
                             1-np.logspace(-15, -1, 1500)])
        p = s*eval_chebyu(k-1, 2*s-1)/k; F = p*p
        energy = np.zeros_like(s)
        nz = s > 0
        energy[nz] = (1-s[nz])/s[nz]*F[nz]**2
        b = (4*k*k+2)/3
        assert F.min() >= 0 and F.max() <= 1+2e-12
        assert energy.max() <= 1/(4*k*k)+3e-13
        assert np.min(b*(1-s)-(1-F)) > -2e-10
        # A direct independent trigonometric evaluation checks the convention.
        theta = np.arccos(2*s-1)
        central = (theta > 1e-6) & (theta < math.pi-1e-6)
        trig = s[central]*np.sin(k*theta[central])/(k*np.sin(theta[central]))
        err = float(np.max(abs(trig-p[central])))
        assert err < 3e-10
        rows.append(dict(k=k, maximum_scaled_energy=float(4*k*k*energy.max()),
                         minimum_approximation_margin=float(np.min(b*(1-s)-(1-F))),
                         trigonometric_error=err))
    return rows


def iteration_ledger_checks():
    rows = []
    for beta in (.2, .6, 1.2):
        data = model(beta); _, _, _, omega, I, Q, H = data
        terms = [collar_data(data, Y) for Y in ((0, 1), (1, 2), (2, 3))]
        for z in terms:
            z['k'] = math.ceil(math.sqrt(392/(z['u']**2*z['gamma'])))
            z['F'] = polynomial_filter(z['S'], z['k'])
            z['B'] = z['D']@z['F']; z['r'] = math.sqrt(1-z['alpha']/2)
        raw, filtered = I.copy(), I.copy()
        for z in terms:
            raw = z['D']@raw; filtered = z['B']@filtered
        telescoping = np.zeros_like(I)
        for i, z in enumerate(terms):
            right = I.copy()
            for zz in terms[:i]:
                right = zz['D']@right
            left = I.copy()
            for zz in terms[i+1:]:
                left = zz['B']@left
            telescoping += left@z['D']@(I-z['F'])@right
        error = float(np.linalg.norm(raw-filtered-telescoping))
        assert error < 2e-12
        product_bound = math.prod(z['r'] for z in terms)
        actual = float(linalg.norm(filtered, 2))
        assert actual <= product_bound+2e-12
        f = RNG.normal(size=len(omega)); f -= omega*(omega@f); f /= np.linalg.norm(f)
        prefix = f.copy(); ledger = 0.; weighted = 0.; weights = 0.
        for i, z in enumerate(terms):
            w = math.prod(zz['r'] for zz in terms[i+1:])
            energy = max(0., float(prefix@z['HJ']@prefix))
            b = (4*z['k']**2+2)/3
            ledger += 2*w*math.sqrt(b*energy)
            weighted += w*b*energy; weights += w
            prefix = z['D']@prefix
        assert np.linalg.norm(raw@f) <= product_bound+ledger+2e-12
        assert ledger <= 2*math.sqrt(weights*weighted)+2e-10
        # The positive-filter-only norm ledger is separately exact.
        h = f.copy(); changes = 0.
        for z in terms:
            next_h = z['F']@h; changes += np.linalg.norm(h-next_h)**2; h = next_h
        norm_loss = np.linalg.norm(f)**2-np.linalg.norm(h)**2
        assert changes <= norm_loss+2e-12
        rows.append(dict(beta=beta, terms=len(terms), telescoping_error=error,
                         filtered_product_norm=actual, uniform_product_bound=product_bound,
                         raw_norm=float(np.linalg.norm(raw@f)), energy_ledger_error_bound=ledger,
                         filter_squared_changes=changes, filter_total_norm_loss=norm_loss))
    return rows


def pinned_scale_checks():
    pin = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
    patterns = {
        'YM/Lattice/Scale.lean': ['def a (m : ℕ) : ℝ := ((S.denominator m).val : ℝ)⁻¹',
                                'def scale (m : ℕ) : ℝ := Real.log ((S.a m)⁻¹)'],
        'YM/RG/History.lean': ['S.bar + G.slopeConstant * S.schedule.scale m',
                              'm ≤ N → |A.β N p m - A.levels.clock.hatBeta m| ≤ ε * A.S.scale m',
                              'running : A.Running'],
        'YM/Source/Construction.lean': ['abbrev beta (N p) := C.path.β N p N', 'wilson : C.path.Selected'],
        'WilsonBridge.lean': ['denominator := C.S.denominator', 'beta := C.beta'],
        'YM/Gauge/Colors.lean': ['Colors are **orthonormal for the convention `(-1/d₀) tr (XY)`**',
                                'def slopeConstant : ℝ := 11 * G.casimir / (24 * Real.pi ^ 2)'],
        'YM/Gauge/MatrixGroup.lean': ['def price (u : G.El) : ℝ := 1 - (G.mat u).trace.re / G.repDim'],
        'YM/Examples/SU2.lean': ['comm A B=(2:ℝ) • C', 'comm B C=(2:ℝ) • A', 'comm C A=(2:ℝ) • B'],
    }
    receipts = []
    for name, checks in patterns.items():
        blob = (pin/name).read_bytes(); source = blob.decode()
        for pattern in checks:
            assert pattern in source
        receipts.append(dict(path=str(pin/name), sha256=hashlib.sha256(blob).hexdigest(),
                             required_source_patterns=len(checks)))
    # Exact small integer/complex matrix evaluation of the pinned normalization.
    A = np.array([[1j, 0], [0, -1j]])
    B = np.array([[0, 1], [-1, 0]], complex)
    C = np.array([[0, 1j], [1j, 0]])
    mats = [A, B, C]
    gram = np.array([[-np.trace(a@b).real/2 for b in mats] for a in mats])
    assert np.array_equal(gram, np.eye(3))
    ad = [np.array([[-np.trace(e@(a@b-b@a)).real/2 for b in mats] for e in mats]) for a in mats]
    traces = [int(np.trace(x@x)) for x in ad]
    assert traces == [-8, -8, -8]
    casimir = -sum(traces)/3; assert casimir == 8
    slope = 11*casimir/(24*math.pi**2)
    assert abs(slope-11/(3*math.pi**2)) < 1e-15
    rows = [dict(kind='Pinned source and independent SU2 normalization audit',
                 revision='55ba9fc36293b3f4d52c6b1f813169a0be76ee98',
                 source_files=receipts, casimir=casimir, slope=slope,
                 not_a_Lean_rebuild=True)]
    for j, r in ((1, 0), (45, 22), (276, 253), (378, 347)):
        lambda_power = (36*j+24)*slope
        optimistic_mass_power = lambda_power/2-1
        deficit_mass_power = 6*j*slope-1
        assert optimistic_mass_power > 0 and deficit_mass_power > 0
        rows.append(dict(kind='Asymptotic exponents from actual Running relation, not an invented exact calendar',
                         collar_links=j, cycle_rank=r,
                         logLambda_beta_coefficient=-(36*j+24),
                         logLambda_logbeta_coefficient=-3*r,
                         log_filter_k_beta_coefficient=18*j+12,
                         optimistic_physical_mass_power=optimistic_mass_power,
                         filtered_deficit_physical_mass_power=deficit_mass_power))
    return rows


def main():
    with threadpool_limits(limits=1):
        out = dict(status='PASS', date='2026-11-16',
                   finite_filters=finite_filter_checks(),
                   scalar_filters=polynomial_scalar_checks(),
                   iteration_ledgers=iteration_ledger_checks(),
                   buffered_geometry=buffered_geometry_checks(),
                   pinned_scale=pinned_scale_checks())
    keys = ('finite_filters', 'scalar_filters', 'iteration_ledgers', 'buffered_geometry', 'pinned_scale')
    out['high_level_cases'] = sum(len(out[key]) for key in keys)
    out['scope'] = 'Actual algebra and source audit; no continuum gap or physical-transfer identification.'
    target = ROOT/'tmp/ym-collar-defect-iteration-diagnostic.json'
    target.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status=out['status'], cases=out['high_level_cases'], diagnostic=str(target))))


if __name__ == '__main__':
    main()
