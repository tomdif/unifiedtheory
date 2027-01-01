#!/usr/bin/env python3
"""Localized Wilson fibers: affine quadratic actions and honest conditional bounds.

Universal bounds in the accompanying notes are analytic, not Lean. General
nonaligned Fisher--Bingham energy has no uniform bound established here.
"""
from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ive, roots_jacobi, roots_legendre

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1., 0., 0., 0.])


def sphere_rule(order):
    t, wt = roots_jacobi(order, .5, .5)
    u, wu = roots_legendre(order)
    phi = np.arange(2*order)*np.pi/order
    t, u, phi = np.meshgrid(t, u, phi, indexing='ij')
    radial = np.sqrt(1-t*t)
    q = np.stack([t, radial*u, radial*np.sqrt(1-u*u)*np.cos(phi),
                  radial*np.sqrt(1-u*u)*np.sin(phi)], axis=-1).reshape(-1, 4)
    w = np.broadcast_to(wt[:, None, None]*wu[None, :, None]/(2*order*np.pi), t.shape).ravel()
    assert abs(w.sum()-1) < 1e-13
    return q, w


def moments(energy, weights, powers=(.25, .5)):
    tilted = weights*np.exp(-energy)
    z = tilted.sum()
    assert z > 0 and np.min(energy) > -1e-9
    return dict(expected_energy=float(tilted@energy/z),
                exponential_moments={str(s):float(weights@np.exp(-(1-s)*energy)/z) for s in powers})


def vmf_checks():
    rows = []
    for kappa in [0., 1e-5, .01, .1, 1., 3., 10., 100., 10000.]:
        scale = max(1., kappa)
        upper = min(2*scale, 80*scale/kappa) if kappa else 2.
        def integrand(r, energy=False):
            x = r/scale
            w = np.sqrt(x*(2-x))*np.exp(-kappa*x)/scale
            return w*(kappa*x if energy else 1.)
        z = quad(integrand, 0, upper, epsabs=1e-14, epsrel=1e-11)[0]
        n = quad(lambda r:integrand(r, True), 0, upper, epsabs=1e-14, epsrel=1e-11)[0]
        direct = n/z
        exact = kappa*(1-ive(2, kappa)/ive(1, kappa)) if kappa else 0.
        assert abs(direct-exact) < 2e-9 and direct <= 1.5+1e-10
        rows.append(dict(kappa=kappa, direct_energy=direct, bessel_energy=float(exact), ceiling=1.5))
    return rows


def circle_checks():
    rows = []
    for a, b in itertools.product([0., .1, 1., 10., 100.], repeat=2):
        def integrand(theta, part):
            quadratic = a*np.sin(theta)**2
            linear = 2*b*np.sin(theta/2)**2
            return np.exp(-quadratic-linear)*[1., quadratic, linear][part]
        z, quadratic, linear = [quad(lambda t:integrand(t, p), 0, np.pi,
                                    epsabs=1e-13, epsrel=1e-11)[0] for p in range(3)]
        quadratic /= z; linear /= z
        assert quadratic <= 1+1e-10 and linear <= 1+1e-10
        rows.append(dict(a=a,b=b,quadratic=quadratic,linear=linear))
    return rows


def aligned_checks():
    rows = []
    parameters = [([0,0,0],0),([0,0,0],10),([1,2,3],0),([1,2,3],.1),
                  ([1,2,3],10),([100,0,0],1),([0,100,100],10),
                  ([100,100,100],.1),([.01,1,100],100),([0,0,100],0)]
    q, w = sphere_rule(64)
    for spectrum, b in parameters:
        quadratic = q[:, 1:]**2@np.array(spectrum)
        linear = b*(1-q[:, 0]); energy = quadratic+linear
        tilted = w*np.exp(-energy); z = tilted.sum()
        mean_q, mean_l = float(tilted@quadratic/z), float(tilted@linear/z)
        row = moments(energy,w)
        assert mean_q <= 3+1e-9 and mean_l <= 1.5+1e-9
        for s, value in row['exponential_moments'].items():
            assert value <= (1-float(s))**(-4.5)*(1+1e-10)
        rows.append(dict(spectrum=spectrum,linear_strength=b,quadratic_energy=mean_q,
                         linear_energy=mean_l,**row))
    return rows


def sphere_minimum(matrix, linear):
    """Global trust-region solution, including the hard case, for q'Aq-linear'q."""
    values, vectors = np.linalg.eigh(matrix)
    b = vectors.T@linear/2
    delta = values-values[0]
    minimal = delta < 1e-11
    rest = np.zeros(4); rest[~minimal] = b[~minimal]/delta[~minimal]
    hard = np.linalg.norm(b[minimal]) < 1e-12 and rest@rest <= 1
    if hard:
        t = 0.
        x = rest; x[np.flatnonzero(minimal)[0]] = np.sqrt(max(0.,1-x@x))
    else:
        def secular(t):
            return np.sum((b/(delta+t))**2)-1
        hi = max(1.,np.linalg.norm(b))
        while secular(hi)>0:
            hi *= 2
        t = brentq(secular, 1e-14, hi, xtol=5e-15)
        x = b/(delta+t)
    qstar = vectors@x
    shift = t-values[0]
    hessian = matrix+shift*np.eye(4)
    minimum = float(qstar@matrix@qstar-linear@qstar)
    assert abs(qstar@qstar-1) < 1e-10
    assert np.linalg.norm(hessian@qstar-linear/2) < 1e-9
    assert np.linalg.eigvalsh(hessian)[0] > -1e-10
    return qstar,hessian,minimum,hard


def quadratic_minimum_checks():
    rng = np.random.default_rng(2026111348)
    rows = []
    for spectrum in [[0,0,0,0],[0,0,1,10],[0,1,2,10],[.1,1,2,10],[1,1,1,1]]:
        rotation,_ = np.linalg.qr(rng.normal(size=(4,4)))
        h = (rotation*np.array(spectrum))@rotation.T
        known = rng.normal(size=4); known /= np.linalg.norm(known)
        linear = 2*h@known
        qstar, shifted, minimum, hard = sphere_minimum(h,linear)
        q = rng.normal(size=(30,4)); q /= np.linalg.norm(q,axis=1)[:,None]
        direct = np.einsum('ni,ij,nj->n',q,h,q)-q@linear-minimum
        gap = np.einsum('ni,ij,nj->n',q-qstar,shifted,q-qstar)
        error = float(np.max(abs(direct-gap)))
        assert error < 1e-10
        rows.append(dict(spectrum=spectrum,hard_case=bool(hard),normal_form_error=error))
    return rows


def low_rank_checks():
    """Two independent parametrizations of the uniform-disk projection of S3."""
    radial, radial_weights = roots_legendre(96)
    radius = np.sqrt((radial+1)/2)
    angles = np.arange(192)*np.pi/96
    y = np.stack([radius[:,None]*np.cos(angles),radius[:,None]*np.sin(angles)],axis=-1).reshape(-1,2)
    weights = np.broadcast_to(radial_weights[:,None]/384,(96,192)).ravel()
    q, sphere_weights = sphere_rule(64)
    rows = []
    for spectrum, center in itertools.product([[.1,1.],[10.,20.],[100.,0.]],[[0.,0.],[.7,.2],[1.,0.]]):
        energy = (y-np.array(center))**2@np.array(spectrum)
        result = moments(energy,weights)
        independent = moments((q[:,:2]-np.array(center))**2@np.array(spectrum),sphere_weights)
        error = abs(result['expected_energy']-independent['expected_energy'])
        assert error < 2e-8 and result['expected_energy'] <= 1+1e-10
        for s,value in result['exponential_moments'].items():
            assert value <= (1-float(s))**(-1)*(1+1e-9)
        rows.append(dict(spectrum=spectrum,projected_minimizer=center,independent_sphere_error=error,**result))
    return rows


def fiber_checks():
    rng = np.random.default_rng(2026111349)
    f, axis = 4, 1
    grid = np.indices((f,)*4)
    support = (grid[0]<2)&(grid[3]<2)
    parity = (grid[0]+grid[2]+grid[3])%2
    profiles = {'box':support.astype(int),'signed_box':support*(1-2*parity),
                'independent_box':(support&(parity==0)).astype(int)}
    nodes, weights = sphere_rule(64)
    rows = []
    for kind in ['flat','pure_gauge','flat_holonomy','near_flat','gauged_near_flat','haar']:
        if kind=='flat':
            base = np.broadcast_to(ONE,(f,)*4+(4,4)).copy()
        elif kind in ['pure_gauge','flat_holonomy','gauged_near_flat']:
            gauge = rng.normal(size=(f,)*4+(4,)); gauge /= np.linalg.norm(gauge,axis=-1)[...,None]
            base = np.broadcast_to(ONE,(f,)*4+(4,4)).copy()
            if kind=='gauged_near_flat':
                base = qexp(.02*rng.normal(size=(f,)*4+(4,3)))
            elif kind=='flat_holonomy':
                for i, angle in enumerate([-.7,.4,.9,-1.1]):
                    base[...,i,:] = qexp(np.array([0.,0.,angle]))
            for i in range(4):
                base[...,i,:] = qmul(qmul(gauge,base[...,i,:]),qinv(np.roll(gauge,-1,axis=i)))
        elif kind=='near_flat':
            base = qexp(.02*rng.normal(size=(f,)*4+(4,3)))
        else:
            base = rng.normal(size=(f,)*4+(4,4)); base /= np.linalg.norm(base,axis=-1)[...,None]
        for name, profile in profiles.items():
            reference = base[0,0,0,0,axis]
            def profile_power(q):
                return np.where((profile>0)[...,None],q,
                                np.where((profile<0)[...,None],qinv(q),ONE))
            residual = base.copy()
            residual[...,axis,:] = qmul(base[...,axis,:],qinv(profile_power(reference)))
            def energy(q):
                varied = residual.copy()
                varied[...,axis,:] = qmul(residual[...,axis,:],profile_power(q))
                value = 0.
                for i,j in itertools.combinations(range(4),2):
                    if axis in (i,j):
                        loop = qmul(qmul(qmul(varied[...,i,:],np.roll(varied[...,j,:],-1,axis=i)),
                                          qinv(np.roll(varied[...,i,:],-1,axis=j))),qinv(varied[...,j,:]))
                        value += np.sum((loop-ONE)**2)/2
                return float(value)
            basis = np.eye(4)
            plus, minus = np.array([energy(q) for q in basis]),np.array([energy(-q) for q in basis])
            matrix = np.diag((plus+minus)/2); linear = (minus-plus)/2
            for i,j in itertools.combinations(range(4),2):
                q = (basis[i]+basis[j])/np.sqrt(2)
                matrix[i,j] = matrix[j,i] = energy(q)+linear@q-(matrix[i,i]+matrix[j,j])/2
            errors = []
            for _ in range(10):
                q = rng.normal(size=4); q /= np.linalg.norm(q)
                errors.append(abs(energy(q)-(q@matrix@q-linear@q)))
            assert max(errors)<2e-11
            qstar,h,minimum,hard = sphere_minimum(matrix,linear)
            eigen = np.linalg.eigvalsh(h)
            anisotropy = float(np.linalg.norm(matrix-np.trace(matrix)*np.eye(4)/4,ord=2))
            if name=='independent_box':
                assert anisotropy < 2e-11
            boundary,cuts = 0,0
            for j in range(4):
                if j!=axis:
                    other=np.roll(profile,-1,axis=j)
                    boundary += np.count_nonzero((profile==0)!=(other==0))
                    cuts += np.count_nonzero(profile*other==-1)
            if kind=='flat':
                expected = np.diag([boundary]+[boundary+2*cuts]*3)
                assert np.max(abs(matrix-expected))<2e-11
                assert np.max(abs(linear-np.array([boundary,0,0,0])))<2e-11
            ratio = float(eigen[-1]/eigen[0]) if eigen[0]>1e-10 else None
            reflector = ONE-qstar
            rotation = np.eye(4)-2*np.outer(reflector,reflector)/(reflector@reflector) if reflector@reflector>1e-20 else np.eye(4)
            rotated = rotation.T@h@rotation
            alpha = rotated[0,0]
            tangential, directions = np.linalg.eigh(rotated[1:,1:])
            reference_h = np.zeros((4,4)); reference_h[0,0] = alpha
            reference_h[1:,1:] = (directions*np.maximum(tangential,alpha))@directions.T
            ref_values,ref_vectors = np.linalg.eigh(reference_h)
            inverse = (ref_vectors/np.sqrt(ref_values))@ref_vectors.T
            relative = np.linalg.eigvalsh(inverse@rotated@inverse)
            aligned_ratio = float(relative[-1]/relative[0])
            if kind in ['flat','pure_gauge','flat_holonomy']:
                assert np.linalg.norm(qstar-reference) < 1e-10
                assert abs(alpha-boundary/2)<2e-10
                assert np.linalg.norm(rotated[0,1:])<2e-10
                assert tangential[0]>=alpha-2e-10
                assert abs(aligned_ratio-1)<1e-10
            q = nodes@rotation.T
            gap = np.einsum('ni,ij,nj->n',q-qstar,h,q-qstar)
            conditional = []
            for beta in [.01,.1]:
                numerical = moments(beta*gap,weights)
                if name=='independent_box':
                    assert numerical['expected_energy'] <= 1.5+1e-9
                    for s,value in numerical['exponential_moments'].items():
                        assert value <= (1-float(s))**(-1.5)*(1+1e-9)
                elif kind in ['flat','pure_gauge','flat_holonomy']:
                    assert numerical['expected_energy'] <= 4.5+1e-9
                if ratio is not None:
                    assert numerical['expected_energy'] <= 1.5*ratio**2.5*(1+1e-9)
                conditional.append(dict(beta=beta,**numerical))
            rows.append(dict(background=kind,profile=name,active_links=int(np.count_nonzero(profile)),
                one_variable_faces=int(boundary),opposite_sign_faces=int(cuts),
                polynomial_fit_error=max(errors),quadratic_anisotropy=anisotropy,
                linear_norm=float(np.linalg.norm(linear)),conditional_minimum=minimum,
                shifted_spectrum=eigen.tolist(),isotropic_comparison_ratio=ratio,
                isotropic_energy_ceiling=1.5*ratio**2.5 if ratio is not None else None,
                aligned_comparison_ratio=aligned_ratio,
                aligned_comparison_energy_ceiling=4.5*aligned_ratio**5.5,
                conditional_quadratures=conditional,
                minimum_is_not_discarded=True))
    return rows


def main():
    result = dict(status='localized_fiber_checks_passed',vmf=vmf_checks(),
                  circles=circle_checks(),aligned=aligned_checks(),
                  quadratic_minima=quadratic_minimum_checks(),low_rank=low_rank_checks(),wilson_fibers=fiber_checks(),
                  aligned_energy_ceiling=4.5,linear_energy_ceiling=1.5,
                  shifted_rank_at_most_two_energy_ceiling=1.,
                  general_nonaligned_uniform_energy_bound_proved=False,
                  fixed_geometry_wilson_excess_moment_analytic=True,
                  fixed_geometry_exceptional_energy_threshold_exists_analytic=True,
                  exceptional_energy_threshold_numerically_evaluated=False,
                  uniform_in_profile_geometry_excess_bound_proved=False,
                  actual_evolved_law_closure_proved=False,new_results_lean_verified=False,mass_gap_proved=False)
    paths=['scripts/probe_yang_mills_localized_fiber.py','scripts/probe_yang_mills_linearized_blocking.py',
           'scripts/probe_yang_mills_chessboard_energy.py','data/yang_mills_chessboard_energy_diagnostic.json']
    result['source_sha256']={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}
    chessboard=json.loads((ROOT/'data/yang_mills_chessboard_energy_diagnostic.json').read_text())
    result['upstream_source_sha256']=chessboard['reviewed_upstream_sha256']
    (ROOT/'data/yang_mills_localized_fiber_diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],vmf_cases=len(result['vmf']),circle_cases=len(result['circles']),
        aligned_cases=len(result['aligned']),quadratic_minimum_cases=len(result['quadratic_minima']),
        actual_wilson_fibers=len(result['wilson_fibers']),maximum_fit_error=max(x['polynomial_fit_error'] for x in result['wilson_fibers']),
        mass_gap_proved=False)))


if __name__=='__main__':
    main()
