#!/usr/bin/env python3
"""Check an explicit local plaquette threshold for the Wilson fiber bound.

The uniform probability estimates are analytic, not numerical sampling or
Lean proofs. Checks retain the actual localized Haar coordinate and action.
"""
from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_linearized_blocking import qexp, qinv, qmul
from probe_yang_mills_localized_fiber import sphere_minimum

ROOT = Path(__file__).resolve().parents[1]
ONE = np.array([1.,0.,0.,0.])


def fit(energy):
    basis = np.eye(4)
    plus = np.array([energy(q) for q in basis])
    minus = np.array([energy(-q) for q in basis])
    a = np.diag((plus+minus)/2); ell = (minus-plus)/2
    for i,j in itertools.combinations(range(4),2):
        q = (basis[i]+basis[j])/np.sqrt(2)
        a[i,j] = a[j,i] = energy(q)+ell@q-(a[i,i]+a[j,j])/2
    return a,ell


def comparison(a,ell,k,b,eta1,eta2):
    u = eta1+2*eta2; alpha = u/b
    assert alpha<=1/24+1e-12
    z,h,minimum,_ = sphere_minimum(a,ell)
    distance = float(np.linalg.norm(z-ONE))
    mu = np.trace(h-a)/4+b  # remove the harmless b I used in action fitting
    assert distance <= 2*alpha+2e-8
    assert abs(mu-b/2) <= u+2e-8
    assert np.linalg.eigvalsh(h)[0] >= b/2-1.5*u-2e-8
    p = np.eye(4)-np.outer(z,z)
    real = float(z@h@z)
    assert real>=b*(1-alpha-2*alpha*alpha)/2-2e-8
    transverse = p@h@p-real*p
    values,vectors = np.linalg.eigh(transverse)
    h0 = real*np.eye(4)+(vectors*np.maximum(values,0))@vectors.T
    values,vectors = np.linalg.eigh(h0)
    inverse = (vectors/np.sqrt(values))@vectors.T
    relative = np.linalg.eigvalsh(inverse@h@inverse)
    epsilon = 7*alpha/(1-alpha-2*alpha*alpha)
    relative_error = float(max(abs(relative-1)))
    assert relative_error <= epsilon+2e-8
    ratio = float(relative[-1]/relative[0])
    assert ratio <= (1+epsilon)/(1-epsilon)+2e-8 and ratio<2
    return dict(alpha=alpha,mode_distance=distance,multiplier_error=float(abs(mu-b/2)),
                relative_error=relative_error,relative_error_bound=epsilon,
                relative_ratio=ratio,conditional_minimum=minimum)


def abstract_checks():
    rng = np.random.default_rng(2026111350)
    rows = []
    for scale,alpha in itertools.product([.001,1.,100.,10000.],[0.,.001,.01,1/24]):
        rotation,_ = np.linalg.qr(rng.normal(size=(3,3)))
        k = np.zeros((4,4)); k[1:,1:] = (rotation*np.array([.01,1.,scale]))@rotation.T
        e = rng.normal(size=(4,4)); e = (e+e.T)/2
        e *= (.3*alpha)/np.linalg.norm(e,ord=2)
        d = rng.normal(size=4); d *= (.4*alpha)/np.linalg.norm(d)
        eta1,eta2 = float(np.linalg.norm(d)),float(np.linalg.norm(e,ord=2))
        row = comparison(k+np.eye(4)+e,ONE+d,k,1.,eta1,eta2)
        rows.append(dict(tangential_scale=scale,**row))
    return rows


def local_checks():
    rng = np.random.default_rng(2026111351)
    f,axis = 4,1
    grid = np.indices((f,)*4)
    support = (grid[0]<2)&(grid[3]<2)
    parity = (grid[0]+grid[2]+grid[3])%2
    profiles = {'box':support.astype(int),'signed_box':support*(1-2*parity),
                'independent_box':(support&(parity==0)).astype(int)}
    gauge = rng.normal(size=(f,)*4+(4,)); gauge /= np.linalg.norm(gauge,axis=-1)[...,None]
    perturbation = rng.normal(size=(f,)*4+(4,3))
    rows = []
    for amplitude in [0.,.0001,.001,.01,.03]:
        base = qexp(amplitude*perturbation)
        for i in range(4):
            base[...,i,:] = qmul(qmul(gauge,base[...,i,:]),qinv(np.roll(gauge,-1,axis=i)))
        for name,profile in profiles.items():
            reference = base[0,0,0,0,axis]
            def powers(q):
                return np.where((profile>0)[...,None],q,np.where((profile<0)[...,None],qinv(q),ONE))
            residual = base.copy()
            residual[...,axis,:] = qmul(base[...,axis,:],qinv(powers(reference)))
            masks, multiplicities = {},[]
            for i,j in itertools.combinations(range(4),2):
                if axis in (i,j):
                    transverse = j if i==axis else i
                    count = (profile!=0).astype(int)+(np.roll(profile,-1,axis=transverse)!=0).astype(int)
                    masks[i,j] = count>0
                    multiplicities.extend(count[count>0])
            multiplicities = np.array(multiplicities)
            one,two = multiplicities==1,multiplicities==2
            n1,n2 = int(one.sum()),int(two.sum())

            def loops(r):
                # Rotate the Haar parameter, not the background, so current r=1.
                q = qmul(reference,r)
                varied = residual.copy()
                varied[...,axis,:] = qmul(residual[...,axis,:],powers(q))
                out = []
                for (i,j),mask in masks.items():
                    loop = qmul(qmul(qmul(varied[...,i,:],np.roll(varied[...,j,:],-1,axis=i)),
                                      qinv(np.roll(varied[...,i,:],-1,axis=j))),qinv(varied[...,j,:]))
                    out.append(loop[mask])
                return np.concatenate(out)

            baseline = loops(ONE)
            defects = np.linalg.norm(baseline-ONE,axis=1)
            qenergy = float(defects@defects)
            eta1,eta2 = float(defects[one].sum()),float(defects[two].sum())
            def original(r):
                return float(np.sum((loops(r)-ONE)**2)/2)
            def flattened(r):
                return float(np.sum((qmul(loops(r),qinv(baseline))-ONE)**2)/2)
            a,ell = fit(original); a0,ell0 = fit(flattened)
            k = a0-n1*np.eye(4)
            e,d = a-a0,ell-n1*ONE
            errors = dict(flattened_linear_error=float(np.linalg.norm(ell0-n1*ONE)),
                          flattened_null_error=float(np.linalg.norm(k@ONE)))
            assert max(errors.values())<2e-10
            assert np.linalg.eigvalsh(k)[0]>-2e-10
            assert np.linalg.norm(k,ord=2)<=2*n2+2e-10
            assert np.linalg.norm(e,ord=2)<=eta2+2e-10
            assert np.linalg.norm(d)<=eta1+2e-10
            u = eta1+2*eta2
            assert u*u <= (n1+4*n2)*qenergy+1e-15
            direct_error = 0.
            for _ in range(6):
                r = rng.normal(size=4); r /= np.linalg.norm(r)
                direct_error=max(direct_error,abs(original(r)-(r@a@r-ell@r)),
                                  abs(flattened(r)-(r@a0@r-ell0@r)))
            assert direct_error<2e-10
            threshold = Fraction(n1*n1,576*(n1+4*n2))
            eligible = qenergy<=float(threshold)
            row = dict(background_amplitude=amplitude,profile=name,one_variable_faces=n1,two_variable_faces=n2,
                       squared_chord_energy=qenergy,exact_threshold=str(threshold),threshold_condition_holds=eligible,
                       eta1=eta1,eta2=eta2,polynomial_fit_error=direct_error,**errors)
            if eligible:
                row['spectral_comparison']=comparison(a,ell,k,float(n1),eta1,eta2)
            rows.append(row)
    return rows


def cube_checks():
    rows = []
    onset = 2**23
    assert Fraction(7,24)/(1-Fraction(1,24)-2*Fraction(1,24)**2)==Fraction(84,275)
    assert Fraction(359,191)<2
    # Exact rational comparisons for the final universal constants.
    assert Fraction(17,12)**2>2  # 144 sqrt(2)+1 < 205
    assert 512*1024<23**2*1023  # MGF good part < 23 by Bernoulli
    for r in range(1,13):
        f = 4*((r+5)//4)
        grid = np.indices((f,)*4)
        profile = np.all((grid>=1)&(grid<=r),axis=0)
        n1,n2 = 0,0
        bases = set()
        for j in [0,2,3]:
            neighbor=np.roll(profile,-1,axis=j)
            n1+=int(np.count_nonzero(profile!=neighbor)); n2+=int(np.count_nonzero(profile&neighbor))
            bases.update(map(tuple,np.argwhere(profile|neighbor)))
        assert n1==6*r**3 and n2==3*(r-1)*r**3
        nf=n1+n2
        delta=Fraction(n1*n1,576*(n1+4*n2))
        s=delta/(16*nf)
        assert delta==Fraction(r**3,96*(2*r-1))
        assert s==Fraction(1,4608*(2*r-1)*(r+1))
        occupied=0
        for parity in itertools.product(range(2),repeat=4):
            seen=set()
            for base in bases:
                if tuple(x%2 for x in base)!=parity:
                    continue
                occupied+=1
                vertices={tuple((x+e)%f for x,e in zip(base,offset)) for offset in itertools.product(range(2),repeat=4)}
                assert not seen.intersection(vertices)
                seen.update(vertices)
        assert occupied==len(bases)<=nf
        beta=onset*r*r
        log_k_upper=41*(r+2)**4
        energy_tail_log=np.log(2*nf)+1.5*np.log(beta)+log_k_upper-float(delta)*beta/4
        mgf_tail_log=.5*np.log(beta)+log_k_upper-float(delta)*beta/8
        assert max(energy_tail_log,mgf_tail_log)<0
        parity_energy_log=np.log(2*nf)+1.5*np.log(beta)+41*nf-float(delta)*beta/64
        parity_mgf_log=.5*np.log(beta)+41*nf-float(delta)*beta/128
        assert max(parity_energy_log,parity_mgf_log)<0
        rows.append(dict(side=r,one_variable_faces=n1,two_variable_faces=n2,exact_threshold=str(delta),
                         exact_mgf_coefficient=str(s),beta_onset=beta,minimum_compatible_period=12*(r+2)**4,
                         energy_tail_log_at_onset=float(energy_tail_log),mgf_tail_log_at_onset=float(mgf_tail_log),
                         parity_cells=occupied,parity_cell_vertices_disjoint=True,
                         parity_exact_mgf_coefficient=str(s/16),parity_minimum_period=12*nf,
                         parity_energy_tail_log_at_onset=float(parity_energy_log),
                         parity_mgf_tail_log_at_onset=float(parity_mgf_log)))
    return rows


def cover_checks():
    # e>8/3; monotonicity of exp(t)/t^4 for t>=40 then proves all later t.
    assert Fraction(8,3)**40>2**26*40**4
    rows=[]
    for log_beta in [40.,60.,80.,100.]:
        r=int(np.ceil(log_beta**2))
        log_ratio=log_beta-np.log(2)-np.log(2**23)-2*np.log(r)
        assert log_ratio>0
        rows.append(dict(log_hatted_beta=log_beta,cover_side=r,log_onset_margin=float(log_ratio)))
    return dict(exact_onset_comparison_passed=True,log_hatted_beta_sufficient=40,examples=rows)


def main():
    result=dict(status='quantitative_localized_fiber_checks_passed',abstract_perturbations=abstract_checks(),
                localized_faces=local_checks(),cubic_geometries=cube_checks(),logarithmic_covers=cover_checks(),
                explicit_threshold_formula='N1^2/[576(N1+4N2)]',
                cubic_beta_onset_multiplier=2**23,cubic_energy_ceiling=205,cubic_exponential_moment_ceiling=24,
                universal_statements_analytic_not_lean=True,actual_wilson_measure_sampled=False,
                selected_bare_input_cover_scale_application_analytic=True,
                selected_history_geometry_conditions_verified=False,actual_predictor_comparison_proved=False,
                actual_evolved_law_closure_proved=False,mass_gap_proved=False)
    paths=['scripts/probe_yang_mills_quantitative_fiber.py','scripts/probe_yang_mills_localized_fiber.py',
           'scripts/probe_yang_mills_linearized_blocking.py','scripts/probe_yang_mills_chessboard_energy.py',
           'data/yang_mills_chessboard_energy_diagnostic.json']
    result['source_sha256']={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}
    result['upstream_source_sha256']=json.loads((ROOT/'data/yang_mills_chessboard_energy_diagnostic.json').read_text())['reviewed_upstream_sha256']
    pin=ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'
    for p in ['YM/RG/History.lean','YM/Lattice/Scale.lean']:
        result['upstream_source_sha256'][p]=hashlib.sha256((pin/p).read_bytes()).hexdigest()
    (ROOT/'data/yang_mills_quantitative_fiber_diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],abstract_cases=len(result['abstract_perturbations']),
        local_cases=len(result['localized_faces']),eligible_local_cases=sum(x['threshold_condition_holds'] for x in result['localized_faces']),
        cubic_geometries=len(result['cubic_geometries']),mass_gap_proved=False)))


if __name__=='__main__':
    main()
