#!/usr/bin/env python3
"""Actual-vacuum conditional transfer identities on positive Wilson cubatures.

Uses the complete one-site pinned SU(2) Wilson words on an eight-point
positive S3 cubature in each link. Finite matrices audit the exact
conditional identities, not the continuous SU(2) spectrum.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT


def wilson_cubature(beta, magnetic_ratio):
    nodes=np.concatenate((np.eye(4),-np.eye(4)),axis=0)
    indices=np.array(list(itertools.product(range(8),repeat=3)))
    links=nodes[indices];count=len(indices)
    spatial=np.zeros(count)
    for mu,nu in itertools.combinations(range(3),2):
        spatial+=1-np.sum(links[:,mu]*links[:,nu],axis=1)
    spatial+=2*np.sum(1-links[:,:,0],axis=1)
    temporal=np.zeros((count,count))
    for mu in range(3):
        temporal+=1-links[:,mu]@links[:,mu].T
    w=np.exp(-magnetic_ratio*beta*spatial/2)
    C=np.exp(-beta*temporal)
    K=w[:,None]*C*w[None,:]/count
    # Positive power iteration avoids relative errors in very small
    # ground-state entries from an unconstrained eigensolver.
    h=np.ones(count)/math.sqrt(count)
    for iteration in range(10000):
        z=K@h;lam=float(np.linalg.norm(z));new=z/lam
        if np.max(abs(new-h))<2e-15:
            h=new;break
        h=new
    else:
        raise AssertionError('Perron iteration did not converge')
    lam=float(h@K@h);T=K/lam;P=T*h[None,:]/h[:,None]
    pi=h*h
    assert np.max(abs(P.sum(axis=1)-1))<3e-12
    assert np.max(abs(pi@P-pi))<3e-13
    return dict(indices=indices,h=h,pi=pi,P=P,T=T,C=C,w=w,
                Perron_relative_residual=float(np.max(abs(T@h/h-1))))


def case(beta,magnetic_ratio,block):
    d=wilson_cubature(beta,magnetic_ratio);indices=d['indices'];h=d['h'];pi=d['pi'];P=d['P'];T=d['T']
    count=len(pi);outside=[mu for mu in range(3) if mu not in block]
    _,groups=np.unique(indices[:,outside],axis=0,return_inverse=True)
    ngroups=int(groups.max()+1)
    masses=np.bincount(groups,weights=pi)
    E=(groups[:,None]==groups[None,:])*pi[None,:]/masses[groups][:,None]
    Esym=E*h[:,None]/h[None,:];Q=np.eye(count)-Esym
    assert np.max(abs(Esym-Esym.T))<3e-13
    assert np.max(abs(Esym@Esym-Esym))<3e-13
    R=P@E;epsilon=math.exp(-4*beta*len(block))
    ratio=float(np.min(P/R))
    residual=(P-epsilon*R)/(1-epsilon)
    stationary_error=float(np.max(abs(pi@R-pi)))
    assert ratio>=epsilon*(1-3e-11)
    assert np.min(residual)>-3e-13
    assert stationary_error<3e-13
    singular=float(linalg.svdvals(T@Q)[0])
    assert singular<=1-epsilon+3e-11
    # Orthonormal retained/fast columns in the actual vacuum norm.
    retained=np.zeros((count,ngroups));fast=[]
    for j in range(ngroups):
        keep=np.flatnonzero(groups==j);u=h[keep]/math.sqrt(masses[j])
        retained[keep,j]=u
        basis=linalg.null_space(u[None,:])
        lifted=np.zeros((count,len(keep)-1));lifted[keep]=basis;fast.append(lifted)
    fast=np.column_stack(fast)
    A=np.eye(count)-T;D=fast.T@A@fast
    mu=float(linalg.eigvalsh(D,subset_by_index=[0,0])[0])
    assert mu>=epsilon-3e-11
    global_form_min=float(linalg.eigvalsh(A-epsilon*Q/2,subset_by_index=[0,0])[0])
    assert global_form_min>-3e-12
    # An exact physical block elimination, retaining its induced norm.
    B=retained.T@A@fast;A00=retained.T@A@retained
    DinvBt=linalg.solve(D,B.T,assume_a='pos')
    S=A00-B@DinvBt;Z=np.eye(ngroups)+DinvBt.T@DinvBt
    inverse_norm=float(1/mu)
    assert inverse_norm<=1/epsilon*(1+1e-10)
    norm_ceiling=float(linalg.eigvalsh(Z,subset_by_index=[ngroups-1,ngroups-1])[0])
    assert norm_ceiling<=1/epsilon+3e-11
    full_gap=float(linalg.eigvalsh(A,subset_by_index=[1,1])[0])
    coarse_eigen=linalg.eigvalsh(S,Z)
    coarse_gap=float(coarse_eigen[1])
    lower=1/(1/coarse_gap+1/epsilon)
    assert lower<=full_gap+3e-11 and full_gap<=coarse_gap+3e-11
    # A conditionally centered source is controlled by the FULL inverse,
    # although that inverse need not preserve the conditional fast space.
    rng=np.random.default_rng(2026111901+int(10*beta)+len(block))
    source=Q@rng.normal(size=count);source/=np.linalg.norm(source)
    inverse_source=linalg.solve(A+np.outer(h,h),source,assume_a='pos')
    full_source_cost=float(source@inverse_source)
    assert full_source_cost<=2/epsilon+3e-11
    nodes=np.concatenate((np.eye(4),-np.eye(4)),axis=0)
    plaquette=np.sum(nodes[indices[:,0]]*nodes[indices[:,1]],axis=1)
    innovation=h*(plaquette-E@plaquette)
    innovation-=h*float(h@innovation)
    innovation_norm=float(innovation@innovation)
    innovation_inverse=linalg.solve(A+np.outer(h,h),innovation,assume_a='pos')
    innovation_cost=float(innovation@innovation_inverse)
    assert innovation_norm<=1+3e-13
    assert innovation_cost<=(2/epsilon)*innovation_norm+3e-13
    # Directly test the local r=h/w ratio, including noncommuting
    # configurations i,j,k among the original quaternion links.
    log_r=np.log(h/d['w']);maximum_osc=0.
    for j in range(ngroups):
        values=log_r[groups==j]
        maximum_osc=max(maximum_osc,float(values.max()-values.min()))
    assert maximum_osc<=2*beta*len(block)+3e-11
    return dict(beta=beta,magnetic_ratio=magnetic_ratio,block=list(block),
        cubature_states=count,retained_dimension=ngroups,fast_dimension=fast.shape[1],
        certified_elementary_epsilon=epsilon,actual_conditional_density_ratio_minimum=ratio,
        physical_transfer_fast_norm=singular,fast_norm_upper=1-epsilon,
        compressed_physical_fast_gap=mu,fast_inverse_norm=inverse_norm,
        induced_coarse_norm_maximum=norm_ceiling,
        full_physical_cubature_gap=full_gap,coarse_gap_in_induced_norm=coarse_gap,
        elementary_harmonic_lower=lower,global_form_difference_minimum=global_form_min,
        full_inverse_conditionally_centered_source_cost=full_source_cost,
        full_inverse_source_upper=2/epsilon,
        plaquette_innovation_norm_squared=innovation_norm,
        plaquette_innovation_full_inverse_cost=innovation_cost,
        plaquette_innovation_full_inverse_upper=2*innovation_norm/epsilon,
        local_log_r_oscillation=maximum_osc,local_log_r_upper=2*beta*len(block),
        stationary_resampling_error=stationary_error,Perron_relative_residual=d['Perron_relative_residual'])


def retained_slow_example():
    # A fast/slow product transfer: a genuine local fast estimate cannot
    # supply a positive bound on the retained slow channel.
    rows=[]
    for slow_gap in (.1,.01,.001):
        fast=np.array([[.75,.25],[.25,.75]])
        slow=np.array([[1-slow_gap/2,slow_gap/2],[slow_gap/2,1-slow_gap/2]])
        P=np.kron(slow,fast);E=np.kron(np.eye(2),np.ones((2,2))/2);Q=np.eye(4)-E
        basis=linalg.eigh(Q)[1][:,2:]
        fast_gap=float(linalg.eigvalsh(basis.T@(np.eye(4)-P)@basis)[0])
        full=float(linalg.eigvalsh(np.eye(4)-P)[1])
        assert abs(fast_gap-.5)<1e-12 and abs(full-slow_gap)<1e-12
        rows.append(dict(retained_gap=slow_gap,compressed_fast_gap=fast_gap,full_gap=full))
    return rows


if __name__=='__main__':
    with threadpool_limits(limits=1):
        rows=[]
        for beta,ratio,block in itertools.product((.2,1.,2.),(1.,3.),((0,),(0,1))):
            row=case(beta,ratio,block);rows.append(row);print(json.dumps(row),flush=True)
        slow=retained_slow_example()
    result=dict(status='PASS',high_level_Wilson_cubature_cases=len(rows),rows=rows,
        retained_slow_counterexamples=slow,
        scope='Positive eight-node SU(2) cubature of complete one-site pinned Wilson words; algebraic finite-matrix audit, not certified continuous spectra.',
        continuous_theorem='Actual continuous physical transfer: ||P Q_B||<=1-exp(-4 beta |B|), Q_B(I-P)Q_B>=exp(-4 beta |B|)Q_B, I-P>=exp(-4 beta |B|)Q_B/2.',
        physical_continuum_mass_gap_proved=False)
    (ROOT/'tmp/ym-swarm-connected-physical-diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
