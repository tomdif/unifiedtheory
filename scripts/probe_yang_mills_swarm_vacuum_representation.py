#!/usr/bin/env python3
"""Complete actual-vacuum fiber adaptations and physical Schur matrices.

Positive quaternion cubatures audit original-word linear algebra;
continuous Casimir smoothing is proved analytically in the companion note.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_connected_physical import wilson_cubature


def lift_columns(groups,blocks):
    count=len(groups);total=sum(x.shape[1] for x in blocks)
    out=np.zeros((count,total));start=0
    for group,columns in enumerate(blocks):
        keep=np.flatnonzero(groups==group);width=columns.shape[1]
        out[np.ix_(keep,np.arange(start,start+width))]=columns
        start+=width
    return out


def schur_check(T,h,retained,fast,power,rho):
    count=len(T);Ts=T if power==1 else T@T;A=np.eye(count)-Ts
    D=fast.T@A@fast;B=retained.T@A@fast
    mu=float(linalg.eigvalsh(D)[0]);lower=1-rho**power
    assert mu>=lower-2e-12
    inverse_B=linalg.solve(D,B.T,assume_a='pos')
    S=retained.T@A@retained-B@inverse_B
    Z=np.eye(retained.shape[1])+inverse_B.T@inverse_B
    metric_max=float(linalg.eigvalsh(Z)[-1]);metric_upper=1/(1-rho*rho)
    assert metric_max<=metric_upper+3e-11
    vacuum=retained.T@h
    kernel_error=float(np.linalg.norm(S@vacuum))
    metric_vacuum_error=float(np.linalg.norm(Z@vacuum-vacuum))
    assert kernel_error<2e-11 and metric_vacuum_error<2e-11
    full_gap=float(linalg.eigvalsh(A)[1])
    coarse_gap=float(linalg.eigvalsh(S,Z)[1])
    harmonic_lower=1/(1/coarse_gap+1/lower)
    assert harmonic_lower<=full_gap+3e-11 and full_gap<=coarse_gap+3e-11
    extension=retained-fast@inverse_B
    metric_identity=float(np.max(abs(extension.T@extension-Z)))
    energy_identity=float(np.max(abs(extension.T@A@extension-S)))
    assert metric_identity<4e-12 and energy_identity<4e-12
    return dict(physical_steps=power,compressed_fast_gap=mu,certified_fast_lower=lower,
        induced_metric_max=metric_max,metric_upper=metric_upper,
        vacuum_kernel_error=kernel_error,metric_vacuum_error=metric_vacuum_error,
        harmonic_metric_identity_error=metric_identity,harmonic_energy_identity_error=energy_identity,
        full_cubature_gap=full_gap,retained_gap_in_harmonic_metric=coarse_gap,
        harmonic_gap_lower=harmonic_lower)


def case(beta,magnetic_ratio,block):
    data=wilson_cubature(beta,magnetic_ratio)
    T=data['T'];h=data['h'];indices=data['indices'];count=len(h)
    nodes=np.concatenate((np.eye(4),-np.eye(4)),axis=0)
    basis=np.column_stack((np.ones(8)/math.sqrt(8),nodes/math.sqrt(2)))
    assert np.max(abs(basis.T@basis-np.eye(5)))<1e-14
    local=basis
    for _ in range(len(block)-1):local=np.kron(local,basis)
    F=local@local.T;raw_fast=linalg.null_space(local.T)
    outside=[mu for mu in range(3) if mu not in block]
    _,groups=np.unique(indices[:,outside],axis=0,return_inverse=True)
    ngroups=int(groups.max()+1)
    joined=[];rotated=[];raw_retained=[];raw_complement=[]
    maximum_tail=0.;maximum_rotation_error=0.;maximum_angle_error=0.
    for group in range(ngroups):
        keep=np.flatnonzero(groups==group);k=h[keep]/np.linalg.norm(h[keep])
        residual=k-F@k;t=float(np.linalg.norm(residual));maximum_tail=max(maximum_tail,t)
        c=float(np.linalg.norm(F@k));u=(F@k)/c
        J=np.outer(k,u)-np.outer(u,k)
        U=np.eye(len(k))+J+J@J/(1+c)
        maximum_rotation_error=max(maximum_rotation_error,
            float(np.max(abs(U.T@U-np.eye(len(k))))),float(np.linalg.norm(U@u-k)))
        rot=U@local;rotated.append(rot)
        if t>1e-11:joined.append(np.column_stack((local,residual/t)))
        else:joined.append(local)
        angle=float(linalg.svdvals(rot@rot.T-F)[0])
        maximum_angle_error=max(maximum_angle_error,abs(angle-t))
        raw_retained.append(local);raw_complement.append(raw_fast)
    rawfast=lift_columns(groups,raw_complement)
    raw_rho=float(linalg.svdvals(T@rawfast)[0])
    assert raw_rho<1
    results=[]
    for name,fibers in [('conditional_vacuum_join',joined),('rank_preserving_rotation',rotated)]:
        ret=lift_columns(groups,fibers)
        fast=lift_columns(groups,[linalg.null_space(x.T) for x in fibers])
        assert np.max(abs(ret.T@ret-np.eye(ret.shape[1])))<2e-11
        assert np.max(abs(fast.T@ret))<2e-12
        vacuum_error=float(np.linalg.norm(h-ret@(ret.T@h)));assert vacuum_error<3e-11
        rho=float(linalg.svdvals(T@fast)[0])
        inherited=raw_rho if name=='conditional_vacuum_join' else raw_rho+maximum_tail
        assert rho<=inherited+2e-12 and rho<1
        # h times every exterior function is retained, not just global h.
        rng=np.random.default_rng(2026112100+len(block))
        module=h*rng.normal(size=ngroups)[groups]
        module_error=float(np.linalg.norm(module-ret@(ret.T@module)))
        assert module_error<6e-11
        results.append(dict(adaptation=name,retained_dimension=ret.shape[1],fast_dimension=fast.shape[1],
            local_fiber_rank_min=min(x.shape[1] for x in fibers),local_fiber_rank_max=max(x.shape[1] for x in fibers),
            actual_fast_transfer_norm=rho,inherited_tail_bound=inherited,
            vacuum_preservation_error=vacuum_error,exterior_module_preservation_error=module_error,
            complete_Schur_checks=[schur_check(T,h,ret,fast,s,rho) for s in (1,2)]))
    assert maximum_rotation_error<3e-12 and maximum_angle_error<3e-12
    return dict(beta=beta,magnetic_ratio=magnetic_ratio,block=list(block),cubature_states=count,
        exterior_fibers=ngroups,raw_representation_fiber_rank=local.shape[1],raw_cutoff_tail_norm=raw_rho,
        maximum_conditional_vacuum_tail=maximum_tail,maximum_rotation_unitarity_error=maximum_rotation_error,
        maximum_principal_angle_identity_error=maximum_angle_error,adaptations=results)


def compressed_not_global():
    h=np.ones(4)/2;v=np.array([1.,1.,-1.,-1.])/2
    w=np.array([1.,-1.,0.,0.])/math.sqrt(2);theta=.25
    q=math.sqrt(theta)*v+math.sqrt(1-theta)*w;rows=[]
    for epsilon in (.1,.01,.001,.0001):
        T=np.outer(h,h)+(1-epsilon)*np.outer(v,v)
        A=np.eye(4)-T@T
        assert T.min()>0 and linalg.eigvalsh(T)[0]>-1e-14
        rho=float(np.linalg.norm(T@q));D=float(q@A@q)
        cost=float(q@linalg.solve(A+np.outer(h,h),q,assume_a='pos'))
        exact=theta/(2*epsilon-epsilon*epsilon)+1-theta
        assert abs(cost-exact)<1e-8*exact
        assert abs(D-(1-theta*(1-epsilon)**2))<1e-13
        rows.append(dict(epsilon=epsilon,positive_entry_minimum=float(T.min()),
            fast_transfer_norm=rho,compressed_two_step_gap=D,full_inverse_form=cost,
            exact_full_inverse_form=exact,physical_gap=2*epsilon-epsilon*epsilon))
    return rows


if __name__=='__main__':
    with threadpool_limits(limits=1):
        rows=[]
        settings=list(itertools.product((.2,.8,1.5),(1.,3.)))
        for beta,magnetic in settings:
            row=case(beta,magnetic,(0,));rows.append(row);print(json.dumps(row),flush=True)
        for beta in (.2,.8):
            row=case(beta,1.,(0,1));rows.append(row);print(json.dumps(row),flush=True)
        counterexamples=compressed_not_global()
    result=dict(status='PASS',date='2026-11-16',high_level_actual_Perron_cubature_cases=len(rows),
        nested_vacuum_adaptations=sum(len(r['adaptations']) for r in rows),
        nested_complete_Schur_matrices=sum(len(a['complete_Schur_checks']) for r in rows for a in r['adaptations']),
        high_level_compressed_not_global_cases=len(counterexamples),rows=rows,counterexamples=counterexamples,
        scope='Original pinned Wilson positive quaternion cubatures test actual-vacuum adaptation and complete operator algebra. Continuous Haar Casimir estimates are analytical, not cubature-certified.',
        physical_continuum_mass_gap_proved=False)
    (ROOT/'tmp/ym-swarm-vacuum-representation-diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
