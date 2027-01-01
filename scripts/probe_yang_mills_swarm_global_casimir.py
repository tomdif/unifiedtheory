#!/usr/bin/env python3
"""Global energy-budget counts, exact Perron rotations, and composition tests.

Finite positive original-word cubatures test operator algebra, not continuous
Wilson spectra. Tensor examples are evaluated by exact product formulas.
"""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_swarm_connected_physical import wilson_cubature


def rank_case(links,ell):
    budget=math.floor(links*ell)
    single=[(l*(l+2),(l+1)**2) for l in range(math.isqrt(budget+1))]
    counts=[0]*(budget+1);counts[0]=1
    for _ in range(links):
        new=[0]*(budget+1)
        for old,count in enumerate(counts):
            if count:
                for energy,multiplicity in single:
                    if old+energy<=budget:new[old+energy]+=count*multiplicity
        counts=new
    rank=sum(counts)
    C0=math.e*(1+3*math.sqrt(math.pi)/4)
    log_upper=links*(math.log(C0)+1.5*math.log1p(ell))
    assert math.log(rank)<=log_upper+1e-12
    return dict(links=links,energy_per_link=ell,total_budget=budget,exact_continuous_representation_rank=rank,
        log_rank=math.log(rank),log_rank_upper=log_upper)


def global_case(beta):
    data=wilson_cubature(beta,1.);T=data['T'];h=data['h'];count=len(h)
    nodes=np.concatenate((np.eye(4),-np.eye(4)),axis=0)
    low=np.column_stack((np.ones(8)/math.sqrt(8),nodes/math.sqrt(2)))
    rest=linalg.null_space(low.T);local=np.column_stack((low,rest))
    # On this cubature the three remaining coordinate-square modes are
    # evaluated degree2 harmonics. Full continuous multiplicities are not
    # represented; continuous counting is tested separately above.
    local_energy=np.array([0.]+[3.]*4+[8.]*3)
    basis=np.kron(np.kron(local,local),local)
    energy=(local_energy[:,None,None]+local_energy[None,:,None]+local_energy[None,None,:]).reshape(-1)
    ell=162*beta;budget=3*ell
    retained=basis[:,energy<=budget];fast=basis[:,energy>budget]
    rho=float(linalg.svdvals(T@fast)[0]);alpha=81*beta/ell
    assert rho*rho<=alpha+2e-12
    fh=retained@(retained.T@h);c=float(np.linalg.norm(fh));u=fh/c
    tail=float(np.linalg.norm(h-fh));assert tail*tail<=alpha/6+3e-12
    J=np.outer(h,u)-np.outer(u,h);U=np.eye(count)+J+J@J/(1+c)
    rotated=U@retained;qrot=U@fast
    vacuum_error=float(np.linalg.norm(h-rotated@(rotated.T@h)))
    assert vacuum_error<3e-12
    unitarity_error=float(np.max(abs(U.T@U-np.eye(count))))
    assert unitarity_error<3e-12
    rotated_rho=float(linalg.svdvals(T@qrot)[0]);sharp=rho/c
    assert rotated_rho<=sharp+3e-12
    D=qrot.T@(np.eye(count)-T@T)@qrot
    gap=float(linalg.eigvalsh(D)[0]);assert gap>=1-sharp*sharp-3e-12
    # Exact all-input Casimir quantity in this diagnostic discretization.
    deriv=(np.sqrt(energy)[:,None]*(basis.T@T))
    derivative_norm=float(linalg.svdvals(deriv)[0]**2)
    assert derivative_norm<=81*beta*3+3e-12
    return dict(beta=beta,cubature_states=count,links=3,total_energy_budget=budget,
        raw_global_rank=retained.shape[1],raw_tail_norm=rho,conditional_vacuum_tail=tail,
        rank_preserving_adapted_tail_norm=rotated_rho,sharp_actual_rotation_upper=sharp,
        universal_rotation_squared_upper=alpha/(1-alpha/6),
        adapted_two_step_fast_gap=gap,vacuum_preservation_error=vacuum_error,
        rotation_unitarity_error=unitarity_error,
        discrete_all_input_Casimir_norm=derivative_norm,analytical_smoothing_ceiling=81*beta*3)


def product_band_case(t):
    epsilon=t**4;copies=math.ceil(t**-2)
    h=np.ones(4)/2;v=np.array([1.,1.,-1.,-1.])/2;w=np.array([1.,-1.,0.,0.])/math.sqrt(2)
    T=np.outer(h,h)+(1-epsilon)*np.outer(v,v)
    q=t*v+math.sqrt(1-t*t)*w;G=np.eye(4)-np.outer(q,q)
    assert T.min()>0 and linalg.eigvalsh(T)[0]>-2e-14
    assert np.linalg.norm(G@h-h)<1e-14
    eigen=math.exp(copies*math.log1p(-epsilon))
    tail=-math.expm1(copies*math.log1p(-t*t))
    # Independent small tensor matrix check, with no diagonal-spectrum shortcut.
    pair_v=np.kron(v,v);pairT=np.kron(T,T);pairG=np.kron(G,G)
    assert np.linalg.norm(pairT@pair_v-(1-epsilon)**2*pair_v)<1e-14
    pair_tail=float(np.linalg.norm(pair_v-pairG@pair_v)**2)
    assert abs(pair_tail-(1-(1-t*t)**2))<1e-14
    return dict(t=t,copies=copies,one_link_fast_tail=(1-epsilon)*t,
        physical_product_eigenvalue=eigen,physical_product_defect=1-eigen,
        low_band_product_cutoff_loss_squared=tail,transferred_product_loss_squared=eigen*eigen*tail,
        independent_two_copy_matrix_tail=pair_tail)


def pinned_vacuum_case(beta):
    q=np.concatenate((np.eye(4),-np.eye(4)),axis=0)
    w=np.exp(2*beta*q[:,0]);K=w[:,None]*np.exp(beta*(q@q.T))*w[None,:]/8
    eig,vec=linalg.eigh(K);h=vec[:,-1]
    if h.sum()<0:h=-h
    assert h.min()>0
    f=np.ones(8)/math.sqrt(8);delta=1-float(f@h)**2
    assert delta>0
    copies=math.ceil(1/delta)
    overlap_squared=math.exp(copies*math.log1p(-delta))
    image=K@np.ones(8)
    assert image[0]>image[1] and image[1]>image[4]
    return dict(beta=beta,cubature_states=8,actual_one_link_vacuum_tail_squared=delta,
        copies=copies,exact_product_vacuum_retained_norm_squared=overlap_squared,
        true_product_vacuum_transfer_eigenvalue=1.,
        one_link_Perron_residual=float(np.linalg.norm(K@h-eig[-1]*h)))


if __name__=='__main__':
    with threadpool_limits(limits=1):
        counts=[rank_case(m,ell) for m in (1,2,3,8) for ell in (.5,2.,6.)]
        global_rows=[]
        for beta in (.005,.01,.02,.03):
            row=global_case(beta);global_rows.append(row);print(json.dumps(row),flush=True)
        products=[product_band_case(t) for t in (.25,.1,.05,.02,.01)]
        pinned=[pinned_vacuum_case(beta) for beta in (.001,.01,.05)]
    result=dict(status='PASS',date='2026-11-16',high_level_cases=len(counts)+len(global_rows)+len(products)+len(pinned),
        representation_count_cases=len(counts),actual_original_word_global_rotation_cases=len(global_rows),
        vacuum_preserving_low_band_product_cases=len(products),pinned_original_word_vacuum_cases=len(pinned),
        representation_counts=counts,global_rotation_rows=global_rows,product_low_band_rows=products,pinned_vacuum_rows=pinned,
        scope='Continuous rank counting and exact product algebra; finite original-word positive cubatures test actual Perron/global rotation identities, not full continuous Wilson spectra.',
        physical_continuum_mass_gap_proved=False)
    (ROOT/'tmp/ym-swarm-global-casimir-diagnostic.json').write_text(json.dumps(result,indent=2)+'\n')
