#!/usr/bin/env python3
"""Actual-path layer algebra and original Wilson composition obstructions.

Finite transfer spectra are diagnostics, not continuous Wilson spectra.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from scipy.special import ive
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp,qmul,qinv
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_energy_generator import gradients


def bridge_refresh(K,P,indices,block):
    count=len(K); C=np.zeros_like(K)
    outside=[j for j in range(indices.shape[1]) if j not in block]
    for x in range(count):
        keep=np.ones(count,dtype=bool)
        for j in outside:
            keep&=indices[:,j]==indices[x,j]
        # Conditional center law is K(l,y)K(y,r): its unknown Perron
        # factors cancel exactly. Both true neighboring marginals remain.
        den=K[:,keep]@K[keep,:]
        weight=np.outer(P[x],P[x])/den
        C[x,keep]=np.einsum('ly,lr,yr->y',K[:,keep],weight,K[keep,:])
    return C


def finite_path_checks():
    rng=np.random.default_rng(2026111691)
    q=rng.normal(size=(4,4));q/=np.linalg.norm(q,axis=1)[:,None]
    indices=np.array(list(itertools.product(range(4),repeat=2)))
    fields=q[indices]
    comm=qmul(qmul(qmul(fields[:,0],fields[:,1]),qinv(fields[:,0])),qinv(fields[:,1]))
    spatial=1-comm[:,0]
    gram=np.einsum('ied,jed->ij',fields,fields)
    rows=[]
    for beta in (.1,.5,1.,2.):
        for bias in (0.,.4):
            endpoint=np.exp(-beta*spatial/2+bias*rng.normal(size=len(indices)))
            K=endpoint[:,None]*np.exp(beta*(gram-2))*endpoint[None,:]
            ev,U=linalg.eigh(K);h=U[:,-1]
            if h.sum()<0:h=-h
            assert h.min()>0
            T=K/ev[-1];P=T*h[None,:]/h[:,None]
            pi=h*h;I=np.eye(len(K));layer=[];checks=[]
            for B in ((0,),(1,),(0,1)):
                C=bridge_refresh(K,P,indices,B)
                symmetric=h[:,None]*C/h[None,:]
                assert np.linalg.norm(C@np.ones(len(K))-1)<2e-12
                assert np.linalg.norm(symmetric-symmetric.T)<2e-12
                eigen=linalg.eigvalsh(symmetric)
                assert eigen[0]>-2e-12 and eigen[-1]<1+2e-12
                margin=float(linalg.eigvalsh(symmetric-T@T)[0])
                assert margin>-3e-12
                if len(B)==1:layer.append(symmetric)
                checks.append(dict(block=list(B),global_comparison_min=margin))
            innovation=I-sum(layer)/len(layer)
            value,frame=linalg.eigh(innovation);eta=.2
            fast=frame[:,value>=eta]
            assert fast.shape[1]>0
            D=fast.T@(I-T@T)@fast
            fast_gap=float(linalg.eigvalsh(D)[0])
            assert fast_gap>=eta-3e-12
            assert np.linalg.norm(innovation@h)<3e-12
            aev,avec=linalg.eigh(I-T@T)
            inverse=(avec[:,aev>1e-10]/aev[aev>1e-10])@avec[:,aev>1e-10].T
            F=rng.normal(size=len(K));g=innovation@F
            source_cost=float(g@inverse@g);source_bound=float(F@innovation@F)
            assert source_cost<=source_bound+3e-11
            gfast=fast@(fast.T@F)
            assert gfast@inverse@gfast<=gfast@gfast/eta+3e-11
            rows.append(dict(beta=beta,endpoint_bias=bias,block_checks=checks,
                             eta=eta,retained_dimension=int(sum(value<eta)),
                             actual_two_step_fast_gap=fast_gap,
                             actual_two_step_gap=float(linalg.eigvalsh(I-T@T)[1]),
                             full_inverse_innovation_source_cost=source_cost,
                             full_inverse_innovation_source_bound=source_bound))
    return rows


def original_collar_checks():
    rng=np.random.default_rng(2026111693)
    _,edges,faces,_,_=lattice(4,4)
    x=(1,1,1,1);left=(0,1,1,1)
    selected=[edges[(left,0)],edges[(x,0)],edges[(x,3)]]
    touched=np.any(np.isin(faces,selected),axis=1)
    assert int(touched.sum())==16
    rows=[]
    for trial in range(6):
        a,b,r=qexp(rng.normal(size=(3,3)))
        field=np.zeros((len(edges),4));field[:,0]=1
        field[selected]=np.array([qinv(a),b,r])
        hol=gradients(field,faces[touched])[0]
        original=float(hol[:,0].sum())
        expected=5*a[0]+5*b[0]+4*r[0]+r@a+r@b
        assert abs(original-expected)<2e-13
        rows.append(dict(trial=trial,touched_faces=int(touched.sum()),
                         original_trace_sum=original,three_link_formula=float(expected)))
    return rows


def temporal_marginal_checks():
    rows=[]
    def log_z(t):
        return 0. if t==0 else math.log(2*ive(1,t)/t)+t
    for beta in (.05,.2,1.,3.,10.):
        def weight(s,t):
            a=qexp(np.array([s,0.,0.]));b=qexp(np.array([t,0.,0.]))
            return 5*beta*(a[0]+b[0])+log_z(beta*np.linalg.norm(np.array([4.,0.,0.,0.])+a+b))
        def mixed(t):
            return (weight(t,t)-weight(t,-t)-weight(-t,t)+weight(-t,-t))/(4*t*t)
        exact=beta*ive(2,6*beta)/ive(1,6*beta)/6
        observed=(4*mixed(.001)-mixed(.002))/3
        assert abs(observed-exact)<4e-8
        assert exact>0
        rows.append(dict(beta=beta,original_temporal_marginal_mixed_derivative=float(observed),
                         exact_Bessel_expression=float(exact)))
    return rows


def actual_weight_cancellation_checks():
    # Q8 is an exact degree-two quaternion cubature for the zero Haar
    # integral of an adjoint character. The analytical cancellation uses
    # arbitrary true positive h; these h choices merely audit that algebra.
    q=np.concatenate((np.eye(4),-np.eye(4)))
    indices=np.array(list(itertools.product(range(8),repeat=3)))
    field=q[indices]
    char=lambda v:4*v[...,0]**2-1
    G=np.prod(char(field),axis=1)
    pairs=char(qmul(field[:,0],field[:,1]))+char(qmul(field[:,1],field[:,2]))
    triple=char(qmul(qmul(field[:,0],field[:,1]),field[:,2]))
    blocks=[B for r in (1,2,3) for B in itertools.combinations(range(3),r)]
    rows=[]
    for strength in (0.,.2,.7):
        h=np.exp(strength*(.3*pairs+.2*triple));pi=h*h;pi/=pi.sum()
        F=G/(h*h);F/=math.sqrt(float(pi@(F*F)))
        errors=[]
        for B in blocks:
            outside=[j for j in range(3) if j not in B]
            keys=indices[:,outside] if outside else np.zeros((len(indices),1),int)
            _,inverse=np.unique(keys,axis=0,return_inverse=True)
            total=np.bincount(inverse,weights=pi*F)
            mass=np.bincount(inverse,weights=pi)
            errors.append(float(np.max(abs(total/mass))))
        assert max(errors)<3e-12
        assert abs(pi@F)<3e-13
        rows.append(dict(positive_weight_strength=strength,nonempty_blocks=len(blocks),
                         maximum_conditional_mean_error=max(errors),
                         sum_of_innovation_energies=float(len(blocks)),
                         any_positive_transfer_defect_energy_ceiling=1.))
    return rows


def gaussian_sanity_checks():
    rows=[]
    for f in (1e-4,.01,.1,.5,1.,3.):
        q=math.exp(-f);r=2*q*q/(1+q*q)
        conditional=(1-q*q)/(1+q*q)
        resampled_variance=2*q*q*(1-q*q)/(1+q*q)**2+conditional
        assert abs(resampled_variance-(1-r*r))<3e-15
        for degree in (1,2,3,8):
            ratio=(1-r**degree)/(1-q**(2*degree))
            assert .5-1e-12<=ratio<=1+1e-12
        rows.append(dict(frequency=f,physical_two_step_singlet_defect=1-q**4,
                         conditional_refresh_singlet_defect=1-r*r,
                         ratio=(1-r*r)/(1-q**4)))
    return rows


def coloring_checks():
    rows=[]
    for n in (4,6):
        _,edges,faces,_,_=lattice(n,3)
        color=np.empty(len(edges),int)
        for (x,mu),e in edges.items():
            color[e]=2*mu+sum(x[nu] for nu in range(3) if nu!=mu)%2
        assert all(len(set(color[p]))==4 for p in faces)
        count=np.bincount(color,minlength=6)
        assert np.all(count==n**3//2)
        rows.append(dict(side=n,six_layer_sizes=count.tolist(),all_faces_have_distinct_colors=True))
    return rows


def main():
    with threadpool_limits(limits=1):
        path=finite_path_checks();collar=original_collar_checks()
        marginal=temporal_marginal_checks();cancel=actual_weight_cancellation_checks()
        gaussian=gaussian_sanity_checks();color=coloring_checks()
    result=dict(status='PASS',scope='Exact actual-path comparison and original conditional Wilson collar; finite matrix spectra are diagnostics only.',
                high_level_checks=len(path)+len(collar)+len(marginal)+len(cancel)+len(gaussian)+len(color),
                finite_true_stationary_path_checks=path,original_Wilson_three_link_checks=collar,
                temporal_marginal_nonfactorization=marginal,weighted_character_cancellation=cancel,
                Gaussian_long_mode_sanity=gaussian,six_color_partition=color)
    dest=ROOT/'tmp'/'ym-swarm-physical-fast-channel-diagnostic.json'
    dest.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],high_level_checks=result['high_level_checks'],
                         diagnostic=str(dest),last_Gaussian_check=gaussian[0]),indent=2))


if __name__=='__main__':
    main()
