#!/usr/bin/env python3
"""Exact transfer memory, Casimir-cutoff block algebra, and time errors.

Original pinned Wilson finite cubatures are diagnostics, not continuum
spectral certificates. No instantaneous coarse semigroup is assumed.
"""
import itertools
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_swarm_local_innovation_sweep import sphere_nodes


def audit_blocks(T, rank, label):
    size = len(T); I = np.eye(rank)
    C=T[:rank,:rank]; B=T[:rank,rank:]; D=T[rank:,rank:]
    Ifast=np.eye(size-rank)
    rho=float(linalg.svdvals(T[:,rank:])[0])
    assert rho < 1-1e-10
    assert linalg.eigvalsh(rho*rho*Ifast-B.T@B-D@D)[0]>-5e-12
    inv=linalg.inv(Ifast-D)
    S=I-C-B@inv@B.T
    Z=I+B@inv@inv@B.T
    assert linalg.eigvalsh(S)[0]>-5e-12
    assert linalg.eigvalsh(Z)[0]>=1-5e-12
    assert linalg.eigvalsh(Z)[-1]<=1/(1-rho*rho)+5e-12
    ev,frame=linalg.eigh(T); vacuum=frame[:,-1]
    assert abs(ev[-1]-1)<5e-12
    eta=vacuum[:rank]
    reconstructed=np.concatenate((eta,inv@B.T@eta))
    assert np.linalg.norm(reconstructed-vacuum)<1e-11
    assert abs(eta@Z@eta-1)<1e-11
    assert np.linalg.norm(S@eta)<1e-11
    pstar=(1+rho)/2
    band=frame[:,ev>=pstar]
    assert linalg.svdvals(band[rank:])[0]<=rho/pstar+1e-11
    Tmax=24
    memories=[]; Dk=Ifast.copy()
    for k in range(Tmax):
        M=B@Dk@B.T; memories.append(M)
        assert linalg.norm(M,2)<=rho**(k+2)+2e-12
        assert linalg.eigvalsh(M)[0]>-2e-12
        Dk=Dk@D
    powers=[np.eye(size)]
    for t in range(Tmax):
        powers.append(powers[-1]@T)
    X=[power[:rank,:rank] for power in powers]
    recurrence_error=0.
    for t in range(Tmax):
        pred=C@X[t]
        for k in range(t):
            pred=pred+memories[k]@X[t-1-k]
        recurrence_error=max(recurrence_error,linalg.norm(X[t+1]-pred,2))
    assert recurrence_error<1e-11
    truncation=[]
    for m in (0,1,3,8):
        eps=rho**(m+2)/(1-rho)
        Y=[I.copy()]
        maxerror=0.; maxcausal=0.; maxband=0.
        for t in range(Tmax):
            nexty=C@Y[t]
            for k in range(min(m,t)):
                nexty=nexty+memories[k]@Y[t-1-k]
            Y.append(nexty)
            exact=X[t+1]-Y[t+1]
            error=linalg.norm(exact,2); maxerror=max(maxerror,error)
            assert error<=math.expm1((t+1)*eps)+2e-11
            assert linalg.norm(Y[t+1],2)<=(1+eps)**(t+1)+2e-11
            if t+1<=m+1: assert error<2e-11
            # Independently assemble the exact causal defect, with the
            # order X M Y retained. Noncommuting matrices matter here.
            causal=np.zeros_like(I)
            for j in range(t):
                for k in range(m,t-j):
                    causal+=X[t-1-j-k]@memories[k]@Y[j]
            maxcausal=max(maxcausal,linalg.norm(exact-causal,2))
            banderror=linalg.norm(powers[t+1][:rank]@band-Y[t+1]@band[:rank],2)
            maxband=max(maxband,banderror)
            assert banderror<=rho*rho/pstar+math.expm1((t+1)*eps)+2e-11
            if m==0:
                assert error<=t*rho*rho/(1-rho)+2e-11
        assert maxcausal<2e-11
        truncation.append(dict(memory_terms=m,tail_bound=eps,max_time_error=maxerror,
                               exact_causal_identity_error=maxcausal,max_band_error=maxband))
    spectral=[]
    for p in (1.,pstar):
        res=linalg.inv(p*Ifast-D)
        Sigma=B@res@B.T
        Zp=I+B@res@res@B.T
        assert linalg.eigvalsh(Zp)[-1]<=p*p/(p*p-rho*rho)+1e-11
        z=1-p
        R=z*z*B@inv@inv@res@B.T
        Fexact=p*I-C-Sigma
        assert linalg.norm(Fexact-(S-z*Z-R),2)<2e-11
        assert linalg.eigvalsh(R)[0]>-2e-12
        assert linalg.norm(R,2)<=z*z*rho*rho/((p-rho)*(1-rho*rho))+2e-11
        for m in (0,1,3,8):
            trunc=sum((memories[k]/p**(k+1) for k in range(m)),start=np.zeros_like(I))
            tail=linalg.norm(Sigma-trunc,2)
            bound=rho*rho*(rho/p)**m/(p-rho)
            assert tail<=bound+2e-11
        spectral.append(dict(p=p,metric_max=float(linalg.eigvalsh(Zp)[-1]),
                             spectral_remainder_norm=float(linalg.norm(R,2))))
    for m in (0,1,3,8):
        Sm=I-C-sum(memories[:m],start=np.zeros_like(I))
        Zm=I+sum(((k+1)*memories[k] for k in range(m)),start=np.zeros_like(I))
        assert linalg.eigvalsh(Sm-S)[0]>-2e-11
        assert linalg.eigvalsh(Z-Zm)[0]>-2e-11
        assert linalg.norm(Sm-S,2)<=rho**(m+2)/(1-rho)+2e-11
        assert linalg.norm(Z-Zm,2)<=rho**(m+2)*((m+1)-m*rho)/(1-rho)**2+2e-11
    return dict(label=label,dimension=size,retained_rank=rank,rho=rho,
                metric_max=float(linalg.eigvalsh(Z)[-1]),metric_bound=1/(1-rho*rho),
                recurrence_error=recurrence_error,truncation_checks=truncation,
                spectral_checks=spectral)


def noncommuting_checks():
    rng=np.random.default_rng(20261116831); rows=[]
    for size in (6,10,14):
        rank=size//2
        for angle in (.05,.2,.5):
            ortho,_=linalg.qr(rng.normal(size=(size-1,size-1)))
            basis=np.eye(size); basis[1:,1:]=ortho
            # Rotate the top eigenvector into the eliminated channel;
            # no vacuum-preserving projection is silently imposed.
            plane=np.eye(size); c=math.cos(angle); s=math.sin(angle)
            plane[0,0]=plane[-1,-1]=c; plane[-1,0]=s; plane[0,-1]=-s
            basis=plane@basis
            eigen=np.concatenate(([1.],rng.uniform(.02,.65,size-1)))
            T=(basis*eigen)@basis.T
            rows.append(audit_blocks(T,rank,dict(kind='noncommuting',size=size,angle=angle)))
    return rows


def original_Wilson_checks():
    nodes=qexp(np.array([[0.,0.,0.],[.9,.2,0.],[0.,.8,.3],[.1,0.,1.1]]))
    ix=np.array(list(itertools.product(range(4),repeat=2)))
    field=nodes[ix]
    comm=qmul(qmul(qmul(field[:,0],field[:,1]),qinv(field[:,0])),qinv(field[:,1]))
    spatial=1-comm[:,0]
    gram=np.einsum('ied,jed->ij',field,field)
    # F averages the first original link with the uniform positive
    # cubature; its range is the constant local representation tensor
    # the full second-link space. This projection is independent of h.
    F=np.zeros((len(ix),len(ix)))
    for i in range(len(ix)):
        F[i,ix[:,1]==ix[i,1]]=1/4
    fev,U=linalg.eigh(F); order=np.argsort(fev)[::-1]; U=U[:,order]
    rows=[]
    for beta in (.1,.4,1.):
        for magnetic in (.5,1.):
            w=np.exp(-magnetic*beta*spatial/2)
            K=w[:,None]*np.exp(beta*(gram-2))*w[None,:]
            ev,vec=linalg.eigh(K)
            assert ev[0]>-2e-13
            h=vec[:,-1]
            if h.sum()<0:h=-h
            assert h.min()>0
            T=K/ev[-1]
            assert np.linalg.norm(T@h-h)<2e-13
            rows.append(audit_blocks(U.T@T@U,4,dict(kind='original_pinned_Wilson',
                                     beta=beta,spatial_weight=magnetic)))
    return rows


def positive_sphere_counterexamples():
    nodes,weights=sphere_nodes(); u=2*nodes[:,0]
    assert abs(weights@u)<1e-15 and abs(weights@(u*u)-1)<2e-15
    rows=[]
    for rho in (.02,.05,.15,.3):
        h=math.sqrt(1-rho*rho)+rho*u
        assert h.min()>0
        assert abs(weights@(h*h)-1)<3e-15
        C=float(weights@h)**2
        tail=h-float(weights@h)
        measured=math.sqrt(float(weights@(tail*tail)))
        assert abs(measured-rho)<1e-14
        Z=1+rho*rho/(1-rho*rho)
        assert abs(Z-1/(1-rho*rho))<1e-14
        time=math.ceil(1/(rho*rho))
        error=C-C**time
        assert error>.5
        # Exact static memory sum cancels the apparent constant defect.
        assert abs(1-C-(1-rho*rho)*rho*rho/(1-rho*rho))<2e-14
        rows.append(dict(rho=rho,positive_kernel_min=float(h.min()**2),
                         vacuum_norm=float(weights@(h*h)),measured_QT=measured,
                         sharp_metric=Z,time=time,instant_compression_error=error))
    return rows


def factorized_exterior_checks():
    rng=np.random.default_rng(20261116832); rows=[]
    for trial in range(3):
        U,_=linalg.qr(rng.normal(size=(4,4)))
        V,_=linalg.qr(rng.normal(size=(3,3)))
        TB=(U*np.array([1.,.6,.3,.1]))@U.T
        TE=(V*np.array([1.,.7,.2]))@V.T
        T=np.kron(TB,TE); rank=6
        B=T[:rank,rank:]; D=T[rank:,rank:]
        BB=TB[:2,2:]; DB=TB[2:,2:]
        errors=[]
        for k in (0,1,4):
            actual=B@np.linalg.matrix_power(D,k)@B.T
            factor=np.kron(BB@np.linalg.matrix_power(DB,k)@BB.T,
                           np.linalg.matrix_power(TE,k+2))
            errors.append(float(linalg.norm(actual-factor,2)))
        assert max(errors)<2e-14
        rows.append(dict(trial=trial,memory_orders=[0,1,4],factorization_errors=errors))
    return rows


def main():
    with threadpool_limits(limits=1):
        generic=noncommuting_checks(); wilson=original_Wilson_checks()
        sphere=positive_sphere_counterexamples(); exterior=factorized_exterior_checks()
    result=dict(status='PASS',high_level_checks=sum(map(len,(generic,wilson,sphere,exterior))),
                scope='Exact memory and stable-norm algebra with original pinned Wilson finite cubatures; no continuum mass claim.',
                noncommuting_transfer_blocks=generic,original_Wilson_blocks=wilson,
                positive_S3_vacuum_loss=sphere,factorized_exterior_memory=exterior)
    dest=ROOT/'tmp'/'ym-swarm-representation-memory-diagnostic.json'
    dest.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],high_level_checks=result['high_level_checks'],
                         diagnostic=str(dest)),indent=2))


if __name__=='__main__':
    main()
