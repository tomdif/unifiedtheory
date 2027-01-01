#!/usr/bin/env python3
"""Original Wilson memory factorization, connected scores and domain test."""
import itertools
import json
import math

import mpmath as mp
import numpy as np
from scipy import linalg, sparse
from scipy.sparse.linalg import spsolve
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp,qmul
from probe_yang_mills_reflection_critical import lattice
from probe_yang_mills_energy_generator import gradients


def original_word_checks():
    _,edges,faces,_,_=lattice(6,3)
    selected=[edges[((0,j,0),0)] for j in range(4)]
    touched=np.any(np.isin(faces,selected),axis=1)
    assert touched.sum()==13
    rng=np.random.default_rng(20261116931); rows=[]
    for trial in range(5):
        q=qexp(rng.normal(size=(4,3)))
        field=np.zeros((len(edges),4));field[:,0]=1;field[selected]=q
        actual=float(gradients(field,faces[touched])[0][:,0].sum())
        formula=float(sum(q[j]@q[j+1] for j in range(3))
                      +3*q[0,0]+2*q[1,0]+2*q[2,0]+3*q[3,0])
        assert abs(actual-formula)<4e-13
        rows.append(dict(trial=trial,original_faces=13,original_trace_sum=actual,
                         exact_chain_trace_sum=formula))
    e=selected[0]; incident=faces[np.any(faces==e,axis=1)]
    paths=[set(int(x) for x in face if x!=e) for face in incident]
    assert len(paths)==4 and len(set.union(*paths))==12
    assert all(paths[i].isdisjoint(paths[j]) for i in range(4) for j in range(i))
    return rows


def bridge_factorization_checks():
    nodes=np.eye(4); count=4
    exterior_ix=np.array(list(itertools.product(range(count),repeat=3)))
    z=nodes[exterior_ix]; Z=len(z)
    full_ix=np.array(list(itertools.product(range(count),repeat=4)))
    f=nodes[full_ix]
    extS=((1-np.sum(z[:,0]*z[:,1],axis=1))+(1-np.sum(z[:,1]*z[:,2],axis=1))
          +2*(1-z[:,0,0])+2*(1-z[:,1,0])+3*(1-z[:,2,0]))
    gram=np.einsum('ied,jed->ij',z,z)
    rows=[]; scores=[]
    for beta in (.03,.06,.4):
        CB=np.exp(beta*(nodes@nodes.T));CB/=CB.sum(axis=1)[:,None]
        Cext=np.kron(np.kron(CB,CB),CB)
        wext=np.exp(-beta*extS/2)
        Kext=wext[:,None]*Cext*wext[None,:]
        touch=(1-np.einsum('ad,z d->az',nodes,z[:,0]))+3*(1-nodes[:,0,None])
        V=np.exp(-beta*touch/2)
        flatV=V.reshape(-1)
        K=flatV[:,None]*np.kron(CB,Kext)*flatV[None,:]
        lam=float(linalg.eigvalsh(K)[-1]);T=K/lam
        for rank in (1,2):
            frame=np.array([[1.,1.],[1.,1.],[1.,-1.],[1.,-1.]])/2
            FB=frame[:,:rank]@frame[:,:rank].T;QB=np.eye(count)-FB
            F=np.kron(FB,np.eye(Z));Q=np.eye(len(K))-F
            local=np.array([np.diag(V[:,j])@QB@np.diag(V[:,j]) for j in range(Z)])
            errors=[]
            for k in (0,1):
                r=k+2
                M=F@T@Q@np.linalg.matrix_power(Q@T@Q,k)@Q@T@F
                extpow=np.linalg.matrix_power(Kext,r)
                for z0,zr in ((0,63),(17,42),(5,31)):
                    left=FB@np.diag(V[:,z0])@CB
                    right=CB@np.diag(V[:,zr])@FB
                    if k==0:
                        weights=Kext[z0]*Kext[:,zr]
                        insertion=np.einsum('z,zij->ij',weights,local)/extpow[z0,zr]
                    else:
                        insertion=np.einsum('a,ab,b,aij,jk,bkl->il',Kext[z0],Kext,
                                             Kext[:,zr],local,CB,local,optimize=True)/extpow[z0,zr]
                    expectation=left@insertion@right
                    prediction=extpow[z0,zr]*expectation/lam**r
                    actual=M[np.ix_(np.arange(count)*Z+z0,np.arange(count)*Z+zr)]
                    err=float(np.max(abs(prediction-actual)));errors.append(err)
                    assert err<2e-13
                    assert np.max(abs(expectation))<=rank/count+2e-13
            rows.append(dict(beta=beta,rank=rank,full_states=len(K),
                             max_complete_factorization_error=max(errors)))
            if rank==1 and beta<.07:
                # Remote left endpoint q3 is distance2 from the q1 collar.
                z0=17;zr=42;x0=0;xr=2
                left=FB@np.diag(V[:,z0])@CB
                right=CB@np.diag(V[:,zr])@FB
                A=np.array([(left@loc@right)[x0,xr]*count for loc in local])
                start=z[z0].copy();end=z[zr]
                direction=np.array([0.,1.,0.,0.])
                tangent=qmul(start[2],direction)
                score=beta*(z[:,2]@tangent)
                def expectation(t):
                    changed=start.copy();changed[2]=qmul(start[2],qexp(np.array([t,0.,0.])))
                    weight=wext*wext*np.exp(beta*(np.einsum('ed,zed->z',changed,z)
                                                        +np.einsum('ed,zed->z',end,z)))
                    weight/=weight.sum()
                    return float(weight@A),weight
                val,prob=expectation(0.)
                covariance=float(prob@(A*score)-(prob@A)*(prob@score))
                finite=(expectation(1e-3)[0]-expectation(-1e-3)[0])/(2e-3)
                finer=(expectation(5e-4)[0]-expectation(-5e-4)[0])/(1e-3)
                fd=(4*finer-finite)/3
                assert abs(fd-covariance)<3e-12
                c=14*math.tanh(beta);bound=rank*beta*c*c/(1-c)
                assert abs(covariance)<=bound+1e-13
                scores.append(dict(beta=beta,remote_distance=2,exact_covariance=covariance,
                                   differentiated_quotient=fd,strong_coupling_bound=bound))
    return rows,scores


def column_sum_checks():
    rows=[];beta=.03;a=math.tanh(beta);c=14*a
    for n in (4,6):
        _,edges,faces,_,_=lattice(n,3);B=edges[((0,0,0),0)]
        allneighbors=[set() for _ in range(len(edges))]
        for face in faces:
            for e in face:allneighbors[int(e)].update(int(j) for j in face if j!=e)
        collar=allneighbors[B]
        dist={B:0};front={B}
        while front:
            new=set.union(*(allneighbors[e] for e in front))-set(dist)
            for e in new:dist[e]=1+min(dist[j] for j in allneighbors[e] if j in dist)
            front=new
        outside=[e for e in range(len(edges)) if e!=B];local={e:i for i,e in enumerate(outside)}
        exteriorfaces=[face for face in faces if B not in face]
        for depth in (2,4):
            size=len(outside)*depth;adj=sparse.lil_matrix((size,size))
            for t in range(depth):
                for face in exteriorfaces:
                    for e in face:
                        for f in face:
                            if e!=f:adj[t*len(outside)+local[e],t*len(outside)+local[f]]=1
                if t+1<depth:
                    for e in outside:
                        i=t*len(outside)+local[e];j=i+len(outside);adj[i,j]=adj[j,i]=1
            adj=adj.tocsr();degrees=np.asarray(adj.sum(axis=0)).ravel()
            assert degrees.max()<=14
            far=max(outside,key=lambda e:dist[e]);R=dist[far]-1
            source=np.zeros(size);source[local[far]]=1
            response=spsolve(sparse.eye(size)-a*adj,source)
            support=[t*len(outside)+local[e] for t in range(depth) for e in collar]
            observed=float(response[support].sum());bound=c**R/(1-c)
            assert observed<=bound+2e-12
            rows.append(dict(side=n,interior_times=depth,max_degree=float(degrees.max()),
                             distance_from_collar=R,full_collar_column_sum=observed,bound=bound))
    return rows


def inverse_coefficient_checks():
    mp.mp.dps=80;rows=[]
    for beta in (.1,1.,5.):
        b=mp.mpf(beta);differences=[];logs=[]
        for n in (10,20,40):
            eigen=mp.besseli(n,b)/mp.besseli(1,b)
            coeff=(4*n/b)*mp.besseli(n,b/2)/eigen**3
            asym=(4*mp.besseli(1,b)**3/b)*n*mp.factorial(n)**2*(2/b**2)**n
            diff=mp.log(coeff/asym)
            assert -3*b*b/(4*(n+1))<=diff<=b*b/(16*(n+1))
            differences.append(float(diff));logs.append(float(mp.log(coeff)))
        assert logs[2]>logs[1]>logs[0]
        rows.append(dict(beta=beta,spin_dimensions=[10,20,40],
                         inverse_coefficient_log=logs,log_asymptotic_error=differences))
    return rows


def surrogate_checks():
    rng=np.random.default_rng(20261116932);rows=[]
    for angle in (.01,.1,.3):
        size=8;rank=4;F=np.diag([1.]*rank+[0.]*(size-rank))
        U=np.eye(size);co=math.cos(angle);si=math.sin(angle)
        U[0,0]=U[-1,-1]=co;U[-1,0]=si;U[0,-1]=-si
        G=U@F@U.T;delta=linalg.norm(F-G,2);u=linalg.norm(U-np.eye(size),2)
        basis,_=linalg.qr(rng.normal(size=(size,size)))
        T=(basis*np.array([1.,.7,.6,.5,.4,.3,.2,.1]))@basis.T
        Tp=U.T@T@U
        rho0=linalg.norm(T@(np.eye(size)-F),2)
        rhoG=linalg.norm(T@(np.eye(size)-G),2);p=(1+max(rho0,rhoG))/2
        def schur(K):
            C=K[:rank,:rank];B=K[:rank,rank:];D=K[rank:,rank:]
            inv=linalg.inv(p*np.eye(size-rank)-D)
            E=np.vstack((np.eye(rank),inv@B.T))
            return p*np.eye(rank)-C-B@inv@B.T,E
        S,E=schur(T);Sp,Ep=schur(Tp)
        assert linalg.norm(S-Sp-E.T@(Tp-T)@Ep,2)<2e-13
        bound=2*u*p*p/math.sqrt((p*p-rho0*rho0)*(p*p-rhoG*rhoG))
        observed=linalg.norm(S-Sp,2);assert observed<=bound+2e-13
        for t in (0,1,3,15):
            Tt=np.linalg.matrix_power(T,t)
            assert linalg.norm(F@Tt@F-G@Tt@G,2)<=2*delta+2e-13
        rows.append(dict(angle=angle,projection_distance=delta,spectral_parameter=p,
                         Schur_difference=observed,Schur_bound=bound))
    return rows


def main():
    with threadpool_limits(limits=1):
        words=original_word_checks();factor,score=bridge_factorization_checks()
        columns=column_sum_checks();inverse=inverse_coefficient_checks();surrogate=surrogate_checks()
    result=dict(status='PASS',high_level_checks=sum(map(len,(words,factor,score,columns,inverse,surrogate))),
                scope='Original Wilson connected memory quotient and finite-beta strong-coupling response; no arbitrary-beta spatial or mass-gap claim.',
                original_words=words,complete_memory_factorization=factor,remote_connected_scores=score,
                depth_uniform_column_sums=columns,inverse_domain_coefficients=inverse,
                close_surrogate_memory_stability=surrogate)
    dest=ROOT/'tmp'/'ym-swarm-spatial-memory-quotient-diagnostic.json'
    dest.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(dict(status=result['status'],high_level_checks=result['high_level_checks'],diagnostic=str(dest)),indent=2))


if __name__=='__main__':main()
