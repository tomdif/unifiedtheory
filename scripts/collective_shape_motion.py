#!/usr/bin/env python3
"""Reciprocal radial constraints, bend harmonics, and the time-only ring model.
All checks are deterministic. Run with assertions enabled.
"""
import os
for env in ('OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[env]='1'
import math
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import numpy as np
from scipy import linalg as la
from scipy.sparse.linalg import eigsh, LinearOperator
from shape_clock_connection import marker,phase
from shape_plane_maxwell import half,eig
from shape_oscillator_exchange import twisted,direct_ring,weight_grid
ROOT=Path(__file__).resolve().parents[1]
K=1/math.sqrt(2)
R=math.sqrt(K)
RHO=10/13
G=.83
D=.12

def disk(lam,t,eps=0.):
    a=R*np.exp((1+eps)*t+1j*lam)
    return [0j,a,R*math.exp(-t)+0j,a.conjugate()]

def geometry(lam,t,eps=0.):
    z=disk(lam,t,eps)
    assert max(map(abs,z))<1.
    edges=[]
    hprod=1.
    for a,b in zip(z,z[1:]+z[:1]):
        h,M=marker(half(b),half(a))
        hprod*=h
        radial=(1-b)/abs(1-b)*((1-a)/abs(1-a)).conjugate()
        edges.append(radial*phase(M)/h**2)
    return np.array(edges),hprod

def denominator(lam,k=K):
    return abs(1-k*np.exp(1j*lam))**2

def angle(lam,k=K):
    v=1-k*np.exp(1j*lam)
    return np.conjugate(v)/v

def geometric_tests():
    e=h=m=drift=defect=0.
    ts=np.linspace(-D,D,9)
    lams=np.linspace(-math.pi,math.pi,129)
    for lam in lams:
        e0=geometry(lam,0)[0]
        for t in ts:
            edges,cost=geometry(lam,t)
            p=K*math.exp(2*t)
            q=K*math.exp(-2*t)
            h=max(h,abs(cost-(1-p)**2*(1-q)/denominator(lam)))
            e=max(e,abs(np.prod(edges)-angle(lam)))
            drift=max(drift,np.max(abs(edges-e0)))
            actual=4*sum(abs(z)**2/(1-abs(z)**2)**2 for z in disk(lam,t))
            m=max(m,abs(actual/(8*p/(1-p)**2+4*q/(1-q)**2)-1))
            d=np.prod(geometry(lam,t,.08)[0])
            defect=max(defect,abs(d-angle(lam,K*math.exp(.08*t))))
    assert max(h,e,m,drift,defect)<3e-12
    curves=[]
    for t in np.linspace(-D,D,49):
        good,val=geometry(math.pi/3,t)
        bad,_=geometry(math.pi/3,t,.08)
        curves.append(dict(t=t,h=val,angle=np.angle(np.prod(good)),
                          faulty_angle=np.angle(np.prod(bad))))
    rings=[]
    for cells in (1,2,3,5):
        err=diff=ph=0.
        for j,t in enumerate(ts):
            bends=[.59+1.91*i for i in range(cells)]
            nodes=[half(z) for i,l in enumerate(bends)
                   for z in disk(l,ts[(j+2*i)%len(ts)])]
            freq,balance,v=direct_ring(nodes,1.3)
            ang=np.prod([angle(l) for l in bends])
            expected=np.repeat(np.sort(twisted(len(nodes),np.angle(ang),1.3)),2)
            err=max(err,max(abs(freq-expected)))
            diff=max(diff,balance)
            ph=max(ph,abs(np.exp(1j*v)-ang))
        assert max(err,diff,ph)<1e-8,(cells,err,diff,ph)
        rings.append(dict(sites=4*cells,spectral=err,balance=diff,phase=ph))
    return dict(points=len(ts)*len(lams),max_phase=e,max_edge_change=drift,
                scalar=h,metric_relative=m,perturbed=defect,curves=curves,
                rings=rings,configs_per_ring=len(ts))

@lru_cache(None)
def harmonic(n):
    if n<0:
        return harmonic(-n)
    if n<3:
        return (Fraction(1),Fraction(10,13),Fraction(4,13))[n]
    j=n-3
    value=sum((-1)**q*math.comb(j,q)*math.comb(j+5,q) for q in range(j+1))
    original=sum((-1)**q*math.comb(j,q)*math.comb(j+5+q,q)*2**(j-q) for q in range(j+1))
    assert original==value
    assert value**2*(j+1)<=2*32**2*4**j
    return Fraction(value,104*2**j)

def harmonics():
    lam=2*math.pi*np.arange(16384)/16384
    w=denominator(lam)**-3
    assert abs(w.mean()-104)<1e-11
    ph=angle(lam)
    p=ph*0+1
    err=0.
    for n in range(257):
        err=max(err,abs(np.mean(w*p)/w.mean()-float(harmonic(n))))
        p*=ph
    assert err<2.e-13
    return dict(normalizer=w.mean(),grid=len(w),modes=257,error_upper=math.ceil(err*1e15)/1e15,
                first=[str(harmonic(n)) for n in range(10)])

def square_target(beta,cut):
    flux=np.arange(-cut,cut+1)
    diag=2*G*G*flux**2+beta
    off=-.5*beta*np.ones(2*cut)
    E=la.eigvalsh_tridiagonal(diag,off)
    return dict(ground=E[0],gap=E[1]-E[0],second=E[2]-E[0])

def step_modes(N,x,cut):
    L=32*N
    r=1-G*math.sqrt(x)
    alpha=-math.log(r)
    pts=max(1024,2**math.ceil(math.log2(55/alpha)))
    W=weight_grid(L,alpha,pts)
    raw=np.fft.rfft(W)
    vals=raw[:cut+1].real/raw[0].real
    assert max(abs(raw.imag))/abs(raw[0])<2e-12
    error=max(abs(vals-eig(r,np.arange(cut+1))))
    assert error<2e-10
    return vals,pts,error

def full_square(N,x,cut,vals,seed=1596,visibility=1.,doubled=False,parity=None):
    # Spatial D mixes link occupations. The temporal links penalize
    # nonzero divergence at EACH vertex, without imposing a hard Gauss cut.
    p=np.arange(-cut,cut+1)
    if parity is not None:
        assert visibility==0
        p=p[p%2==parity]
    axis=len(p)
    shape=(axis,)*4
    dim=axis**4
    cf=np.array([float(harmonic(i))**(2*N) for i in range(2*cut+1)])
    cf[1::2]*=visibility  # One independent random sign per completed spacetime link.
    M=cf[abs(p[:,None]-p[None,:])]
    flux=np.ix_(p,p,p,p)
    Kdiag=np.ones(shape)
    divfree=np.ones(shape,dtype=bool)
    for i in range(4):
        div=abs(flux[i]-flux[i-1])
        Kdiag*=cf[div]*vals[abs(flux[i])]
        divfree &= div==0
    sqrtK=np.sqrt(Kdiag)
    def apply(v):
        y=v.reshape(shape)*sqrtK
        for _ in range(4):
            y=np.tensordot(y,M,axes=([0],[0]))
        return (y*sqrtK).reshape(-1)
    A=LinearOperator((dim,dim),matvec=apply,dtype=float)
    rng=np.random.default_rng(seed+N+cut)
    T,V=eigsh(A,k=3,which='LA',tol=1.5e-14,v0=rng.normal(size=dim),ncv=min(28,dim))
    T=T[::-1]
    V=V[:,::-1]
    residual=max(la.norm(apply(v)-v*t) for v,t in zip(V.T,T))
    assert residual<1e-12
    E=-np.log(T)/x
    # Five faces per time step on the strip, four temporal, one spatial.
    rate=2*(cf[2] if doubled else cf[1])**4/x
    ground=E[0]+5*rate
    bad=float(np.sum(V[~divfree.reshape(-1),0]**2))
    return dict(cut=cut,dimension=dim,ground=ground,gap=E[1]-E[0],
                second=E[2]-E[0],outside=bad,residual=residual)


def doubled_target(cut):
    n=np.arange(-cut,cut+1)
    D=2*G*G*n**2+1/G**2
    H=np.diag(D)
    shifted=np.diag(-.5/G**2*np.ones(len(n)-2),2)
    E=la.eigvalsh(H+shifted+shifted.T)
    return float(E[1]-E[0])

def half_turn(N,x,vals):
    rows=[]
    for v in (.8,.5,0.):
        beta=v**4/G**2
        target=square_target(beta,20)
        hi=full_square(N,x,6,vals,visibility=v)
        lo=full_square(N,x,4,vals,visibility=v)
        rows.append(dict(N=N,visibility=v,flip=(1-v)/2,beta=beta,x=x,
                         gap=hi['gap'],target=target['gap'],cut_error=abs(lo['gap']-hi['gap']),
                         electric=-math.log(vals[1])/x,ratio=math.log(vals[2])/math.log(vals[1])))
        if N>=8:
            assert abs(hi['gap']-target['gap'])<.003
    return rows

def retune():
    N=2
    x=2*G**2*(4/13)**(8*N)
    vals,pts,err=step_modes(N,x,12)
    target=doubled_target(20)
    assert abs(target-doubled_target(16))<1e-10
    def split(cut):
        # All four fluxes must have the same parity when every odd harmonic vanishes.
        levels=[]
        for b in (0,1):
            result=full_square(N,x,cut,vals,visibility=0.,doubled=True,parity=b)
            levels.extend(result['ground']+d for d in [0.,result['gap'],result['second']])
        E=sorted(levels)
        return E[1]-E[0]
    check=full_square(N,x,6,vals,visibility=0.,doubled=True)
    split_error=abs(split(6)-check['gap'])
    assert split_error<.00001
    lo,hi=split(10),split(12)
    assert abs(hi-target)<.006
    assert abs(hi-lo)<.00001
    return dict(N=N,x=x,grid=pts,error=err,gap=hi,target=target,split_error=split_error,
                cut_error=abs(lo-hi),electric=-math.log(vals[1])/x)

def square_run():
    rows=[]
    targets=[]
    blind=[]
    for factor in (1.,2.):
        beta=1/(G**2*factor)
        target=square_target(beta,20)
        assert abs(target['gap']-square_target(beta,10)['gap'])<5e-11
        A,B=shifts(factor,20)
        targets.append(dict(factor=factor,beta=beta,ground_slope=A,gap_slope=B,**target))
        for N in ([2,3,4,5,6,7,8,9] if factor==1 else [3,5,7,8]):
            x=2*G**2*factor*RHO**(8*N)
            vals,pts,err=step_modes(N,x,6)
            if factor==1. and N in (4,6,8,9):
                blind.extend(half_turn(N,x,vals))
            low=full_square(N,x,4,vals)
            high=full_square(N,x,6,vals)
            scaled=-np.log(vals)/x
            u=RHO**(4*N)
            rows.append(dict(ground_slope=(high['ground']-target['ground'])/u,
                             gap_slope=(high['gap']-target['gap'])/u,
                             corrected_gap=high['gap']-u*B,corrected_ground=high['ground']-u*A,
                             N=N,L=32*N,x=x,time_factor=factor,grid=pts,mode_error=err,
                             electric=scaled[1],ratio=scaled[2]/scaled[1],
                             link_bias=RHO**(2*N),square_rate=2*RHO**(8*N)/x,
                             low=low,high=high,cut_error=abs(low['gap']-high['gap'])))
        assert abs(high['gap']-target['gap'])<.006
        assert abs(high['ground']-target['ground'])<.01
        assert abs(scaled[1]-G*G/2)<.0006
        assert abs(scaled[2]/scaled[1]-4.)<.01
        assert abs(high['gap']-target['gap'])<.002
        assert abs(rows[-1]['corrected_gap']-target['gap'])<5e-6
        assert abs(rows[-1]['corrected_ground']-target['ground'])<5e-6
        assert abs(rows[-1]['gap_slope']-B)<.05
    assert cycles(4)==[4,1] and cycles(6)==[8,12]
    return dict(half_turn=blind,retuned=retune(),four=cycles(4),six=cycles(6),targets=targets,g=G,electric_target=G*G/2,uniform_gap=2*G*G,rows=rows)

def cycles(length):
    """Enumerate unoriented simple cycles with minimum time zero on C4 x Z."""
    found=[0,0]
    def walk(path,winding):
        i,t=path[-1]
        for j,s,k in (((i+1)%4,t,1),((i-1)%4,t,-1),(i,t+1,0),(i,t-1,0)):
            dest=(j,s)
            if len(path)==length:
                if dest==path[0] and path[1]<path[-1]:
                    assert (winding+k)%4==0
                    found[abs(winding+k)//4]+=1
            elif s>=0 and dest not in path and (s>0 or j>path[0][0]):
                walk(path+[dest],winding+k)
    for i in range(4):
        walk([(i,0)],0)
    return found

def shifts(factor,cut):
    beta=1/(G**2*factor)
    flux=np.arange(-cut,cut+1)
    diag=2*G*G*flux**2+beta
    off=-.5*beta*np.ones(2*cut)
    E,V=la.eigh_tridiagonal(diag,off)
    n=abs(flux)
    kinetic=4*math.sqrt(2*factor)*G**4*(n*n/2-(n**3-n)/3)
    m0,m1=cycles(6)
    shifts=[]
    for v in V.T[:2]:
        ct=v[1:]@v[:-1]
        shifts.append(float((v*v)@kinetic-beta*(m0+m1*ct)))
    return shifts[0],shifts[1]-shifts[0]
def first(w):
    return (1+3*w)/(1+4*w+w*w)

def detuning():
    assert abs(first(.5)-RHO)<1e-15
    h=1.e-6
    slope=(math.log(first(.5+h))-math.log(first(.5-h)))/(2*h)
    assert abs(slope+22/65)<2.e-9
    lam=2*math.pi*np.arange(4096)/4096
    rows=[]
    for N in [4,8,16,32,64,128,256,512,1024]:
        row={'N':N}
        for name,dw in [('plus',.005),('minus',-.005),('decay',.1/N)]:
            w=.5+dw
            r=first(w)
            W=denominator(lam,math.sqrt(w))**-3
            obs=(W*angle(lam,math.sqrt(w))).sum()/W.sum()
            assert abs(obs-r)<2.e-14
            row[name]=math.exp(8*N*(math.log(r)-math.log(RHO)))
        rows.append(row)
    limit=math.exp(-176*.1/65)
    assert abs(rows[-1]['decay']-limit)<.00005
    return dict(log_slope=slope,decay_limit=limit,rows=rows)

def coupled_radial():
    # Finite diagnostic. Work in induced arclength, including the scalar
    # -3 log h cost. The control freezes the oscillator phases ONLY.
    # Check a contact and both endpoints with a single handed quantum.
    L=4
    lam=math.pi/3
    a=.8
    J=.5/math.cosh(a/L)
    records=[]
    for eps in (0.,.08,.2):
        tgrid=np.linspace(-D,D,4097)
        p=K*np.exp(2*(1+eps)*tgrid)
        q=K*np.exp(-2*tgrid)
        speed=np.sqrt(8*(1+eps)**2*p/(1-p)**2+4*q/(1-q)**2)
        dist=np.r_[0.,np.cumsum(.5*(speed[1:]+speed[:-1])*np.diff(tgrid))]
        base=geometry(lam,0)[0]
        for M in (16,32,64):
            ds=dist[-1]/(M+1)
            t=np.interp(ds*np.arange(1,M+1),dist,tgrid)
            obs=[geometry(lam,s,eps) for s in t]
            delta=(np.diag(np.ones(M)*2)-np.diag(np.ones(M-1),1)-
                   np.diag(np.ones(M-1),-1))/ds**2
            scalar=delta+np.diag([-3*math.log(y[1]) for y in obs])
            for twist in (0.,1.1):
                def hop(edges):
                    mat=np.eye(L,dtype=complex)
                    for i,v in enumerate(edges):
                        j=(i+1)%L
                        mat[j,i]=-J*v*np.exp(1j*twist/L)
                        mat[i,j]=mat[j,i].conjugate()
                    return mat
                H=np.kron(scalar,np.eye(L))+la.block_diag(*(hop(v[0]) for v in obs))
                H0=np.kron(scalar,np.eye(L))+np.kron(np.eye(M),hop(base))
                mixed=max(la.norm(hop(v[0])-hop(base),2) for v in obs)
                spec=la.eigvalsh(H)
                ref=np.sort((la.eigvalsh(scalar)[:,None]+la.eigvalsh(hop(base))).ravel())
                assert np.max(abs(la.eigvalsh(H0)-ref))<2e-10
                logratio=math.log(np.sum(np.exp(-spec))/np.sum(np.exp(-ref)))
                if eps==0.:
                    assert mixed<1e-12 and abs(logratio)<2.e-10
                else:
                    assert mixed>1.e-4 and abs(logratio)>1.e-7
                records.append(dict(eps=eps,twist=twist,nodes=M,phase_operator_norm=mixed,
                                     log_heat_ratio=logratio,ground_shift=spec[0]-ref[0]))
    return records

def main():
    obs=dict(geometry=geometric_tests(),bends=harmonics(),detuning=detuning(),
             coupled=coupled_radial(),square=square_run())
    dst=ROOT/'data'/'collective_shape_motion.json'
    dst.parent.mkdir(exist_ok=True)
    dst.write_text(json.dumps(obs,indent=2,sort_keys=True,allow_nan=False)+'\n')
    print('Collective constraints, detuning and square transfer checks passed.')
    print('Ring and square tests:',len(obs['square']['rows']),'refinements.')

if __name__=='__main__':
    main()
