"""Finite center-equivariant transfer diagnostics for the ordinary quotient criterion."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_quotient_overlap_checks.json"


H=np.array([[1.-2*(bin(a&b).count("1")%2) for a in range(8)] for b in range(8)])
idx=np.bitwise_xor.outer(np.arange(8),np.arange(8))
TOL=4e-11


def check(k,cnt):
    # On states (center sign, quotient label), the half-period kernel
    # has entry k[sign xor sign',label,label']. Counting measure.
    n=k.shape[-1]
    assert k.min()>=0 and np.allclose(k,k.transpose(0,2,1))
    k=k/np.sqrt(8*(k**2).sum())
    m=np.einsum("ca,aij->cij",H,k)
    d,V=np.linalg.eigh(m)
    assert d.min()>-TOL
    d,V=d[:,::-1],V[:,:,::-1]
    p=d**2
    a=d[0,0]
    assert abs(p.sum()-1)<TOL and d.max()<a+TOL
    q=8*(k*k).sum(axis=0)
    assert abs(q.sum()-1)<TOL
    assert np.max(abs(q-(m*m).sum(axis=0)))<TOL
    mu=q.sum(axis=0)
    diff=q-np.outer(mu,mu)
    delta=abs(diff).sum()/2
    w=p[0].sum()
    c=8**(-.5)
    assert a+TOL>=c*(1-delta)
    assert w<=(1+c)*(a+delta)-c+TOL
    q0=m[0]**2/w
    assert np.max(q-8*w*q0)<TOL
    B=max(0.,8*w-1)
    e0=max(0.,w/a**2-1)
    eall=max(0.,1/a**2-1)
    assert abs(q-q0).sum()/2<=B+TOL
    assert delta<=min(np.sqrt(eall)+2*eall,np.sqrt(e0)+2*e0+3*B)+TOL
    cnt["domination_tests"]+=1
    cnt['orbits']+=1
    for i in range(n):
        for j in range(i+1,n):
            f,g=V[:,:,i],V[:,:,j]
            v=np.stack([f*f-g*g,2*f*g],axis=2)
            v/=np.maximum(1e-100,f*f+g*g)[:,:,None]
            cov=np.einsum("air,ij,ajr->a",v,diff,v)
            u,r=np.maximum(0,d[:,i]),np.maximum(0,d[:,j])
            lower=(2*u*r/np.maximum(u+r,1e-100))**2
            assert np.all(lower<=cov+TOL) and cov.max()<=2*delta+TOL
            cnt['tested_pairs']+=8
    if delta<=1/128:
        assert w<=1.34*a*a+TOL
        cnt['small_overlap_loss']+=1
    if delta<=1/32:
        assert a>=.341 and w<1.5*a*a
        assert np.max(np.maximum(0,d[:,0])*np.maximum(0,d[:,1]))*(8*a-1)<=a*a+TOL
        for t in (2,3,4,48,96,145):
            assert ((p[0,1:]/a**2)**t).sum()<=.34**t*(1+TOL)
        y=(p/a**2)**6
        den=(y*y).sum()
        excess=(y.sum(axis=1)**2).sum()/den-1
        assert -TOL<=excess<1/12
        cnt['threshold_cases']+=1
    else:
        cnt['above_threshold']+=1
    if cnt['orbits']%61==1:
        # Independent direct twisted traces on the full 8n states.
        full=k[idx].transpose(0,2,1,3).reshape(8*n,8*n)
        sixth=np.linalg.matrix_power(full/a,12)
        traces=[np.trace(sixth.reshape(8,n,8,n)[idx[b]].reshape(8*n,8*n))
                for b in range(8)]
        y=(p/a**2)**6
        assert np.max(abs(H@y.sum(axis=1)-traces))<TOL
        assert abs((y*y).sum()-(sixth**2).sum())<TOL
        cnt['direct_twist_replays']+=1

def scalar(cnt):
    a=F(341,1000)
    assert F(353,1000)**2< F(1,8)
    assert F(353,1000)*F(31,32)>a
    assert F(17,50)*(8*a-1)**2>1
    assert F(3,2)*F(17,50)**5<a*a/12
    for c,err,r in [(F(353,1000),F(1,128),F(134,100)),(F(7,20),F(1,32),F(3,2))]:
        assert (1+c)**2<4*r*(c-(1+c)*err)
    t=F(5,8)
    z=F(17,50)**2
    A,B,C=1+16*z*t,F(27,20)+2*z*t,F(7,20)-F(27,640)-z*t*t
    assert 4*A*C>B*B
    cnt["rational_comparisons"]=7
    for star in range(1,8):
        assert sum((star & ~(1<<i))!=0 for i in range(3))>=2
        cnt["temporal_stars"]+=1
    # exp(0.86*26) via a lower Taylor sum, exp(y) <= 1/(1-y).
    x=F(86,100)*26
    v,total=F(1),F(1)
    for j in range(1,61):
        v*=x/j
        total+=v
    y=96**3/total
    assert y<1 and y/(1-y)<F(1,5000)
    assert F(1,5000)<F(1,70)**2 and F(1,70)+38*F(1,5000)<F(1,32)
    cnt["return_at_26"]=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    scalar(cnt)
    rng=np.random.default_rng(687187)
    for n in (2,3,5,8):
        for j in range(180):
            seed=rng.exponential(size=(8,n,n))
            seed[1:]*=10**rng.uniform(-6,0)
            k=np.einsum("abik,bjk->aij",seed[idx],seed)
            k/=k.mean()
            v=rng.exponential(size=n)
            u=np.ones(8)
            u[1:]=10**rng.uniform(-7,0)
            base=u[:,None,None]*np.outer(v,v)[None,:,:]
            k=k*10**rng.uniform(-6,3)+base
            if j%4==0:
                k[0]+=np.eye(n)*10**rng.uniform(0,5)
            check(k,cnt)
    assert min(cnt["above_threshold"],cnt["threshold_cases"])>100
    s=json.dumps({"counts":cnt, "scope":"exact scalar checks and floating-point finite models only, no estimate of the Wilson cut law"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

