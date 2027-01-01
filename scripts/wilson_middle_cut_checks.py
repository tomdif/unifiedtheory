"""Finite middle-cut identities and midpoint obstruction in two equal cubes."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from math import comb
from scipy.linalg import expm
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_middle_cut_checks.json"

P=[[F(i,10000) for i in row] for row in [[6900,3000,100],[3000,6999,1],[100,1,9899]]]
def exact(cut):
    D=B=0
    for x in range(3):
      for z in range(3):
        a=[P[x][y]*P[y][z] for y in range(3)]
        U=sum(a)
        D+=(sum(w*v*v for w,v in zip(a,cut))-sum(w*v for w,v in zip(a,cut))**2/U)/3
        B+=U*(cut[x]-cut[z])**2/6
    return D,B


def cubes(d,h):
    # Record just sign and Hamming weight at the endpoints. Conditioning on
    # the entire endpoints could decrease the midpoint error still further.
    n=d+1
    Q=np.zeros((2*n,2*n))
    for s in (0,n):
        for j in range(n):
            if j:
                Q[j+s,j+s-1]=j
            if j<d:
                Q[j+s,j+s+1]=d-j
    Q[0,n]=Q[n,0]=1
    Q-=np.diag(Q.sum(axis=1))
    M=expm(h*Q)
    assert M.min()>0
    assert np.max(abs(M.sum(axis=1)-1))<1e-11
    pi=np.tile([comb(d,j)*2.**(-d-1) for j in range(n)],2)[:,None]
    pos=pi*(M[:,:n]@M[:n,:])
    neg=pi*(M[:,n:]@M[n:,:])
    E=pos+neg
    assert np.max(abs(E-E.T))<1.e-12
    D=4*np.sum(np.minimum(pos,neg)*(np.maximum(pos,neg)/E))
    B=2*(E[:n,n:].sum()+E[n:,:n].sum())
    mu=2*h*2.**(-d)
    assert B<2.00001*mu and B>0
    # Integral of exp(-d*exp(-4h)*t) replaced here by the exact binomial sum.
    a=(2*h+sum(comb(d,k)*(-np.expm1(-4*h*k))/(2*k) for k in range(1,n)))*2.**(-d)
    assert B>=2*mu*(1-2*a)-1.e-11*mu
    assert D<=4*mu*(a+np.exp(4*h)/(h*np.sqrt(d)))+1.e-11*mu
    return float(D/B)


def finite(cnt,rng):
    for dim in (2,3):
        ix=np.arange(dim**2).reshape(dim,dim).T.ravel()
        for _ in range(16):
            A=rng.uniform(0.05,1.,size=(dim,dim))
            T=A.T@A
            T/=np.linalg.eigvalsh(T)[-1]
            n=int(rng.integers(1,5))
            m=4*n+int(rng.integers(1,6))*2
            l=np.linalg.matrix_power(T,n)
            tail=np.linalg.matrix_power(T,m//2-2*n)
            K=np.kron(l,l)
            J=K@K
            R=np.kron(tail,tail)[:,ix]
            W=R/J
            Z=np.trace(np.linalg.matrix_power(T,m))
            gamma=np.einsum('xy,yz,zw,wx->xyzw',K,K,K,K)/Z
            joint=gamma*W[:,None,:,None]
            assert abs(joint.sum()-1)<1e-11
            v=rng.normal(size=len(K))+1j*rng.normal(size=len(K))
            a=abs(v[:,None]-v[None,:])**2/2
            D=(joint*a[None,:,None,:]).sum()
            B=(joint*a[:,None,:,None]).sum()
            D2=(gamma*W[None,:,None,:]*a[:,None,:,None]).sum()
            assert abs(D2-D)<1e-11
            f=v[:,None]*v.conj()[None,:]
            c0=(joint*abs(v[:,None,None,None])**2).sum()
            c1=(joint*f[:,:,None,None]).sum().real
            c2=(joint*f[:,None,:,None]).sum().real
            V=np.diag(v)
            A=K@V-V@K
            term=(W*abs(K@A-A@K)**2).sum()/Z
            assert abs(D-.5*B-c0+2*c1-c2+term/4)<1e-10
            cnt['twisted_pair_double_commutators']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    f=[row[2] for row in P]
    d,b=exact(f)
    assert F(426,1000)*b<d<F(427,1000)*b
    cnt['exact_three_state_prediction']+=1
    finite(cnt,np.random.default_rng(983364))
    ratios=[cubes(dim,.5) for dim in (2,4,8,16,32,64,128)]
    assert all(l>r>0 for l,r in zip(ratios,ratios[1:]))
    assert ratios[0]>.5 and ratios[1]<.45 and ratios[-1]<.088
    cnt['lumped_two_cube_ratios']=len(ratios)
    s=json.dumps({"counts":cnt, "scope":"arithmetic, finite identities and diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

