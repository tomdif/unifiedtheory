"""Skew row concentration, transmission inequalities and square symmetry."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_skew_channel_checks.json"


def rational(cnt):
    for n in range(2,9):
        weights=[Q(i+1,n*(n+1)//2) for i in range(n)]
        v=[[int(i>j)-int(i<j) for j in range(n)] for i in range(n)]
        for flags in product((0,1),repeat=n):
            p=sum(x*q for x,q in zip(flags,weights))
            if not p: continue
            rows=[sum(q*f*w[j] for f,q,w in zip(flags,weights,v))/p for j in range(n)]
            norm=sum(q*z*z for q,z in zip(weights,rows))
            assert norm<=1-p/2
            for a in v:
                z=max(1-sum(q*x*y for x,y,q in zip(a,b,weights)) for f,b in zip(flags,v) if f)
                assert p<=4*z
                cnt["exact_row_tests"]+=1
    for n in range(2,151):
        loss=1-Q(n*(n-1),n*n)
        assert loss==Q(1,n)
        cnt["copying_examples"]+=1


def skew(rng,n,k):
    x=rng.normal(size=(n,n,k))
    x=x-x.transpose(1,0,2)
    return x/np.maximum(np.linalg.norm(x,axis=-1,keepdims=True),1e-25)


def numerical(cnt):
    rng=np.random.default_rng(541672)
    for n in [2,4,6,11,16,27]:
        for h in range(28):
            k=[1,2,4,8][h%4]
            p=rng.random((n,n))**(h+1)
            p/=p.sum()
            b=rng.random(n)+.1
            alpha=[0,1e-5,.1,.75,.95,.999999,.999][h%7]
            p=(1-alpha)*p+alpha*np.diag(b/b.sum())
            a,c=p.sum(1),p.sum(0)
            K=p/np.sqrt(np.outer(a,c))
            s=np.linalg.svd(K,compute_uv=False)
            info=np.sum(p*np.log(p/np.outer(a,c)))
            v=skew(rng,n,k)
            z=np.einsum("ac,bd,cdk->abk",p,p,v,optimize=True)
            u=z/np.maximum(np.linalg.norm(z,axis=2,keepdims=True),1e-25)
            loss=1-abs(np.sum(z*u))
            G=np.einsum("idk,jdk,d->ij",v,v,c)
            pred=np.einsum("ac,ad,cd,a->",p,p,G,1/a)
            assert 1-pred<=2*loss+1e-10
            r=p/np.outer(a,c)
            overlap=np.einsum("a,c,d,acd->",a,c,c,np.minimum(r[:,:,None],r[:,None,:]))
            assert loss>=(1-1/np.sqrt(2))*overlap-1e-10
            assert overlap>=2*np.exp(-1-info)-1e-10
            cnt["vector_channel_losses"]+=1
            for m in range(1,2*n+1):
                t=1/(4*m)
                A=np.exp(-(1-G)/t)*np.sqrt(np.outer(c,c))
                ev=np.linalg.eigvalsh(A)
                est=np.trace(A@K.T@K)
                assert ev[0]>-1e-9 and ev[-1]<=4*t+1e-10
                assert np.trace(A)<=1+1e-10
                assert 1-2*loss/t<=est+1e-9
                assert est<=np.sum(s[:m]**2)/m+1e-10
                assert loss>=(m-np.sum(s[:m]**2))/(8*m*m)-1e-10
                cnt["kernel_and_trace_tests"]+=1
            for rho in [.01,.25,.50,.75,.9,.99,.9999]:
                d=sum(s>rho)
                assert loss>=(1-rho*rho)/(32*d)-1e-10
                cnt["rank_tests"]+=1


def orbit(cnt):
    # Markov chain of two independent letters, D4 acting on both.
    for n in [3,5]:
        X=np.array(list(product(range(n),repeat=2)),dtype=int)
        q=n*n
        for r in [.12,.65,.91,.9999]:
            K=r*np.eye(q)+(1-r)*np.ones((q,q))/q
            for j in range(1,n):
                for k in range(n):
                    V=[]
                    for sign1,sign2,swap in product([-1,1],[-1,1],[0,1]):
                        p=np.array([sign1*j,sign2*k])[::1-2*swap]
                        x=np.exp((2j*np.pi/n)*(X@p))
                        V.append((x[:,None]-x[None,:])/4)
                    F=np.stack(V,axis=2)
                    R=np.linalg.norm(F,axis=2)
                    U=F/np.maximum(R[:,:,None],1e-8)
                    assert abs(np.mean(R**2)-1)<1e-12
                    assert 1-R.mean()**2<=(1-r)/(1-r*r)+1e-10
                    cnt["orbit_cases"]+=1
                    for l in [1,2,5,12,37]:
                        M=np.linalg.matrix_power(K,l)
                        corr=np.einsum("ac,bd,abk,cdk",M,M,U.conj(),U,optimize=True).real/q**2
                        assert corr>=r**l*R.mean()**2-1e-10
                        assert 1-corr<=(l+1/(1-r*r))*(1-r)+1e-10
                        cnt["orbit_time_projections"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rational(cnt)
    numerical(cnt)
    orbit(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact finite rows, numerical channels and temporal projections only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

