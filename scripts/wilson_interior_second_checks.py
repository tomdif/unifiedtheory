"""Local force and prediction checks on finite matrices and quaternion jets."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from math import comb
from itertools import product
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_interior_second_checks.json"


UNIT=(1,0,0,0)


def mul(x,y):
    a,b,c,d=x
    u,v,w,z=y
    return (a*u-b*v-c*w-d*z,a*v+b*u+c*z-d*w,
            a*w-b*z+c*u+d*v,a*z+b*w-c*v+d*u)


def conj(q):
    return (q[0],-q[1],-q[2],-q[3])


def jetprod(P,Qj):
    out={}
    for (i,j),x in P.items():
        for (k,l),y in Qj.items():
            if i+k>2 or j+l>2:
                continue
            m=comb(i+k,i)*comb(j+l,j)
            t=(i+k,j+l)
            old=out.get(t,(0,0,0,0))
            out[t]=tuple(a+m*b for a,b in zip(old,mul(x,y)))
    return out


def jet(a,base,corr,axis):
    # Ordinary derivatives at zero, not Taylor coefficients.
    # First index = frame log parameter, second = geodesic displacement.
    word={(0,0):UNIT}
    for i in range(4):
        x=(0,*a[i])
        z=(0,*base[i])
        w=(0,*corr[i])
        value={(0,0):UNIT,(1,0):x,(2,0):mul(x,x)}
        motion={(0,0):UNIT,(0,1):z,(1,1):w,(0,2):mul(z,z),
                (1,2):tuple(b+c for b,c in zip(mul(z,w),mul(w,z))),
                (2,2):tuple(2*b for b in mul(w,w))}
        edge=jetprod(motion,value)
        if i>=2:
            edge={key:conj(q) for key,q in edge.items()}
        word=jetprod(word,edge)
    J=[Q(word[i,1][axis+1],1+(i==2)) for i in range(3)]
    H=[Q(-word[i,2][0],1+(i==2)) for i in range(3)]
    return J,H


def curl(x):
    return x[0]+x[1]-x[2]-x[3]


def jets(cnt,rng):
    zero=np.zeros((4,3),dtype=object)
    for _ in range(50):
        a=rng.integers(-4,5,(4,3)).astype(object)
        beta=rng.integers(-4,5,4).astype(object)
        proj=rng.integers(-4,5,(4,3)).astype(object)
        for axis in range(3):
            color=np.eye(3,dtype=int)[axis]
            u=beta[:,None]*color
            w=np.cross(np.broadcast_to(color,(4,3)),proj.astype(int)).astype(object)
            assert (w@color==0).all()
            J,H=jet(a,u,w,axis)
            Jv,Hv=jet(a,u,zero,axis)
            Jw,Hw=jet(a,w,zero,axis)
            Ju,Hu=jet(a,u+w,zero,axis)
            assert Jv[0]==curl(beta)
            assert Hv[0]==curl(beta)**2
            assert Jw[0]==0 and Hu[0]==Hv[0]+Hw[0]
            assert J[1]==Jv[1]==H[1]==Hv[1]==0
            assert J[2]==Jv[2]+Jw[1]
            assert H[2]==Hv[2]+Hu[1]-Hv[1]-Hw[1]+Hw[0]
            cnt['noncommuting_mixed_jets']+=1


def operators(cnt,rng):
    for n in range(4,20):
        m=n+6
        D=rng.normal(size=(m,n))
        T=np.linalg.qr(D,mode="complete")[0][:,n:]
        P=T@T.T
        A0=rng.normal(size=(m+4,m-n))
        A=A0@T.T
        J=np.linalg.qr(A0)[0]
        G=J@J.T
        assert np.allclose(A@D,0) and np.allclose(G@A,A)
        w=rng.normal(size=(m+4,))
        eta=A@rng.normal(size=(m,))
        assert np.allclose(P@P,P) and np.allclose(G@G,G)
        assert np.isclose(2*w@eta-eta@eta,w@G@w-np.linalg.norm(eta-G@w)**2)
        Ql=P@rng.normal(size=(m,m))
        assert np.allclose(P@Ql,Ql)
        C=Ql+Ql.T-(A@Ql).T@(A@Ql)
        z=rng.normal(size=m)
        assert np.isclose(z@C@z,2*z@Ql@z-np.linalg.norm(A@Ql@z)**2)
        W=rng.normal(size=(m,m))
        assert np.linalg.norm(W@P)<=np.linalg.norm(W)+1e-12
        N=rng.normal(size=(m,m))
        K=rng.normal(size=(m,m))/n
        diff=abs(np.trace((N+K)@(N+K))-np.trace(N@N))
        assert diff<=np.linalg.norm(K)*(2*np.linalg.norm(N)+np.linalg.norm(K))+1e-12
        cnt['finite_gram_and_trace_controls']+=1


def prediction(cnt):
    # A finite nearest-neighbor model for the separated-interior calculation.
    n=9
    X=np.array(list(product((-1,1),repeat=n)))
    for b in (-.4,.05,.3,.5):
        p=np.exp(b*np.sum(X*np.roll(X,-1,axis=1),axis=1)+.13*X.sum(axis=1))
        p=p/p.sum()
        Y=np.zeros_like(X,dtype=float)
        index=np.arange(n)
        dist=np.abs(index[:,None]-index[None,:])
        dist=np.minimum(dist,n-dist)
        for r in (0,1):
            for i in index:
                outside=dist[i]>r
                group=(X[:,outside]>0)@(1<<np.arange(outside.sum()))
                mass=np.bincount(group,weights=p)
                Y[:,i]=(np.bincount(group,weights=p*X[:,i])/mass)[group]
            def cov(Z):
                z=Z-p@Z
                return (z.T*p)@z
            C,Cp=cov(X),cov(Y)
            mask=dist<=2*r+1
            assert np.max(abs((C-Cp)[~mask]))<1e-13
            assert np.linalg.eigvalsh(Cp).min()>-1e-13
            err=(mask.sum(axis=1)*np.diag(Cp).max()).max()
            assert np.linalg.eigvalsh(C-np.where(mask,C,0)).min()>=-err-1e-12
            cnt['separated_prediction_models']+=1


def powers(cnt):
    # Write B=x^3 to keep both cutoff comparisons rational.
    for x in range(3,81):
        B=Q(x**3)
        R=Q(x*x)
        g=1/B
        assert g*g*R==R**-2 and g/x==R**-2
        assert g*g/R==R**-4 and g**3<=R**-4
        assert g*R==Q(1,x)
        assert B**2/R**4==1/R
        estimates=[Q(19,7)+Q(1,R*4**i) for i in range(7)]
        for i,j in enumerate(estimates):
            assert abs(j-estimates[0])<=sum(Q(1,R*4**k) for k in range(i))
            assert abs(j-estimates[0])<=Q(4,3)/R
            cnt['stencil_comparison_controls']+=1
        cnt['scale_comparisons']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(533383)
    jets(cnt,rng)
    operators(cnt,rng)
    prediction(cnt)
    powers(cnt)
    s=json.dumps({"counts":cnt, "scope":"quaternion jets, finite matrices, scale powers and separated interiors only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

