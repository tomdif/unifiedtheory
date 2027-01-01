"""Finite checks of boundary pins, relative curl restriction and Schur response."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product, combinations
from math import sqrt

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_starting_link_tests.json"


def hop(x,i,h=1):
    return x[:i]+(x[i]+h,)+x[i+1:]


def face(x,i,j):
    return {(x,i):1,(hop(x,i),j):1,(hop(x,j),i):-1,(x,j):-1}


def geometry(m,cnt):
    sites=set(product(range(1,m+1),repeat=4))
    inn=set(product(range(2,m+1),repeat=4))
    U={(x,k) for x in sites for k in range(4)}
    F={(x,k) for x in inn for k in range(4)}|{(hop(x,k,-1),k) for x in inn for k in range(4)}
    T=U-F
    assert F<=U
    assert T=={(x,k) for x,k in U if any(x[j]==1 and j!=k for j in range(4))}
    touched=set()
    for x,k in U:
        for j in range(4):
            if j!=k:
                touched.add((x,min(j,k),max(j,k)))
                touched.add((hop(x,j,-1),min(j,k),max(j,k)))
    pins=Counter()
    rows=[]
    for x,i,j in sorted(touched):
        f=face(x,i,j)
        updated=set(f)&U
        if min(x)==0:
            assert len(updated)==1
            e=updated.pop()
            assert e in T
            assert all(min(y)==0 for y,a in f if (y,a)!=e)
            pins[e]+=1
            cnt["unique exterior pins"]+=1
        else:
            assert min(x)>=1 and max(hop(hop(x,i),j))<=m+1
            rows.append(f)
        cnt["incident faces"]+=1
    assert set(pins)==T
    assert all(pins[x,k]==sum(j!=k and x[j]==1 for j in range(4)) for x,k in T)
    cnt["boundary links"]+=len(T)
    return sorted(inn),sorted(F),sorted(T),pins,rows


def incidence(rows,cols):
    idx={e:i for i,e in enumerate(cols)}
    A=np.zeros((len(rows),len(cols)))
    for i,row in enumerate(rows):
        for e,v in row.items():
            if e in idx:
                A[i,idx[e]]=v
    return A


def verify(m,cnt,rng):
    inn,F,T,pins,rows=geometry(m,cnt)
    if m>4:
        return
    U=incidence(rows,F)
    D=incidence([{(x,k):1 for k in range(4)}|{(hop(x,k,-1),k):-1 for k in range(4)} for x in inn],F).T
    assert (U@D==0).all()
    L=np.linalg.qr(D,mode="complete")[0][:,len(inn):]
    A=U@L
    Delta=A.T@A
    assert np.isclose(np.linalg.eigvalsh(Delta)[0],12*np.sin(np.pi/(2*m))**2,atol=1.e-10)
    for subset in [T,T[::2],T[1::7]]:
        B=incidence(rows,subset)
        P=np.diag([pins[e] for e in subset])
        for k in [0.0003,0.3,12.]:
            C=np.linalg.inv(Delta+k*np.eye(len(Delta)))
            J=k*Delta@C
            G=A.T@B
            S=B.T@B+P
            M=np.block([[J,k*C@G],[k*G.T@C,S-G.T@C@G]])
            R=np.zeros_like(M)
            R[:len(A.T),:len(A.T)]=J
            R[len(A.T):,len(A.T):]=np.eye(len(subset))
            # 24 bounds the square norm of either curl by row and column counts.
            assert np.linalg.eigvalsh(M-R/51)[0]>-1.e-8
            assert np.linalg.eigvalsh(51*R-M)[0]>-1.e-8
            cnt["Schur comparisons"]+=1
            for _ in range(3):
                v=rng.standard_normal(len(Delta))
                r=rng.standard_normal(len(subset))
                a=C@(k*v-G@r)
                w=np.r_[v,r]
                f=lambda x:np.sum((A@x+B@r)**2)+k*np.sum((x-v)**2)+r@P@r
                y=rng.standard_normal(len(Delta))
                assert np.isclose(f(a),w@M@w,rtol=1.e-9)
                assert np.isclose(f(a+y)-f(a),np.sum((A@y)**2)+k*(y@y),rtol=1.e-9)
                cnt["stationary quadratic identities"]+=1


def resolvents(cnt,rng):
    for n in (6,12,30,50):
        for _ in range(8):
            A=rng.standard_normal((n,n))
            A=np.eye(n)+A@A.T
            B=rng.standard_normal((n,n//2))
            C=rng.standard_normal((n,3))
            R0=np.linalg.inv(A)
            R1=np.linalg.inv(A+B@B.T)
            R2=np.linalg.inv(A+B@B.T+C@C.T)
            E=R1-R2
            assert np.linalg.eigvalsh(R0-R1)[0]>-1.e-10
            assert np.linalg.eigvalsh(E)[0]>-1.e-10
            assert np.linalg.eigvalsh(R0-R2-E@E)[0]>-1.e-10
            cnt["resolvent bounds"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(61228)
    for m in (2,3,4,5,7):
        verify(m,cnt,rng)
    resolvents(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"integer incidence enumeration and finite floating point matrix diagnostics"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

