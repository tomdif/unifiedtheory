"""Open-grid low-mode identities and normalized odd Wick moments."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from wilson_joint_flow_checks import (
    F, add, scale, mul, slot, lap, heat, one, evaluate
)
from wilson_chart_row_checks import grid
from wilson_smooth_shell_checks import filters

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_low_ghost_checks.json"

def exact(cnt):
    # Two components on three slices. A non-self-adjoint bilinear at time zero.
    R=[[[F(3),F(1,2)],[F(1,2),F(2)]],
       [[F(1),F(-1,3)],[F(-1,3),F(1)]],
       [[F(1,4),F(-1,13)],[F(-1,13),F(1,2)]]]
    W=np.array([[F(1,10),F(-1,7)],[F(1,5),F(-1,20)]])
    I=np.array([[F(1),F(0)],[F(0),F(1)]])
    a,b,c,d=(I+R[0]@W).ravel()
    det=a*d-b*c
    L=np.array([[d,-b],[-c,a]])/det
    Wr=W@L
    v=add(*(scale(mul(slot(6+i),slot(j)),-W[i,j])
           for i,j in product(range(2),repeat=2)))
    tilt=add(one,v,scale(mul(v,v),F(1,2)))
    G={}
    T={}
    for s,t in product(range(3),repeat=2):
        raw=np.array(R[max(s,t)])
        H=raw-R[s]@Wr@R[t]
        for i,j in product(range(2),repeat=2):
            x,y=2*s+i,6+2*t+j
            G[x,y],G[y,x]=raw[i,j],-raw[i,j]
            T[x,y],T[y,x]=H[i,j],-H[i,j]
    assert evaluate(heat(tilt,G))==scale(one,det)
    for pairs in (1,2,3):
        import random
        rng=random.Random(1589+pairs)
        for _ in range(40):
            z=rng.sample(range(6),pairs)+rng.sample(range(6,12),pairs)
            rng.shuffle(z)
            h=mul(*(slot(i) for i in z))
            assert evaluate(heat(mul(h,tilt),G))==scale(evaluate(heat(h,T)),det)
            cnt["exact_pairs_"+str(pairs)]+=1


def matrices(cnt):
    rng=np.random.default_rng(992197)
    for shape in [(2,2,2,2),(2,3,3,2),(3,3,3,3)]:
        _,D,_,_,J,_,_=grid(shape)
        n,m=D.shape
        lam,E=np.linalg.eigh(D.T@D)
        assert abs(lam[0])<1e-12 and lam[1]>.5
        E=E[:,1:]
        lam=lam[1:]
        R=[(E*(v/lam))@E.T for v in filters(lam)]
        G=R[0]
        assert np.max(abs(G@D.T-J))<2e-13
        lam1=rng.normal(size=(n,n))
        lam1*=.16/np.linalg.norm(lam1,2)
        W=D.T@lam1@D
        red=lam1@np.linalg.inv(np.eye(n)+D@J@lam1)
        H=W@np.linalg.inv(np.eye(m)+G@W)
        assert np.max(abs(H-D.T@red@D))<1e-12
        assert np.linalg.norm(red,2)<.16/(1-.16)
        for Z in R:
            assert np.min(np.linalg.eigvalsh(Z-Z@D.T@D@Z))>-5e-13
            cnt["endpoint_covariance_comparisons"]+=1
        for s,t in product(range(len(R)),repeat=2):
            low=R[max(s,t)]
            A=low-R[s]@H@R[t]
            a,V=np.linalg.eigh(low)
            U=(V*np.sqrt(np.maximum(a,0)))@V.T
            X=np.hstack((U,-R[s]@D.T@red))
            Y=np.hstack((U,R[t]@D.T))
            assert np.max(abs(X@Y.T-A))<3e-13
            cnt["open_block_factorizations"]+=1

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    exact(cnt)
    matrices(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact tilted odd pairings and finite open-grid matrix identities."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

