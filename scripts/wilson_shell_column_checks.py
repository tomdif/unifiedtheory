"""Local shell squares, open walls and the two column identities."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from fractions import Fraction as F
from wilson_joint_flow_checks import (
    add, scale, mul, order, analytic, slot, der, heat, evaluate, one
)

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_shell_column_checks.json"


def grid(cnt):
    for n in (2,3,4):
        V=list(product(range(n),repeat=4))
        ii={x:k for k,x in enumerate(V)}
        X=np.zeros((n**4,n**4),np.int64)
        for i,x in enumerate(V):
            for m,d in product(range(4),[-1,1]):
                y=list(x)
                y[m]+=d
                X[i,ii.get(tuple(y),i)]+=1
        assert (X==X.T).all() and min(X.sum(axis=1))==8
        local=np.zeros_like(X)
        for v in range(n**4):
            L=np.flatnonzero(X[v,:])
            for i in L:
                for j in L:
                    if i>=j:
                        continue
                    w=X[v,i]*X[v,j]
                    local[i,i]+=w
                    local[j,j]+=w
                    local[i,j]-=w
                    local[j,i]-=w
                    cnt["local_square_columns"]+=1
            if X[v,v]:
                cnt["wall_sites"]+=1
        assert (local==64*np.eye(n**4,dtype=np.int64)-X@X).all()
        cnt["open_matrix_entries"]+=n**8


def polynomials(cnt):
    for num in range(-16,17):
        x=F(num,16)
        lam=8*(1-x)
        T=[F(1),x]
        U=[F(0),F(1)]
        for k in range(2,33):
            T.append(2*x*T[-1]-T[-2])
            U.append(2*x*U[-1]-U[-2])
        for k in range(1,33):
            assert (1-T[k])**2+(1-x*x)*U[k]**2==2*(1-T[k])
            cnt["chebyshev_identities"]+=1
        M=F(1)
        for n in (2,4,8,16,32):
            f=sum(T[abs(a-b)] for a,b in product(range(n),repeat=2))/n**2
            g=(sum(T[:n])**2+(1-x*x)*sum(U[:n])**2)/n**2
            assert f==g and 0<=f<=1
            D=f**12
            step=M*(1-D)**2
            if lam:
                p=M*((1-D)/lam)**2
                assert lam**2*p==step
            for u in (F(0),F(1,2),F(99,100)):
                low=M-u*step
                assert step*(1-u)<=low<=1
                if step and lam:
                    R=low/lam
                    assert (step/lam)/R<=1/(1-u)
                    for V in [F(1),M]:
                        assert (lam/low)*(low*(1-V)/lam)==1-V
                        cnt["even_noise_cross_covariances"]+=1
                    assert step*(1-low)/low<=1/(1-u)
                cnt["variance_bounds"]+=1
            M-=step
            cnt["fejer_squares"]+=1

def odd(cnt):
    # Three labels (oldest, earlier, latest) with a nontrivial tilt on the oldest.
    c,b,u,v,y,z=[slot(i) for i in range(6)]
    Q={}
    R=[F(2),F(5,4),F(2,3)]
    for i,j in product(range(3),repeat=2):
        Q[2*i,2*j+1]=R[max(i,j)]
        Q[2*j+1,2*i]=-R[max(i,j)]
    V=order(scale(mul(b,c),F(3,7)))
    A=analytic(scale(V,-1),"exp")
    K=F(5,8)
    for index,entry in enumerate([scale(z,-1),y]):
        rho=scale(entry,K/R[2])
        for mask in range(16):
            W=mul(*(slot(i) for i in range(4) if (1<<i)&mask))
            h=mul(rho,A,W)
            right=mul(A,scale(add(der(W,index),der(W,index+2),
                                     scale(mul(der(V,index),W),-1)),K))
            lhs=evaluate(heat(h,Q))
            assert lhs==evaluate(heat(right,Q))
            cnt["odd_score_integration_by_parts"]+=1
            if lhs:
                cnt["nonzero_odd_scores"]+=1
    assert cnt["nonzero_odd_scores"]>=4


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    grid(cnt)
    polynomials(cnt)
    odd(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact finite open grid and rational polynomial and odd coefficient identities only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

