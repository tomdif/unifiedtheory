"""Exact source recursion and finite mixed-transfer checks for odd electric energy."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, prod


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_returning_source_checks.json"


@lru_cache(None)
def moment(v):
    if any(i%2 for i in v):
        return Q(0)
    n=sum(v)//2
    return Q(prod(factorial(x)//factorial(x//2) for x in v),
             4**n*factorial(n+1))


def shift(v,i,k=1):
    return tuple(a+k*(i==j) for j,a in enumerate(v))


def radial(cnt):
    # Compare a coefficient of H^w times w! at arbitrary passive monomial u^v.
    for v in product(range(4),repeat=4):
        if sum(v)>5:continue
        for w in product(range(4),repeat=4):
            if sum(w)>5:continue
            a=tuple(x+y for x,y in zip(v,w))
            for i in range(4):
                lhs=moment(shift(a,i))
                move=w[i]*moment(shift(a,i,-1)) if w[i] else Q(0)
                pair=v[i]*moment(shift(a,i,-1)) if v[i] else Q(0)
                assert lhs==(move+pair)/(3+sum(a))
                cnt['differentiated_moments']+=1


def state_checks(cnt):
    # Small histories on a 4-cycle with two possible start sites.
    # Source choice, pairing, free moves and revisits are all allowed.
    for v in [(1,0,0,0),(2,1,0,0),(1,2,0,0),(3,2,0,0)]:
        def remaining(u,head,path):
            assert (sum(u)+int(head is not None))%2==1
            if head is None:
                for i,a in enumerate(u):
                    if a:remaining(shift(u,i,-1),i,path)
                return
            if len(path)>=7 or head==2:
                for k,(x,y,r) in enumerate(path):
                    dep=sum(z==x for z,_,_ in path[k+1:])
                    arr=sum(z==x for _,z,_ in path[k+1:])
                    assert dep<=r+arr
                    cnt['passive_source_charges']+=1
                cnt['terminated_histories']+=1
                return
            if u[head]:
                remaining(shift(u,head,-1),None,path)
            for d in (1,-1):
                i=(head+d)%4
                remaining(u,i,path+[(head,i,u[head])])
        remaining(v,None,[])


def connector(cnt):
    # Profile bounds for c and the volume of a concatenated path.
    for n in range(50):
        for l in range(13):
            assert prod(n+2+j for j in range(l))==factorial(n+l+1)//factorial(n+1)
            assert prod(n+2+j for j in range(l))<=(n+l+1)**l
            cnt['connector_bounds']+=1

def positive_steps(cnt):
    # Products of a one-link convolution, a commuting sign and a half weight.
    # Expanding in a two-element group makes the finite trace test exact.
    def mul(A,B):
        return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
    def tr(A):
        return sum(row[j] for j,row in enumerate(A))
    def power(A,n):
        V=[[int(i==j) for i in range(len(A))] for j in range(len(A))]
        for _ in range(n):
            V=mul(V,A)
        return V
    def transfer(m,n,g):
        D=[[m,0],[0,n]]
        return mul(D,mul([[1+g,1-g],[1-g,1+g]],D))
    for m,n in [(1,1),(1,2),(3,1)]:
        steps=[transfer(m,n,Q(j,4)) for j in range(-3,4)]
        target=tr(power(steps[-1],4))
        for a,b,c,d in product(steps,repeat=4):
            assert 0<tr(mul(mul(a,b),mul(c,d)))<=target
            cnt['signed_products']+=1


def mixed_arcs(cnt):
    # Sign parity exchanges two invariant subspaces of this four-state model.
    # The two positive transfers on the same orbit space need not commute.
    rng=np.random.default_rng(774922)
    reflection=np.eye(4)[[1,0,3,2]]
    E=np.array([[1,0],[1,0],[0,1],[0,1]])/np.sqrt(2)
    O=np.array([[1,0],[-1,0],[0,1],[0,-1]])/np.sqrt(2)
    def step():
        u=rng.uniform(.05,1,(4,4))
        v=u@u.T
        a=(v+reflection@v@reflection)/2
        return a/np.linalg.eigvalsh(a)[-1]
    def eig(A,W):
        x,w=np.linalg.eigh(W.T@A@W)
        return x,W@w
    for _ in range(48):
        a,b=step(),step()
        f,g=rng.normal(size=2)
        F=np.diag([f,-f,g,-g])
        spectra=[(eig(a,E),eig(b,O)),(eig(a,O),eig(b,E))]
        for t in (1,2,3,5):
            total=np.trace(np.linalg.matrix_power(a,t)@F@np.linalg.matrix_power(b,t)@F)
            sum0=0
            for (ls,u),(rs,w) in spectra:
                parts=(np.outer(ls,rs)**t)*(u.T@F@w)**2
                assert np.min(parts)>-1e-13
                sum0+=parts.sum()
            assert abs(total-sum0)<1e-12
            cnt['mixed_arc_models']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    radial(cnt)
    state_checks(cnt)
    connector(cnt)
    positive_steps(cnt)
    mixed_arcs(cnt)
    s=json.dumps({"counts":cnt, "scope":"Polynomial identities, sample histories and finite transfer models only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

