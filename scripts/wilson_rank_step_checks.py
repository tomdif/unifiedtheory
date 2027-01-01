"""Finite-field ring counts, second-step obstruction, and conditional phase tests."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from math import prod
from itertools import product
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_rank_step_checks.json"


def F(q,d,j):
    return prod(q**d-q**i for i in range(j))


def H(q,j):
    return F(q,j,j)


def count(q,d,j):
    a,b=divmod(F(q,d,j)**2,H(q,j))
    assert b==0
    return a


def totals(cnt):
    for q,d,m in product([3,5,7,17,31,257,1019],range(3,19),range(2,18)):
        if m>=d:
            continue
        r=Q(1,q-1)
        n=[count(q,d,k) for k in range(d+1)]
        assert sum(n)==q**(d*d)
        z=sum(Q(k,q**(2*m*j)) for j,k in enumerate(n))
        zs=z/q**((d-m)**2)
        assert (1-r)**2<=zs<=(1+2*r)/(1-r)
        l=m-1
        wt=Q(H(q,l)*H(q,1),q**(2*d*m))**2
        good,rem=divmod(F(q,d,m)**2*H(q,2),H(q,m-2)*H(q,1)**4)
        assert rem==0
        v=good*wt*q**(d*d)/z
        assert 1-8*r<=v<=1
        assert Q(F(q,d,m)**2,q**(2*d*m))>=1-2*r
        assert 2*m*Q(1,2*m*q)<=Q(1,q)
        cnt["trace and mass tests"]+=1


def lines(q):
    yield (0,1)
    for t in range(q):
        yield (1,t)


def projectors(q):
    for v in lines(q):
        for x in product(range(q),repeat=2):
            if sum(i*j for i,j in zip(x,v))%q==1:
                yield np.outer(v,x)%q


def vectors(q,d):
    return [np.array(a,dtype=int) for a in product(range(q),repeat=d)]


def actual_tuples(cnt,q,d):
    # m=2. An actual conditional endpoint tuple is parametrized by its
    # first rank-one increment, second reversed increment and the last gap.
    mats=defaultdict(int)
    for x,y in product(vectors(q,d),repeat=2):
        mats[tuple((np.outer(x,y)%q).flatten())]+=1
    assert len(mats)==1+count(q,d,1)
    pairs=Counter()
    for x,c in mats.items():
        for y,e in mats.items():
            pairs[tuple((i+j)%q for i,j in zip(x,y))]+=c*e
    z=1+sum(Q(count(q,d,k),q**(4*k)) for k in range(1,d+1))
    assert Q(sum(a*a for a in pairs.values()),q**(8*d))==z/q**(d*d)
    cols=[]
    for x,y in product(vectors(q,d),repeat=2):
        if np.any((np.outer(x,y)-np.outer(y,x))%q):
            cols.append(np.stack((x,y),axis=1))
    assert len(cols)==F(q,d,2)
    P=list(projectors(q))
    assert len(P)==q*(q+1)
    copies=Counter()
    for X,Y in product(cols,repeat=2):
        D=(-np.outer(X[:,0],Y[:,0]))%q
        E=np.outer(X[:,1],Y[:,1])%q
        for p in P:
            a=(-X@p@Y.T)%q
            b=X@(np.eye(2,dtype=int)-p)@Y.T%q
            assert np.all((E-D-b+a)%q==0)
            assert mats[tuple(a.flatten())]==mats[tuple(b.flatten())]==q-1
            copies[bytes(np.concatenate((D,E,a)).astype(np.uint8))]+=1
    assert set(copies.values())=={(q-1)**2}
    assert len(copies)*(q-1)**2==len(cols)**2*len(P)
    cnt["concrete endpoint tuples"]+=len(copies)
    cnt["full factor representations"]+=sum(copies.values())


def phase_test(cnt,q):
    V=np.array(list(lines(q)))
    Y=np.mod(np.array(list(projectors(q))),q).reshape(q+1,q,2,2)
    assert np.all(((Y@Y-Y)%q)==0)
    # Given the image line, the additive character average is zero
    # unless that line is invariant. Test the complete phase histogram.
    for h in product(range(q),repeat=4):
        M=np.array(h).reshape(2,2)
        w=V@M.T
        inv=(w[:,0]*V[:,1]-w[:,1]*V[:,0])%q==0
        a=np.trace(M@Y,axis1=2,axis2=3)%q
        assert np.all(a[inv,:]==a[inv,:1])
        assert np.all(np.sort(a[~inv,:],axis=1)==np.arange(q))
        cnt["phase histograms"]+=q+1


def small_rank_power(cnt,q):
    # Direct rank counts on the 2 by 2 corner and integer-time path sums.
    v=vectors(q,2)
    step=Counter(tuple((np.outer(x,y)%q).flatten()) for x,y in product(v,repeat=2))
    p=Counter({(0,0,0,0):1})
    for t in range(1,6):
        nxt=Counter()
        for x,a in p.items():
            for y,b in step.items():
                nxt[tuple((i+j)%q for i,j in zip(x,y))]+=a*b
        p=nxt
        z=sum(u for (i,j,k,l),u in p.items() if (i*l-j*k)%q)
        x=Q(1,q**t)
        assert Q(z,q**(4*t))==Q(H(q,2),q**4)*(1-x)*(1-q*x)
        cnt["corner determinant laws"]+=1
    if q>=5:
        assert Q((q+1)**2,q)>Q(5,2)**2
        assert Q(19,20)*Q(3,2)>1
        cnt["negative root margins"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    totals(cnt)
    for q,d in [(2,3),(3,2)]:
        actual_tuples(cnt,q,d)
    for q in [2,3,5,7,11]:
        phase_test(cnt,q)
    for q in [2,3,5,7]:
        small_rank_power(cnt,q)
    s=json.dumps({"counts":cnt, "scope":"exact finite ring diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

