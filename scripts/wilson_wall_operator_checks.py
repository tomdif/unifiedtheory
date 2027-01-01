#!/usr/bin/env python3
"""Finite tests of wall projection, coverage, and binary lag arithmetic."""
from flint import fmpq as Q, fmpq_mat as Mat
from itertools import product
from random import Random
from collections import defaultdict
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError("assertions required")
OUT=Path(__file__).resolve().parents[1]/'data/wilson_wall_operator_checks.json'


def eye(n):
    return Mat([[int(i==j) for j in range(n)] for i in range(n)])


def col(v):
    return Mat([[x] for x in v])


def cond(law,held):
    keys=[tuple(x[i] for i in held) for x in law]
    mass=defaultdict(Q)
    for k,w in zip(keys,law.values()):
        mass[k]+=w
    return Mat([[w/mass[k] if k==j else 0 for j,w in zip(keys,law.values())]
                for k in keys])


def gram(G):
    assert G==G.transpose()
    n=G.nrows()
    for i in range(n):
        d=G[i,i]
        assert d>=0
        if not d:
            assert not any(G[i,j] for j in range(i+1,n))
        else:
            for j in range(i+1,n):
                for k in range(j,n):
                    G[j,k]=G[j,k]-G[i,j]*G[i,k]/d


def test_wall(rng,cnt):
    # z static, x,y on the wall, u and v in the independent conditional cells.
    # Three overlapping updates. u touches x, v touches y.
    def pair():
        return [[rng.randint(1,6) for _ in range(2)] for _ in range(2)]
    p,q,r,s,t=pair(),pair(),pair(),pair(),pair()
    law={(z,x,y,u,v):Q(p[z][x]*q[z][y]*r[x][y]*s[x][u]*t[y][v])
         for z,x,y,u,v in product(range(2),repeat=5)}
    mass=sum(law.values())
    law={k:v/mass for k,v in law.items()}
    W=cond(law,[0,1,2])
    active=([1,3],[2,4],[1,2,3,4])
    K=eye(32)*3
    for B in active:
        P=cond(law,[i for i in range(5) if i not in B])
        assert W*P==P*W
        assert P*W==cond(law,[i for i in range(3) if i not in B])
        K-=P
        cnt['wall_projections']+=1
    M=Mat([[w if i==j else Q(0) for j in range(32)]
           for i,w in enumerate(law.values())])
    gram(M*(K-eye(32)+W))
    gram(M*(K*K-K)*(eye(32)-W))
    cnt['positive_forms']+=2
    # Negative control: couple each off-wall variable to the wrong active side.
    bad={z:w*(1+z[2]*z[3]) for z,w in law.items()}
    proj=cond(bad,[0,1,3])
    wrong=cond(bad,[0,1,2])
    assert wrong*proj!=proj*wrong
    cnt['negative_controls']+=1


def test_cover(rng,cnt):
    for m in (2,3):
        points=list(product(range(2),repeat=m))
        laws=[Q(rng.randint(1,4)+60*int(len(set(x))==1)) for x in points]
        law=dict(zip(points,[v/sum(laws) for v in laws]))
        P=[cond(law,[i for i in range(m) if i!=j]) for j in range(m)]
        n=len(points)
        K=m*eye(n)-sum(P,Mat(n,n))
        def deficit(f):
            g=K*f
            return sum(w*(Q(9,10)*f[i,0]*g[i,0]-g[i,0]**2)
                       for i,w in enumerate(law.values()))
        f=col([2*x[0]-1 for x in points])
        T=eye(n)-K/m
        f=T**8*f
        d=deficit(f)
        assert d>0
        a=1-Q(9,10*m)
        q=1-Q(1,m)
        k=0
        while 8*m**3*q**k>d*a**k:
            k+=1
        # Inclusion-exclusion for words in which every box was refreshed.
        C=Mat(n,n)
        for mask in range(1<<m):
            selected=[x for i,x in enumerate(P) if mask>>i&1]
            C+=(-1)**(m-len(selected))*(sum(selected,Mat(n,n))/m)**k
        assert deficit(C*f)>=d*d*a**(2*k)/(16*m*m)
        missing=T**k-C
        assert all(missing[i,j]>=0 for i in range(n) for j in range(n))
        assert all(sum(missing[i,j] for j in range(n))<=m*q**k for i in range(n))
        cnt['covered_words']+=1
        cnt['longest']=max(cnt['longest'],k)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    rng=Random(271913)
    cnt=dict.fromkeys(('wall_projections','positive_forms','negative_controls',
                       'covered_words','longest'),0)
    for _ in range(15):
        test_wall(rng,cnt)
    for _ in range(3):
        test_cover(rng,cnt)
    rows=json.loads((OUT.parent/'wilson_cube_threshold_checks.json').read_text())
    rec={}
    for key,row in rows.items():
        g=Q(row['example'][1])
        m=int(key)**4
        k=int((3*m/(2*g)).ceil())
        assert 2*(k-1)*g<3*m<=2*k*g
        assert 0<g<1
        rec[key]=[k,2*k]
    assert rec['6']==[1964,3928]
    assert 1+Q(3,2)+Q(3,2)**2/2+Q(3,2)**3/6>1/Q(49,100)**2
    res=dict(counts=cnt,lags=rec)
    body=json.dumps(res,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(res)

if __name__=='__main__':
    main()
