#!/usr/bin/env python3
"""Finite controls for clock variance, mixed shapes and cut predictions.

No estimate on the large-volume Wilson transfer is computed here.
"""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
from flint import arb, ctx
from wilson_cut_entropy_tests import powers, largest_cov

PATH=Path(__file__).resolve().parents[1]/'data'/'wilson_thermal_shape_tests.json'
if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def shapes():
    # For every spectator triple used in (6)-(8), assign a table row
    # and the neighboring scale. Include the variance-probe collars.
    b=F(5)
    grid=(1/b,F(1),b)
    tallies={}
    for v in product(grid,repeat=3):
        c=min(v)
        row=tuple(sorted((int(x/c) for x in v),reverse=True))
        assert row[-1]==1 and set(row)<={1,5,25}
        tallies[str(row)]=tallies.get(str(row),0)+1
        lower=1/b
        upper=24 if c>=1 else 5
        assert F(row[0],26)*c <= lower*(1-F(1,4096))
        assert 26*c>=upper*(1+F(1,4096))
    assert len(tallies)==6
    corners=list(product(grid[1:],repeat=4))
    def weights(x):
        return [prod((5-u)/4 if t==1 else (u-1)/4 for t,u in zip(a,x))
                for a in corners]
    ops=0
    for x in product(grid[:2],repeat=4):
        W=weights(x)
        assert sum(abs(u) for u in W)==F(7,5)**x.count(1/b)
        for mask in product((0,1),repeat=4):
            val=lambda y: prod(z for z,k in zip(y,mask) if k)
            assert sum(w*val(z) for w,z in zip(W,corners))==val(x)
            assert val(tuple(5*t for t in x))==5**sum(mask)*val(x)
            ops+=1
    rows=[]
    for k in range(5):
        def poly(t,x):
            return sum(prod(a) for a in combinations((t,x,1,1),k))
        left=F(poly(5,2)-poly(1,2),8)
        right=F(poly(24,1),96)+F(poly(24,5),160)
        if k in [1,2]:
            assert left>right
        rows.append([k,str(left),str(right)])
    assert rows[1]==[1,'1/2','19/40'] and rows[2]==[2,'2','19/10']
    assert 4*338*189*4*2048**2 < 10**13
    return dict(spectators=tallies,basis_checks=ops,pressure_rows=rows)


def trial(A,s):
    n=len(A)
    m,h=s//2,s//4
    r=range(n)
    lam=sum(A[0])
    assert all(sum(row)==lam and 2*row[j]>lam for j,row in enumerate(A))
    K=powers(A,2*s)
    tr=[sum(M[i][i] for i in r) for M in K]
    Z=tr[s]
    z=arb(Z)/(lam**s)
    pi=[arb(K[s][i][i])/Z for i in r]
    d=arb(largest_cov(K,h,m,Z)[0])/(Z*Z)
    # Gram vectors at a single cut, tested against the true product law.
    cov=arb(0)
    margin=arb(0)
    for i,j in product(r,repeat=2):
        q=arb(K[m][i][j]**2)/Z
        gram=arb(K[m][i][j])/arb(K[m][i][i]*K[m][j][j]).sqrt()
        cov+=(q-pi[i]*pi[j])*gram
        margin+=q/gram
    bound=arb(tr[m])*lam**m/Z
    if len(set(K[m][i][i] for i in r))==1:
        assert (margin-bound).contains(0)
    else:
        assert margin<bound
    assert cov<arb.pi()*d
    assert z/(arb(tr[m])/lam**m)<1/z+arb.pi()*d
    def post(a):
        return {(i,j): [arb(K[a][i][k]*K[a][k][j])/K[2*a][i][j] for k in r]
                for i,j in product(r,repeat=2)}
    pA=post(3*h//2)
    pB=post(h//2)
    pairs=list(product(r,repeat=2))
    def roots(p):
        return {k:[x.sqrt() for x in y] for k,y in p.items()}
    def mean(w):
        return [sum(arb(K[h][i][j]*K[s-h][i][j])*w[i,j][k]/Z for i,j in pairs) for k in r]
    v,w=roots(pA),roots(pB)
    v0,w0=mean(v),mean(w)
    J=HH=joint=arb(0)
    for i,j,a,b in product(r,repeat=4):
        f,g=(i,j),(a,b)
        q=arb(K[h][i][j]*K[h][j][a]*K[h][a][b]*K[h][b][i])/Z
        J+=q*sum(pB[g][k]*(pB[g][k]/pA[f][k]).log() for k in r)
        HH+=q*sum((v[f][k]-w[g][k])*(v[f][k]-w[g][k]) for k in r)
        joint+=q*sum((v[f][k]-v0[k])*(w[g][k]-w0[k]) for k in r)
    def logmean(l):
        return sum(arb(K[l][i][j]*K[s-l][j][i])/Z*arb(K[l][i][j]).log()
                   for i,j in pairs)
    # Constants from the marginal and Perron normalizers cancel.
    comb=2*logmean(h//2)-logmean(h)-2*logmean(3*h//2)+logmean(3*h)
    err=J-comb
    assert err.contains(0) and abs(err)<arb(2)**-110
    assert HH<J and joint<arb.pi()*d/2, (A,s,HH,J,joint,d,arb.pi()*d/2)
    norm2=sum(x*x for x in w0)
    affinity=sum(w0[i]*pi[i].sqrt() for i in r)
    assert norm2<affinity and affinity<1/z.sqrt()
    assert 1-norm2<J+arb.pi()*d
    return (1-1/z.sqrt())/(J+arb.pi()*d),HH/J

def batch(precision):
    ctx.prec=precision
    rng=Random(271204)
    rows=[]
    for n in (2,3,4):
        cases=[]
        for b in (1,5,20,1000):
            for j in range(4):
                A=[[0]*n for _ in range(n)]
                for i in range(n):
                    for k in range(i):
                        A[i][k]=A[k][i]=rng.randint(1,5)
                val=(b+3)*max(sum(v) for v in A)
                for i in range(n):
                    A[i][i]=val-sum(A[i])
                cases.append(trial(A,16*(1+j%2)))
        def trunc(y):
            z=(10**9*y).floor()
            assert z.is_exact()
            return int(z.unique_fmpz())
        rows.append(dict(n=n,trials=len(cases),max_bound_ratio_e9=max(trunc(a) for a,h in cases),
                         max_H2_KL_ratio_e9=max(trunc(h) for a,h in cases)))
    return rows


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    geometry=shapes()
    a=batch(160)
    b=batch(256)
    assert a==b
    record=dict(scope="finite calculations only",shapes=geometry,
                interval_precision=[160,256],posteriors=a)
    txt=json.dumps(record,sort_keys=True,indent=2)+'\n'
    if args.write:
        PATH.write_text(txt)
    assert PATH.read_text()==txt
    print(txt,end='')


if __name__=='__main__':
    main()
