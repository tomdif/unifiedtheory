#!/usr/bin/env python3
"""Exact finite-angle competition on the sym27 block for every coarse side >= 3."""
from fractions import Fraction as F
from itertools import product,combinations
import json
from math import isqrt
from pathlib import Path
from argparse import ArgumentParser
from wilson_sym27_flip import paths

if not __debug__:
    raise RuntimeError("Assertions required")

DATA = Path(__file__).resolve().parents[1] / "data"
INPUT = DATA / "wilson_sym27_flip_patch.json"
OUT = DATA / "wilson_sym27_flip_patch_bounds.json"
O = (0,)*4
T = 2000
B = 10**14
DOMAIN = [range(-1,4)]+[range(-2,3)]*3


def step(x,i,d):
    return x[:i]+(x[i]+d,)+x[i+1:]


def setup():
    coeff = json.loads(INPUT.read_text())
    assert len(coeff)==2000 and all(type(x)==int for x in coeff)
    links = [(x,i) for x in product(*DOMAIN) for i in range(4) if x[i]+1 in DOMAIN[i]]
    assert len(links)==len(coeff)
    return {e:(T*T-q*q,2*q*T,T*T+q*q) for e,q in zip(links,coeff) if q}


def walk(base,legs,U,period):
    a,b,c = 1,0,1
    x = base
    for i,s in legs:
        y = step(x,i,s)
        val = U.get((period(min(x,y)),i))
        if val:
            p,q,r = val
            a,b,c = a*p-b*s*q, b*p+a*s*q, c*r
        x = y
    assert a*a+b*b==c*c
    return F(a,c),F(b,c)


def upper(a):
    return -((-a.numerator*B)//a.denominator)


def cosine_lower(a,b):
    # Floor from below, including negative numerators.
    assert a*a+b*b>0
    r = (B*a)**2/(a*a+b*b)
    k = isqrt(r.numerator//r.denominator)
    if a < 0:
        return -k - int(k*k!=r)
    return k


def based(mu):
    # Every possible coarse base whose path intersects the patch.
    return product(*[range(min(d)-(2 if j==mu else 1),max(d)+(1 if j==mu else 2))
                     for j,d in enumerate(DOMAIN)])


def verify(L,U0):
    def period(x):
        return tuple(a%(2*n) for a,n in zip(x,L))
    U = {(period(x),i):v for (x,i),v in U0.items()}
    assert len(U)==len(U0)
    # All edges and paths are recomputed after periodic identification.
    E = F(0)
    for i,j in combinations(range(4),2):
        bases={period(y) for x,k in U for y in (x,step(x,j if k==i else i,-1))
               if k in (i,j)}
        for base in bases:
            E+=1-walk(base,((i,1),(j,1),(i,-1),(j,-1)),U,period)[0]
    P=0
    flip=None
    for mu in range(4):
        ps=list(paths(mu))
        assert len(ps)==79 and sum(w for w,_ in ps)==1
        candidates=[x for x in based(mu) if all(i%2==0 for i in x)]
        for j in range(4):
            assert max(x[j] for x in candidates)-min(x[j] for x in candidates)<8
        for base in sorted({period(x) for x in candidates}):
            a,b=F(0),F(0)
            for w,p in ps:
                u,v=walk(base,p,U,period)
                a+=w*u
                b+=w*v
            if base==O and mu==0:
                flip=(a,b)
                a,b=-a,-b
            else:
                assert a>F(1,2)
            assert a>0
            P+=B-cosine_lower(a,b)
    assert flip is not None and flip[1]==0 and flip[0]<-F(1,2000)
    # Pick the smallest successful threshold within 1/1000.
    assert P < 2*B
    ratio = E/(2-F(P,B))
    assert upper(ratio) < 9397*B//1000
    assert upper(E)+18*P < 19827*B//1000
    return dict(shape=''.join(map(str,L)),E_ceil=upper(E),P_ceil=P,
                ratio_ceil=upper(ratio),flip_real_ceil=upper(flip[0]),
                act18_ceil=upper(E)+18*P)


def run():
    fields = setup()
    rows = [verify(ls,fields) for ls in product((3,4),repeat=4)]
    assert len(rows)==16
    return dict(unit_den=B,links=len(fields),rows=rows)


if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("--write",action="store_true")
    result=run()
    s=json.dumps(result,indent=2,sort_keys=True)+"\n"
    if ap.parse_args().write:
        OUT.write_text(s)
    print(s,end="")
