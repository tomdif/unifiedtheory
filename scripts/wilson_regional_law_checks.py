#!/usr/bin/env python3
"""Rational checks for aligned sampling, single-branch bounds and weak rates."""
from flint import fmpq as Q
from itertools import product
from collections import defaultdict
from random import Random
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError("assertions required")
OUT=Path(__file__).resolve().parents[1]/'data/wilson_regional_law_checks.json'
bits=(0,1)


def normalize(data):
    norm=sum(data.values())
    return {k:v/norm for k,v in data.items()}


def marginal(data,fn):
    out=defaultdict(Q)
    for k,p in data.items():
        out[fn(k)]+=p
    return dict(out)


def aligned(rng,n,c):
    # Copy the left end of a chain whose two conditional laws differ at
    # the far right. Complete by the second conditional kernel.
    def edge(a,b):
        return Q(5+int(a==b))
    base={}
    for v in product(bits,repeat=n):
        w=Q(1)
        for a,b in zip(v,v[1:]):
            w*=edge(a,b)
        base[v]=w
    for rep in range(4):
        u=rng.randint(1,16)
        v=rng.randint(1,16)
        p=normalize({x:w*(u if x[-1] else 1) for x,w in base.items()})
        q=normalize({x:w*(v if x[-1] else 1) for x,w in base.items()})
        px,qx=(marginal(y,lambda x:x[0]) for y in (p,q))
        ratio=max(px[i]/qx[i] for i in bits)
        second={x:w*px[x[0]]/qx[x[0]] for x,w in q.items()}
        assert marginal(second,lambda x:x[0])==px
        assert max(second[x]/q[x] for x in q)==ratio
        assert abs(px[0]-qx[0])==Q(1,11)**(n-1)*abs(Q(u,u+1)-Q(v,v+1))
        c['chain_entries']+=len(base)
        c['aligned_pairs']+=1


def branch(rng,c):
    # Conditional on one branch's parents V,W,Z. Its current original
    # and donor seeds are x,y, the next fresh synthetic seed is z.
    # u,v are unused later seeds. Select swaps as a function of u,v too.
    laws=[]
    for i in range(5):
        k=rng.randint(1,8)
        laws.append({0:Q(k,9),1:Q(9-k,9)})
    X,Y,Z,U,V=laws
    def f(w,i,k):
        return w[k^i]
    def target(x,y,z,r,s):
        # First exchange synthetic with original (r), then donor (s).
        if r:
            x,z=z,x
        if s:
            y,z=z,y
        return x,y,z
    # Marginal of an adaptive construction compared with a majorant
    # formed by summing all choices *before* integrating the unused seeds.
    bound=defaultdict(Q)
    observed=defaultdict(Q)
    altered=defaultdict(Q)
    for x,y,z in product(bits,repeat=3):
        p=X[x]*Y[y]*Z[z]
        for r,s in product(bits,repeat=2):
            b=target(x,y,z,r,s)[2]
            bound[x,y,b]+=p
        for u,v in product(bits,repeat=2):
            r=int((x^z)==u)
            s=int((y^v) and (z^u))
            a,d,b=target(x,y,z,r,s)
            w=p*f(U,x,u)*f(V,y,v)
            observed[x,y,b,u,v]+=w
            altered[a,d,b]+=w
    assert sum(observed.values())==1 and sum(bound.values())==4
    ordinary=marginal(observed,lambda t:t[:3])
    assert all(m<=bound[x,y,b]*f(U,x,u)*f(V,y,v)
               for (x,y,b,u,v),m in observed.items())
    assert any(m>ordinary[x,y,b]*f(U,x,u)*f(V,y,v)
               for (x,y,b,u,v),m in observed.items())
    # The altered pair can be integrated out to control the synthetic
    # marginal. Reusing it as the parents of unused kernels is incorrect.
    assert marginal(altered,lambda t:t[2])==marginal(ordinary,lambda t:t[2])
    assert ordinary!=altered
    def ratio(A,B):
        return max(A[x]*B[z]/(A[z]*B[x]) for x,z in product(bits,repeat=2))
    C=(1+ratio(X,Z))*(1+ratio(Y,Z))
    assert all(m<=C*Z[b] for b,m in marginal(bound,lambda t:t[2]).items())
    c['future_dependent_choices']+=1
    c['negative_controls']+=2
    c['dominated_outputs']+=len(observed)

def weak(n,rng,c):
    # Finite dyadic analogue with rho = 1 - 2^(-n), so all checks exact.
    rho=1-Q(1,2**n)
    signs=(-1,1)
    law={(x,y):(1+x*y*rho)/4 for x,y in product(signs,repeat=2)}
    def K(v):
        px=defaultdict(Q)
        py=defaultdict(Q)
        for (x,y),p in law.items():
            px[x]+=2*p*v[x,y]
            py[y]+=2*p*v[x,y]
        return {(x,y):2*a-px[x]-py[y] for (x,y),a in v.items()}
    for weight,vec in [(1-rho,{(x,y):x+y for x,y in law}),
                       (1+rho,{(x,y):x-y for x,y in law}),
                       (2,{(x,y):x*y-rho for x,y in law})]:
        assert K(vec)=={k:weight*w for k,w in vec.items()}
        c['eigenvectors']+=1
    for _ in range(20):
        v={k:Q(rng.randint(-9,9),9) for k in law}
        mean=sum(p*v[k] for k,p in law.items())
        var=sum(p*(v[k]-mean)**2 for k,p in law.items())
        w=K(v)
        energy=sum(p*v[k]*w[k] for k,p in law.items())
        assert var<=min(1,2**n*energy)
        c['conditional_energies']+=1


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    rng=Random(271933)
    c=dict.fromkeys(('chain_entries','aligned_pairs','future_dependent_choices',
                     'negative_controls','dominated_outputs','eigenvectors',
                     'conditional_energies'),0)
    for n in range(2,12):
        aligned(rng,n,c)
    for _ in range(100):
        branch(rng,c)
    for n in range(1,81):
        weak(n,rng,c)
    body=json.dumps(c,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(c)


if __name__=='__main__':
    main()
