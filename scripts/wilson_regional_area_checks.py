#!/usr/bin/env python3
"""Integer geometry, exponent recurrence, and ordered pair substitutions."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from collections import defaultdict
import argparse
import json


if not __debug__:
    raise RuntimeError("assertions required")
OUT=Path(__file__).resolve().parents[1]/'data/wilson_regional_area_checks.json'


def slicing(r,m,counts):
    k,l=divmod(r,m)
    assert k>=4
    cuts=[-r]
    intervals=[]
    for j in range(m):
        w=k+int(j<l)
        c=cuts[-1]+w
        intervals.append((c,w))
        assert abs(c)+k-1<=r-1
        cuts.append(c+w)
    assert cuts[-1]==r
    assert all(d-c>=2*k for (c,_),(d,_) in zip(intervals,intervals[1:]))
    # Work in a=1000. Test full closed Voronoi intervals, including ties.
    J=set(v for v in range(-r-2,r+3) if any(abs(v-u)<=4 for u in cuts))
    assert len(J)<=9*(m+1)
    for v in range(-r-2,r+3):
        left,right=1000*v-500,1000*v+500
        for y in (left,right):
            assert abs(y-1000*v)<=500
        if v not in J:
            # A single reduced child interval contains the ENTIRE nearest-site bin.
            assert any(abs(1000*(c-v))+500<=1000*(k-1)-2 for c,w in intervals)
            counts['child_bins']+=1
        counts['all_bins']+=1
    counts['splittings']+=1
    counts['cells_4d']+=m**4
    n=2*r+5
    assert n**4-(n-len(J))**4<=4*9*(m+1)*n**3


def powers():
    p=Q(4)
    out=[]
    for stage in range(10):
        v=4/(p+1)
        q=4*p/(p+1)
        assert 4-v==v*p==q
        assert 0<q-3<(p-3)/4
        assert q==Q(3*4**(stage+2),4**(stage+2)-1)
        out.append([str(v),str(q)])
        p=q
    return out


def prefix(n,counts):
    sites=list(product(range(n),repeat=4))
    rank={v:k for k,v in enumerate(sites)}
    # One interval of prefix lengths per oriented plaquette (including boundary).
    # An outgoing square in axes i,j reads v,v+ei,v+ej.
    delta=[0]*(len(sites)+2)
    for v in product(range(-1,n),repeat=4):
        nbr=[rank.get(v)]
        for a in range(4):
            w=list(v)
            w[a]+=1
            nbr.append(rank.get(tuple(w)))
        for i in range(1,5):
            for j in range(i+1,5):
                ix=[x for x in (nbr[0],nbr[i],nbr[j]) if x is not None]
                if ix:
                    delta[min(ix)+1]+=1
                    delta[len(sites)+1 if len(ix)<3 else max(ix)+1]-=1
                    counts['squares']+=1
    hits=0
    for d in delta:
        hits+=d
        assert 0<=hits<=40*n**3
        counts['prefixes']+=1
    assert hits==0

def path_pairs(counts):
    # Open binary spin chains with fixed endpoints. Edge weights 3 and 1.
    for n in range(2,8):
        states=list(product(range(2),repeat=n))
        for a,b in product(range(2),repeat=2):
            def density(z):
                w=(a,)+z+(b,)
                return 3**sum(x==y for x,y in zip(w,w[1:]))
            law={w:density(w) for w in states}
            for i in range(n+1):
                out=defaultdict(int)
                for x,y in product(states,repeat=2):
                    u=y[:i]+x[i:]
                    v=x[:i]+y[i:]
                    assert u[:i]+v[i:]==y and v[:i]+u[i:]==x
                    out[u,v]+=law[x]*law[y]
                    counts['pair_swaps']+=1
                assert len(out)==len(states)**2
                assert all(t<=9*law[u]*law[v] for (u,v),t in out.items())


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    args=ap.parse_args()
    c=dict.fromkeys(('child_bins','all_bins','splittings','cells_4d',
                     'prefixes','squares','pair_swaps'),0)
    for r in range(4,105):
        for m in range(1,r//4+1):
            slicing(r,m,c)
    for n in range(1,11):
        prefix(n,c)
    path_pairs(c)
    result=dict(counts=c,recurrence=powers())
    body=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(result)


if __name__=='__main__':
    main()
