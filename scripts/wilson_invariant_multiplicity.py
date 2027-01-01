"""Exact finite spectral checks for the invariant count and cube criterion."""
import argparse
from collections import defaultdict
from itertools import product
from math import comb, factorial, prod
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_invariant_multiplicity.json"


def clocks(weights):
    # The largest weight is the vacuum. Use a common denominator throughout.
    n=min(len(weights),8)
    e=[1]+[0]*n
    for v in weights:
        for j in range(n,0,-1):
            e[j]+=v*e[j-1]
    p=[0]+[sum(v**j for v in weights) for j in range(1,n+1)]
    for j in range(1,n+1):
        assert j*e[j]==sum((-1)**(i-1)*e[j-i]*p[i] for i in range(1,j+1))
    for r in range(1,n):
        assert weights[r]*e[r]<=(r+1)*e[r+1]
        assert e[r+1]<=e[r]*sum(weights[r:])
    return n,n-1


def test(blocks,permuting):
    # Coordinates within block i are independent stationary signs, with
    # one-step autocorrelation r_i/den. A flips a whole block at a time.
    den=32
    index=prod(factorial(n) for n,r in blocks) if permuting else 1
    scale=den**sum(n for n,r in blocks)
    eig=defaultdict(list)
    inv=[]
    for k in product(*(range(n+1) for n,r in blocks)):
        w=prod(r**j * den**(n-j) for j,(n,r) in zip(k,blocks))
        mult=prod(comb(n,j) for j,(n,r) in zip(k,blocks))
        tag=tuple(j%2 for j in k)
        eig[tag].extend([w]*mult)
        if not any(tag):
            inv.extend([w] * (1 if permuting else mult))
    inv.sort(reverse=True)
    assert inv[0]==scale
    N=0
    for sector in eig.values():
        sector.sort(reverse=True)
        assert len(sector)<=index*len(inv)
        left=right=0
        for j,w in enumerate(sector):
            left+=scale-inv[j//index]
            right+=2*(scale-w)
            assert left<=right
            N+=1
    assert N==2**sum(n for n,r in blocks)
    np=nr=0
    for t in (1,2,5):
        a,b=clocks([w**t for w in inv])
        np+=a
        nr+=b
    return dict(prefixes=N,newton=np,ratios=nr,unique_characters=len(eig))


def verify():
    totals=defaultdict(int)
    for lengths in [(1,),(2,),(3,),(4,),(8,),(2,2),(2,3),(4,3),
                    (3,3,3),(1,2,3,4),(4,4,4)]:
        for rs in ((1,31,17,28),(23,23,23,23),(31,30,29,28)):
            for mode in (False,True):
                row=test(list(zip(lengths,rs)),mode)
                for k,v in row.items():
                    totals[k]+=v
                totals['models']+=1
    # The factor two for the linear energy cannot be lowered uniformly.
    for n in range(2,130):
        a=1
        g=2*n-1
        assert (n-1)*g<=2*n*a*n
        assert 2*n-g==1
    return dict(totals)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    res=verify()
    j=json.dumps(res,indent=2,sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(j)
    else:
        assert OUT.read_text()==j
    print(j)

