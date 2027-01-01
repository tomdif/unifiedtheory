#!/usr/bin/env python3
"""Compact Rayleigh test for the actual large-b APE2 reversal coefficient."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement,product
import json
from wilson_ape2_flip import pin,step,O,E,DATA

if not __debug__:
    raise RuntimeError("Assertions required")

REC = DATA/"wilson_ape2_response.json"


def trial():
    # Index by twice the edge midpoint displacement from (1,0,0,0).
    a = dict(zip(combinations_with_replacement((0,2,4),3),
                 [73290,31223,4792,13978,2663,730,8046,2115,612,193]))
    b = dict(zip(product((1,3),combinations_with_replacement((0,2,4),2)),
                 [-13706,-3517,-1009,-1700,-316,-138,-2971,-1817,-168,-1700,-212,-35]))
    t = {}
    for x in product(range(3),*([range(-2,3)]*3)):
        for i in range(4):
            if x[i] == 2:
                continue
            y = [2*(u-(j==0))+(i==j) for j,u in enumerate(x)]
            if i == 0:
                t[x,i] = a[tuple(sorted(map(abs,y[1:])))]
            elif y[0]:
                key = (abs(y[i]),tuple(sorted(abs(y[j]) for j in range(1,4) if j!=i)))
                t[x,i] = b[key]*(1 if y[0]*y[i]>0 else -1)
    return t


def fields(t):
    d,p = Counter(),Counter()
    for (x,i),v in t.items():
        for j in range(4):
            if i == j:
                continue
            a,b = sorted((i,j))
            w = v if i < j else -v
            d[x,a,b] += w
            d[step(x,j,0,-1),a,b] -= w
    # Adjoint incidence on the full cover. For every occurrence translate the
    # stencil so that it meets a trial edge. Retain only all-even origins.
    for mu in range(4):
        for (y,j),weight in pin(O,mu).items():
            for (x,i),v in t.items():
                if i != j or any((a-b)%2 for a,b in zip(x,y)):
                    continue
                p[tuple((a-b)//2 for a,b in zip(x,y)),mu] += weight*v
    return d,p


def widths(a):
    return [max(x[i] for x,*_ in a)-min(x[i] for x,*_ in a) for i in range(4)]


def fold(a,L):
    s = Counter()
    for (x,*h),v in a.items():
        s[(tuple(u%n for u,n in zip(x,L)),*h)] += v
    return s


def check():
    t = trial()
    d,p = fields(t)
    assert min(x[0] for x,i in p) <= 0 and E in p
    assert max(widths(d)) < 8 and max(widths(p)) < 4
    # The root is itself in the pin support, so these diameter checks also
    # suffice for deciding whether any other point can coincide with it.
    vals = {}
    for L in product((2,3,4), (3,4), (3,4), (3,4)):
        dc = fold(d,[2*n for n in L])
        pc = fold(p,L)
        sq = lambda y:sum(v*v for v in y.values())
        ratio = F(4*pc[E]**2,100*sq(dc)+4*sq(pc))
        assert F(448,1000) < ratio < F(1,2)
        vals["".join(map(str,L))] = int(ratio*10**9)
    return dict(trial_edges=len(t),curl_widths=widths(d),pin_widths=widths(p),
                lower_1e9=vals,min_lower_1e9=min(vals.values()))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    result = check()
    if args.write:
        REC.write_text(json.dumps(result,indent=2)+"\n")
    assert json.loads(REC.read_text()) == result
    print(result)

