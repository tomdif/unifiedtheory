#!/usr/bin/env python3
"""Verify the path partition and the two finite all-link bounds by interval arithmetic."""
import argparse
from itertools import product
import json
from math import prod

from flint import arb as A, ctx


def require(b, msg):
    if not b:
        raise ArithmeticError(msg)


def phase(v):
    return sum((2 if i//2==j//2 else 1)*x*y
               for i,x in enumerate(v) for j,y in enumerate(v) if i<j) % 8


def returns(d):
    # All reduced closed walks of length < 8 in the base lattice, pointed at 0.
    # A translation contributes a linear form whose increments sum to zero by axis.
    counts = {4:0,6:0}
    v = [0]*d
    a = [0]*d
    def visit(k,prev,first):
        if k>=4 and not any(v) and first != -prev:
            counts[k] += 1
            require(any(a), 'short cycle in lift')
        if k==6 or k+sum(abs(z) for z in v)>6:
            return
        h = phase(v)
        for i in range(d):
            for sign in (-1,1):
                step = sign*(i+1)
                if step == -prev:
                    continue
                v[i] += sign
                diff = phase(v)-h
                a[i] = (a[i]+diff) % 8
                visit(k+1,step,first or step)
                a[i] = (a[i]-diff) % 8
                v[i] -= sign
    visit(0,0,0)
    require(counts[4]==4*d*(d-1) and counts[6]>0,'base count')
    return {str(k):v for k,v in counts.items()}


def geometry(d):
    offsets = [16*(j//2)+j%2 for j in range(8)]
    slots = sorted(c+2*k for c in offsets for k in range(8))
    require(slots==list(range(64)), 'residue partition')
    for c in offsets:
        cluster={c+2*u for u in range(8)}
        require(min(abs(x-y) for x in cluster for y in cluster if x!=y)==2, 'parallel')
        for u,v in product(range(8),repeat=2):
            path = range(c+2*u,c+64+2*v)
            private = range(c+15,c+63)
            require(50<=len(path)<=78 and len(private)==48,'path length')
            require(all(x in path and x%64 not in cluster and (x+1)%64 not in cluster
                        for x in private),'private links')
    # Valid for every phase, including the graph-color condition (phase zero).
    for h in range(8):
        records=[r for r in product(range(8),repeat=d) if sum(r)%8==h]
        for i in range(d):
            require(len(records)==len({r[:i]+r[i+1:] for r in records})==8**(d-1),
                    'transverse bijection')
    return returns(d)


SCALE=10**24


def ceiling(x):
    return int((x*SCALE).upper().ceil().unique_fmpz())


def bound(d):
    periods=[81920]*3+([40960] if d==4 else [])
    require(all(n%512==0 and n//64>=8 for n in periods),'periods')
    edges=d*prod(periods)//64
    q=A(901789)/10**6
    require(A(15).bessel_i(2)/A(15).bessel_i(1)<q,'tilt')
    r=q**96
    s=(1+r)/(1-r)**3-1
    h=4*(4*d-2)
    require(h*s<1 and 9*r**8<4,'series')
    cycles=sum((2*d-1)**(l-1)*4*r**l/(l*(1-9*r**l/4)) for l in range(8,12))
    tail=s*(h*s)**11/(1-h*s)
    total=edges*(cycles+tail)
    eta=total.expm1()
    require(eta < (A(35)/10**15 if d==3 else A(776)/10**10),'joint density')
    return dict(periods=periods, graph_count=8**(d-1), path_count=edges,
                projected_base_returns=geometry(d), support_upper=ceiling(s),
                cycle_log_upper=ceiling(edges*cycles), tail_log_upper=ceiling(edges*tail),
                chi_square_upper=ceiling(eta), prediction_upper=ceiling(2*eta))


def run(bits):
    ctx.prec=bits
    return dict(denominator=SCALE, private=48, step=64, girth_lower=8,
                spatial=bound(3), spacetime=bound(4))


if __name__=='__main__':
    from pathlib import Path
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,choices=(160,256),default=160)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    data=json.dumps(run(args.bits),indent=2,sort_keys=True,allow_nan=False)+'\n'
    if args.write:
        (Path(__file__).resolve().parents[1]/'data/wilson_window_lifts.json').write_text(data)
    print(data,end='')
