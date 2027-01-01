#!/usr/bin/env python3
"""Exact tests of the two resolutions used in the long-window comparison."""
from itertools import product
from pathlib import Path
from flint import fmpq as Q
from collections import defaultdict
import argparse
import json

if not __debug__:
    raise RuntimeError('requires assertions')
OUT=Path(__file__).resolve().parents[1]/'data/wilson_window_tests.json'
FULL=range(5)
SEEDS=list(product((0,1),repeat=5))
BASE=((4,), (0,1), (2,3))
BITS=list(product((0,1),repeat=2))


def dirty(x):
    return bool(x[0] and x[1])


def factors(x,u):
    base=(1+2*x[0]+3*x[1]+u*x[0]*x[1])*(2+x[2]+2*x[3]+x[2]*x[3])*(2+x[4])
    strong=(3+u*x[3]) if dirty(x) else 1
    weak=Q(20+x[2]*x[4],20)
    tail=1+Q(u*int(dirty(x))*x[4],37)
    return (base*strong,weak,tail)


def attach(x,y,xtra,u):
    z=factors(x,u)
    t=factors(y,u)
    weight=Q(z[0]*t[0])
    q=Q(23,24)
    for i,j in enumerate((1,2)):
        w=z[j]*t[j]
        weight*=w-q if xtra[i] else q
    return weight


def groups(z):
    x,y,(weak,tail)=z
    blocks=[t for t in BASE]

    def join(ends):
        nonlocal blocks
        new=[]
        merged=()
        for part in blocks:
            if set(part).intersection(ends):
                merged+=part
            else:
                new.append(part)
        blocks=new+[merged]

    top=dirty(x) or dirty(y)
    # Each lower component remains an interval of the resulting order.
    if top:
        join((0,1,3))
    if weak:
        join((2,4))
    if top and tail:
        join((0,1,4))
    return sorted(blocks,key=min)


def swap(z,sites):
    x,y,i=z
    a=list(x)
    b=list(y)
    for t in sites:
        a[t],b[t]=b[t],a[t]
    return (tuple(a),tuple(b),i)


def piece(parts,a):
    return next(t for t in parts if a in t)


def stage_a(z,a):
    C=piece(groups(z),a)
    B=piece(BASE,a)
    assert tuple(C[C.index(B[0]):C.index(B[0])+len(B)])==B
    return swap(z,C[:C.index(B[0])])


def stage_b(z,a,through):
    B=piece(BASE,a)
    return swap(z,B[:B.index(a)+through])


def pick(z,box):
    return [i for C in groups(z) if set(C).intersection(box) for i in C]


def likelihood(w,T):
    v=Q(0)
    for z,p in w.items():
        y=T(z)
        assert T(y)==z
        v+=w[y]**2/p
    assert v==sum(p*p/w[T(z)] for z,p in w.items())
    return v


def law(u):
    def single(x):
        a,b,c=factors(x,u)
        return a*b*c
    normal=sum(map(single,SEEDS))**2
    w={}
    red=defaultdict(lambda:Q(0))
    for x,y in product(SEEDS,repeat=2):
        for ij in BITS:
            z=(x,y,ij)
            p=attach(x,y,ij,u)/normal
            w[z]=p
            assert p>0
            red[x,y,None]+=p
        assert red[x,y,None]==single(x)*single(y)/normal
    assert sum(w.values())==1
    return w,red


def run(u,res):
    w,red=law(u)
    for z,p in w.items():
        C=groups(z)
        for decisions in product((0,1),repeat=len(C)):
            sites=[a for b,on in zip(C,decisions) if on for a in b]
            zz=swap(z,sites)
            assert groups(zz)==C and w[zz]==p and swap(zz,sites)==z
            res['whole']+=1
    for a in FULL:
        def A(z):
            return stage_a(z,a)
        I=likelihood(w,A)
        for through in (0,1):
            def B(z):
                return stage_b(z,a,through)
            J=likelihood(red,B)
            def T(z):
                return B(A(z))
            images=set()
            for z in w:
                C=piece(groups(z),a)
                y=T(z)
                assert swap(z,C[:C.index(a)+through])==y and A(B(y))==z
                images.add(y)
                res['prefixes']+=1
                res['changed_grouping']+=int(groups(z)!=groups(y))
                res['noninvolution']+=int(T(y)!=z)
            assert len(images)==len(w)
            for f in (lambda x: int(all(x)),lambda x: sum(x)%2,
                      lambda x: int(x[1]+x[4]==1),lambda x:Q(sum(x),5)):
                m=sum(p*f(z[0]) for z,p in red.items())
                y=sum(p*f(B(z)[0]) for z,p in red.items())
                t=sum(p*f(T(z)[0]) for z,p in w.items())
                assert m>0 and y>0 and t>0
                assert t*t<=I*y and y*y<=J*m and t**4<=I*I*J*m
                res['two_stage']+=1

    for box in [(0,), (1,), (4,), (0,4), (1,3), (1,4)]:
        def G(x):
            return 2*sum(x[a] for a in box)-len(box)
        for f in (lambda x:x[3]*x[4],lambda x:int(all(x)),lambda x:sum(x)%2,
                  lambda x:Q(sum(x),5),lambda x:x[0]*x[1]):
            lhs=rhs=lost=Q(0)
            for z,p in w.items():
                x,y,ij=z
                sites=pick(z,box)
                zz=swap(z,sites)
                assert G(zz[1])==G(x)
                lhs+=p*f(x)*(G(x)-G(y))
                rhs+=p*G(x)*(f(x)-f(zz[0]))
                # Deliberately discard the long indicator when choosing the graph.
                st=pick((x,y,(ij[0],0)),box)
                lost+=p*G(x)*(f(x)-f(swap(z,st)[0]))
            assert lhs==rhs
            res['covariances']+=1
            res['nonzero_covariance']+=int(lhs!=0)
            res['wrong_if_omitted']+=int(lost!=lhs)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    opts=p.parse_args()
    res=dict.fromkeys(('whole','prefixes','changed_grouping','noninvolution',
                       'two_stage','covariances','nonzero_covariance','wrong_if_omitted'),0)
    for u in (1,3,5):
        run(u,res)
    assert min(res.values())>0
    body=json.dumps(res,sort_keys=True,indent=2)+'\n'
    if opts.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()
