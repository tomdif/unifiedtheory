#!/usr/bin/env python3
"""Finite Markov-chain controls of the two-character translation average."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import json
from flint import ctx, arb, fmpq as Q

REC=Path(__file__).resolve().parents[1]/'data/wilson_translation_affinity.json'
if not __debug__:
    raise RuntimeError('Run without -O.')


def fixed(q):
    i=(10**6*q).floor().unique_fmpz()
    assert i is not None
    return int(i)


def sinc(p,n):
    if not p:
        return arb(1)
    t=arb(abs(p))/n
    return t.sin_pi()/(arb.pi()*t)


def checks(bits):
    ctx.prec=bits
    tested=good=grids=0
    samples=[]
    for n in range(3,21):
        sites=list(product(range(n),repeat=2))
        shift=lambda x,y:(x%n,y%n)
        step0={(x,y):int(x==y==0) for x,y in sites}
        center=lambda a: (a+n//2)%n-n//2
        sc={x:sinc(center(x),n) for x in range(n)}
        cos={x:(arb(2*x)/n).cos_pi() for x in range(n)}
        for mode,refresh in product((1,2),(32,10**12)):
            v=dict(step0)
            for k in range(1,25):
                # Laziness 1/2 plus four translations by "mode". Each step
                # independently refreshes the position uniformly with prob 1/R.
                v={(x,y):4*v[x,y]+v[shift(x+mode,y)]+v[shift(x-mode,y)]
                    +v[shift(x,y+mode)]+v[shift(x,y-mode)] for x,y in sites}
                if k not in (1,3,8,24):
                    continue
                assert sum(v.values())==8**k
                stay=Q(refresh-1,refresh)**k
                f={p:1-stay+stay*n*n*Q(w,8**k) for p,w in v.items()}
                assert sum(f.values())==n*n and min(f.values())>0
                affinity=(sum(arb(x).root(3) for x in f.values())/(n*n))**3
                b=sum(abs(f[x,y]-f[shift(x+1,y)]) for x,y in sites)/(n*n)
                assert b==sum(abs(f[x,y]-f[shift(x,y+1)]) for x,y in sites)/(n*n)
                loss=arb.pi()**2*arb(b)**2/24
                largest=arb(0)
                for x,y in sites[1:]:
                    rho=arb(stay)*((4+2*cos[x*mode%n]+2*cos[y*mode%n])/8)**k
                    if (x,y) in ((1,0),(1,n-1),(n//2,n//2)):
                        direct=sum(arb(z)*cos[(u*x+w*y)%n] for (u,w),z in f.items())/(n*n)
                        assert direct.overlaps(rho)
                    assert affinity < 4*(1-sc[x]*sc[y]*rho)
                    assert rho<1-affinity/4+loss
                    if rho>largest:
                        largest=rho
                    tested+=1
                grids+=1
                for other in (Q(0),Q(1,20),Q(7,8)):
                    # Tensor product with a two-state factor fixed by translations.
                    r=arb(other**k)
                    D=1-(1+r*r)/(1+r)**2
                    d=affinity/4-D-loss
                    if d>0:
                        assert largest<1-d and r<1-d
                        good+=1
                    else:
                        assert d<0
                    if n in (7,13,20) and k in (3,24) and refresh==32 and not other:
                        samples.append([n,mode,k,fixed(affinity),fixed(d),fixed(1-largest)])
    return dict(nonzero_characters=tested,profiles=grids,two_clock_pairs=3*grids,
                positive_defect=good,examples_e6=samples)


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    x=checks(180)
    assert x==checks(256)
    body=json.dumps(x,sort_keys=True,indent=2)+'\n'
    if args.write:
        REC.write_text(body)
    assert REC.read_text()==body
    print(body)


if __name__=='__main__':
    main()
