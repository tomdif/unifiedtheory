#!/usr/bin/env python3
"""Independent finite controls for the noninteger powers and early interpolation."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import expm1, factorial
import json
from random import Random

from flint import arb, ctx
from wilson_fractional_shifts import bound
from wilson_half_shift_models import logexc, raw, top

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.prec=160
rng=Random(30122026)
counts=Counter()


def bit(i):
    return bin(i).count("1")


def transform(x):
    return [sum((-1)**bit(i&j)*v for j,v in enumerate(x)) for i in range(len(x))]


def check(weights,moments,q,tag):
    # The orbit sum and each target moment are obtained without using the
    # aggregated transform rows of the proof.
    v=sum(weights)
    p=max(map(abs,transform(weights)[1:]))
    for r,actual in moments:
        h=float(r)
        direct=sum(2**bit(i)*(max(0,w)/2**bit(i))**h for i,w in enumerate(weights))
        envelope=float(bound(q,arb(v),arb(min(v,p)),r))
        assert 0<=actual<=direct+1.e-9*max(direct,1)
        assert direct<=envelope+1.e-9*max(direct,1)
        counts[tag]+=1


def spectra():
    powers=[F(3,2), F(17,10), F(2), F(113,50), F(53,20), F(8,3)]
    for q in range(1,4):
        for _ in range(250):
            # Each sign orbit occurs on every subset of the same size.
            reps=[[rng.randrange(1,1000)/1000 for _ in range(rng.randrange(1,6))]
                  for _ in range(q+1)]
            copies=[reps[bit(i)]*(2**bit(i)) for i in range(2**q)]
            weights=list(map(sum,copies))
            moments=[(r,sum(x**float(r) for orbit in copies for x in orbit)) for r in powers]
            check(weights,moments,q,"finite spectra")


def fields():
    for a,s in [(4,6),(3,6),(4,8),(6,10),(6,12)]:
        for m in (0.85,1.2,1.7):
            for q in range(1,4):
                c=(2*s,)*q+(s,)*(3-q)
                for j in range(2**q):
                    assert abs(raw(m,a,c,j)-a*top(m,c)-logexc(m,a,c,j))<1.e-8
                    counts["independent shifted determinants"]+=1
                signs=[expm1(logexc(m,a,c,j)) for j in range(2**q)]
                weights=[x/2**q for x in transform(signs)]
                assert min(weights)>-1.e-10
                tests=[(F(t,a),expm1(logexc(m,t,c))) for t in (s,2*a,4*s//3)]
                check(weights,tests,q,"Gaussian fractional bounds")
                for t,j in product((a,s),range(s,2*s+1)):
                    x=logexc(m,t,(j,)+c[1:])
                    y=logexc(m,t,(s,)+c[1:])
                    z=logexc(m,t,c)
                    assert x<=j/(2*s)*z+(2-j/s)*y+1.e-10
                    counts["intermediate clocks and sides"]+=1
            def cube(n):
                return raw(m,n,(n,n,n))
            # The two-cube inequality for three intermediate sizes.
            n=a
            defect=16*cube(n)-cube(2*n)
            for side in (n,(3*n)//2,2*n):
                c=(side,)*3
                cost=2*logexc(m,n,c)-logexc(m,2*n,c)
                assert 0<=cost<=defect*(side/n)**3/8+1.e-8
                counts["two cube comparisons"]+=1


def thermal():
    # Noncommuting strip matrices. The Frobenius norm is at most one.
    spectrum = (F(1),F(1,2),F(1,3),F(0))
    for k,b,j in product((1,2,5),(1,3),(0,1,2,8)):
        L=3*(2*b+(j+2)*k)
        den=sum(x**L for x in spectrum)
        l=L-2*b-(j+2)*k
        tail=sum(x**l for x in spectrum[1:])
        for _ in range(12):
            B=[[F(rng.randrange(-5,6),20) for _ in spectrum] for _ in spectrum]
            assert sum(t*t for row in B for t in row)<=1
            def ret(i):
                return sum(x**(L-2*b-i*k)*y**(i*k)*B[d][a]**2
                           for a,x in enumerate(spectrum) for d,y in enumerate(spectrum))/den
            dif=ret(j)-2*ret(j+1)+ret(j+2)
            main=sum(y**(j*k)*(1-y**k)**2*B[d][0]**2 for d,y in enumerate(spectrum))
            assert 0<=main<=F(1,2)**(j*k)
            assert abs(dif*den-main)<=4*tail
            assert abs(dif)<=F(1,2)**(j*k)+4*tail
            counts["exact thermal differences"]+=1
    assert 56<F(".19337")*sum(F("5.7")**i/factorial(i) for i in range(14))
    assert F(".59162")*10>F("5.7") and F(".00966")*600>F("5.7")


if __name__=="__main__":
    spectra()
    fields()
    thermal()
    print(json.dumps(dict(counts=counts,scope="Finite spectra and Gaussian controls only"),
                     indent=2,sort_keys=True))
