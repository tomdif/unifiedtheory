#!/usr/bin/env python3
"""Exact finite controls for the hidden-sign SU(2) law and block comparison."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import comb
import json

OUT=Path(__file__).resolve().parents[1]/'data/wilson_conditional_block_test.json'
if not __debug__:
    raise RuntimeError('Run with assertions enabled.')


def controls():
    q=F(31,32)
    assert 128%4==0 and F(127,128*32)-F(1,64)>F(1,80)
    assert F(1,32)-F(2,128)==F(1,64)
    assert 3<1+2+2
    N=16**4//4
    assert N==16384 and q**32<F(1,2)
    assert N//128==128
    assert F(4*N,128)/2**(N//64)<F(1,2)
    assert 512*F(1,2)**(N//80)<F(1,10**50)
    loss=q**(N-1)+4*(N-1)*16**2*q**(N-2)
    assert loss<F(1,10**210)
    assert (1-q**(2*N//16))**2>1-F(1,10**27)
    assert (1-loss)/16>F(1,17)
    assert F(1,32)>F(3,2)/(N-2)
    # E Haar tau^2 = 1/4. E sqrt(1-tau^2/4) <= 1-E[tau^2]/8.
    # Independent cross-check by even moments of S^3 Haar.
    assert F(comb(2,1),4*2)==F(1,4)
    # Haar tau moments E[tau^(2j)] = Catalan_j / 4^j.
    poly=[]
    for n in range(1,11):
        a=[F(1)]
        for _ in range(n):
            b=[F(0)]*(len(a)+1)
            for i,r in enumerate(a):
                b[i]+=r
                b[i+1]+=r/2
            a=b
        moment=lambda i: F(comb(i,i//2),2**i*(i//2+1)) if i%2==0 else F(0)
        avg=sum(x*moment(i) for i,x in enumerate(a))
        poly.append(str(avg))
        assert avg>=1
    return dict(first_period=16,panels=N,colours=513,slow_lower='1/17',
                disagreement_loss_less='1e-27',projection_loss_factor_less='1e-210',
                bad_union_less='1e-50',haar_moments_of_1_plus_tau_over_2=poly)


def geometry(p):
    blocks={}
    count=0
    for t,k,y,x in product(range(p),range(p),range(0,p,2),range(0,p,2)):
        for j,(u,v,e) in enumerate(((x,y,1),(x+1,y,2),(x,y+1,1),(x,y,2))):
            key=(u,v,k,t,e)
            assert key not in blocks
            blocks[key]=(j,count%128)
        count+=1
    assert len(blocks)==p**4 and count==p**4//4
    assert count%128==0
    from collections import Counter
    c=Counter(blocks.values())
    assert len(c)==512 and set(c.values())=={count//128}
    return [p,count,len(blocks),len(c),min(c.values())]


def signs():
    # Small finite analog with E tau^2=1/4. Tau = +/- 1/2.
    # Check posterior, the two-event covariance, one-coordinate likelihood,
    # conditional heat cost, and the direct small bad-weight bound.
    rows=[]
    for n in (2,4,6,8):
        def likelihood(x,e):
            ans=F(1)
            for u in x:
                ans*=F(4+e*u,8)
            return ans
        def mu(x):
            return (likelihood(x,1)+likelihood(x,-1))/2
        def g(x):
            return (likelihood(x,1)-likelihood(x,-1))/(2*mu(x))
        samples=list(product((-1,1),repeat=n))
        sec=sum(mu(x)*g(x)**2 for x in samples)
        assert 1-sec<=F(31,32)**n
        h=n//2
        cov=sum(mu(x)*g(x[:h])*g(x[h:]) for x in samples)
        assert cov==(sum(mu(x)*g(x)**2 for x in product((-1,1),repeat=h)))**2
        assert cov>=(1-F(31,32)**h)**2
        form=F(0)
        for x in samples:
            assert mu(x)/mu(x[1:])==F(1,2)*(1+F(x[0],4)*g(x[1:]))
            for i in range(n):
                w=x[:i]+x[i+1:]
                form+=mu(x)*(g(x)-g(w))**2
        assert form<=n*F(31,32)**(n-1)
        rows.append([n,str(sec),str(cov),str(form)])
    return rows


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    opt=cli.parse_args()
    d=dict(constants=controls(),geometry=[geometry(p) for p in (16,24)],binary=signs())
    body=json.dumps(d,indent=2,sort_keys=True)+'\n'
    if opt.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()
