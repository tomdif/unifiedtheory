#!/usr/bin/env python3
"""Independent checks of the diagonal Fisher and moving-center deductions."""
from pathlib import Path
from fractions import Fraction as F
from random import Random
from flint import arb as A, arb_series as Jet, ctx
import argparse
import json

OUT=Path(__file__).resolve().parents[1]/'data/wilson_fisher_checks.json'
if not __debug__:
    raise RuntimeError('Assertions required')


def fl(x):
    return int((x*10**9).floor().unique_fmpz())


def center(p,w,L):
    def residual(m):
        return sum(t*((m-y)/L).tanh() for t,y in zip(p,w))
    lo,hi=A(0),A(512)
    assert residual(lo)<0<residual(hi)
    for _ in range(96):
        z=(lo+hi)/2
        test=residual(z)
        assert test<0 or test>0
        if test<0:
            lo=z
        else:
            hi=z
    return (lo+hi)/2+A(0,(hi-lo)/2)


def balanced(energy,vel):
    # Direct and empirical-log-score differentiation of the same implicit root.
    n=len(energy)
    a=[Jet([-x,y],3) for x,y in zip(energy,vel)]
    weights=[f.exp() for f in a]
    Z=sum(weights)
    LZ=Z.log()
    probabilities=[(j-LZ).exp() for j in a]
    p=[q[0] for q in probabilities]
    w=[(LZ-f)[0] for f in a]
    H=sum(u*v for u,v in zip(p,w))
    B=A(1)+A(n).log()
    L=A(1024)*(65*B).sqrt()
    m=center(p,w,L)
    T=[((m-y)/L).tanh() for y in w]
    D=sum(u*v*v for u,v in zip(p,T))
    assert 0<D<A(1)/1000 and abs(m-H)<(L+100*B+abs(m))*D.sqrt()
    fisher=sum(k[1]**2/k[0] for k in probabilities)
    assert (fisher-2*LZ[2]).contains(0)
    d=-sum(r[1]*(L*v-v*v) for r,v in zip(probabilities,T))/(1-D)
    assert abs(d)<(L+1)*(fisher*D).sqrt()/(1-D)
    root=Jet([m,d],3)
    # Explicit exponentials here keep the check independent of scalar tanh.
    test=Jet([0],3)
    for prob,f in zip(probabilities,a):
        a2=((root+f-LZ)*(2/L)).exp()
        rat=(a2-1)*(-(a2+1).log()).exp()
        test+=prob*rat
    assert test[0].contains(0) and test[1].contains(0)
    assert abs(test[1])<A(1)/10**18
    return abs(d)*(1-D)/((L+1)*(fisher*D).sqrt())


def sharp_family(m,x):
    # Two sectors with pressure 1 + m exp(-x), x proportional to P^4.
    # Derivatives here are taken in log P at P=1.
    j=Jet([0,4],3)
    cost=j.exp()*x
    Z=1+(-cost).exp()*m
    F=Z.log()
    q=(-cost-F).exp()*m
    p=(-F).exp()
    H=F+cost*q
    I=p[1]**2/p[0]+q[1]**2/q[0]
    V=x*x*p[0]*q[0]
    for err in [I-16*V,H[1]+4*V,F[1]-4*(F[0]-H[0]),I+4*H[1]]:
        assert err.contains(0) and abs(err)<A(1)/10**28
    assert V>0 and I>0


def algebra():
    for j in range(1,128):
        y=F(j,128)
        b=1/(1-y)
        assert 16*b*b-4*b-12==4*(b-1)*(4*b+3)
    assert 16*4-4*2-12==44
    assert 44*16==704 and 708<27**2
    assert F(5,3)**5/(F(5,3)-1)**2==F(3125,108)<29
    assert (1024**2)*65 < 8256**2
    assert 21*F(1,1000)<F(145,1000)**2
    assert (8256+101)**2*21 < (50000*F(855,1000))**2
    assert (8256+1)**2*21 < (40000*F(979,1000))**2
    assert 40000*27==1080000 and F(1080000)*100/99<1200000
    assert 1200000*F(1,10**7)==F(12,100)
    assert 4*1200000*F(1,10**7)==F(48,100)
    return 127

def checks(bits):
    ctx.prec=bits
    ctx.cap=3
    sharp=0
    for m in (1,3,27,10000,10**12):
        for t in (A(1)/200,A(1)/2,A(1),A(m+1).log(),A(20),A(55)):
            sharp_family(m,t)
            sharp+=1
    rng=Random(20261227)
    moving=0
    maximum=A(0)
    for n in (2,4,8,16):
        for _ in range(12):
            e=[0]+[A(rng.randrange(1,80))/5 for _ in range(n-1)]
            v=[0]+[A(rng.randrange(1,150)-75)/7 for _ in range(n-1)]
            if not any(v):
                v[1]=A(1)
            ratio=balanced(e,v)
            moving+=1
            if ratio>maximum:
                maximum=ratio
    return dict(sharp=sharp,balanced=moving,max_fraction_e9=fl(maximum),
                strip_factors=algebra())


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--write',action='store_true')
    opt=cli.parse_args()
    a=checks(192)
    assert a==checks(288)
    body=json.dumps(a,indent=2,sort_keys=True)+'\n'
    if opt.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()
