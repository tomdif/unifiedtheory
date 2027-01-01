#!/usr/bin/env python3
"""Adversarial finite checks of supporting sums and rectangular curvature."""
import argparse
from fractions import Fraction as F
from pathlib import Path
from random import Random
import json
from flint import arb as A, arb_series as Jet, ctx

OUT=Path(__file__).resolve().parents[1]/'data/wilson_spectral_lift_checks.json'
if not __debug__:
    raise RuntimeError('Assertions required')


def fl(a):
    return int((a*10**9).floor().unique_fmpz())


def secants():
    # The two signs of q must use the same mixing coefficient.
    n=0
    for i in range(-16,17):
        q=F(i,17)
        R=(1+q)/(1-q)
        for j in range(-12,13):
            y=F(j,12)
            kernel=(1-q*q)/(1+q*q-2*q*y)
            theta=(1+y)/2
            gap=theta*R+(1-theta)/R-kernel
            assert gap>=0 and (gap==0)==(i==0 or abs(j)==12)
            n+=1
    return n


def symmetric_positive(rng):
    u,v,a,b=[rng.randint(-3,3) for _ in range(4)]
    return (u*u+v*v+1, u*a+v*b, a*a+b*b+1)


def levels(B,C,x):
    inv=(-x.log()).exp()
    a,b,d=[x*u+inv*v for u,v in zip(B,C)]
    discr=((a-d)**2+4*b**2).sqrt()
    return ((a+d-discr)/2,(a+d+discr)/2)


def check(bits):
    ctx.prec=bits
    ctx.cap=3
    rng=Random(2026122711)
    families=count=slopes=0
    minrel=A(1)
    while families<24:
        B,C=symmetric_positive(rng),symmetric_positive(rng)
        if (B[0]-B[2])*C[1]==(C[0]-C[2])*B[1]:
            continue
        families+=1
        for numerator in (2,4,7,12,15):
            x=A(numerator)/7
            roots=levels(B,C,Jet([x,1],3))
            low,high=roots
            assert 0<low[0]<high[0]
            alpha=[(g[0]+x*g[1])/2 for g in roots]
            beta=[(g[0]-x*g[1])/2 for g in roots]
            assert all(t>0 for t in alpha+beta)
            # Eigenvalues of G(x) = xB+C/x. This is an accretive pencil.
            # Its second derivatives can be arbitrarily large
            # for individual branches near a crossing.
            for t in (A(1)/100,A(1)/17,A(1)/5):
                jets=[(-g*t).exp() for g in roots]
                Z=sum(jets)
                Fjet=Z.log()
                p=[y[0]/Z[0] for y in jets]
                mean=sum(w*g[1] for w,g in zip(p,roots))
                var=p[0]*p[1]*(low[1]-high[1])**2
                curvature=2*Fjet[2]
                charge=2*t*sum(w*b for w,b in zip(p,beta))/x**2
                assert (Fjet[1]+t*mean).contains(0)
                assert curvature>t*t*var-charge
                assert (curvature-t*t*var+2*t*sum(w*g[2] for w,g in zip(p,roots))).contains(0)
                slopes+=1
                for ratio in (A(2)/5,A(9)/10,A(11)/10,A(4)):
                    L=levels(B,C,x*ratio)
                    actual=sum((-t*v).exp() for v in L)
                    lower=sum((-t*(a*ratio+b/ratio)).exp() for a,b in zip(alpha,beta))
                    assert 0<lower<actual
                    if lower/actual<minrel:
                        minrel=lower/actual
                    count+=1
    # Avoided crossings. Individual upper cost curvature diverges,
    # while the weighted correction continues to have the correct sign.
    spikes=[]
    for exponent in (2,4,8,12,16):
        eps=A(1)/(10**exponent)
        g=levels((1,0,2),(2,eps,1),Jet([1,1],3))
        assert 2*g[1][2]>1/eps and 2*g[0][2]<5-1/eps
        assert 2*g[1][2]>g[1][0]-g[1][1]
        z=sum((-f).exp() for f in g)
        p=[(-f[0]).exp()/z[0] for f in g]
        diff=sum(w*(f[0]-f[1]-2*f[2]) for f,w in zip(g,p))
        assert diff>0
        if exponent<=12:
            spikes.append(fl(diff))
    # A countably infinite diagonal example with non-summable earlier powers.
    # At r=1 the list has eigenvalues k^(-4 tau), k>=2.
    assert 0<A(4).zeta()-1<1 and A(2).zeta()-1<1
    assert A(1)/4*4==1
    return dict(families=families,hessian_tests=slopes,support_tests=count,
                smallest_fraction_e9=fl(minrel),poisson_points=secants(),
                avoided_slack_e9=spikes,avoided_crossings=5)


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    opt=p.parse_args()
    a=check(192)
    assert a==check(288)
    body=json.dumps(a,sort_keys=True,indent=2)+'\n'
    if opt.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=='__main__':
    main()
