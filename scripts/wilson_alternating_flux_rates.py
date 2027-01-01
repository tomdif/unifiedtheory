#!/usr/bin/env python3
"""Upper enclosures for alternating flux and spectator growth on Wilson tori."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
import json
from pathlib import Path

from flint import arb as A, ctx
from wilson_half_shift_steps import ratio, up, w2, fl, ce

OUT = Path(__file__).resolve().parents[1]/"data/wilson_alternating_flux_rates.json"
if not __debug__:
    raise RuntimeError("Use assertions")


def single(a,s,q,v0,w0):
    r=F(s,a)
    assert r>=F(3,2) and s%2==0 and 1<=q<=3
    b=up(2*v0.log1p())
    d=up(w0.log1p())
    x=v=up((b*ratio(r/(r-1))).expm1())
    for j in range(48):
        t=up(x.log1p()*ratio(1/r))
        v=min(v,up((b+t).expm1()))
        p=min(v,up((d+t).expm1()))
        w=min(w2(q,v,p),up(v*v))
        h=w**ratio(r/2) if r>=2 else v**ratio(2-r)*w**ratio(r-1)
        x=min(x,up(h))
    return v,w


def traces(u):
    @lru_cache(maxsize=None)
    def pair(a,c):
        # Upper bounds on U(a;c) and U(2a;c). Every accepted pair is valid.
        assert tuple(sorted(c))==c and len(c)==3
        assert a>=4 and a%4==0
        if c==(6,6,6) and a==4:
            return (u,up(u*u))
        choices=[]
        if a%8==0:
            prev=pair(a//2,c)
            if prev is not None and prev[1]<1:
                choices.append((prev[1],up(prev[1]**2)))
        for k in sorted(set(c)):
            if k<=6 or k<=2*a:
                continue
            assert k%4==0
            old=list(c)
            old[old.index(k)]=k//2
            prev=pair(a,tuple(sorted(old)))
            if prev is None or prev[0]>1:
                continue
            choices.append(single(a,k//2,c.count(k),*prev))
        if not choices:
            return None
        return tuple(min(x) for x in zip(*choices))

    @lru_cache(maxsize=None)
    def clock(c,t):
        choices=[]
        for a in (4,8,16,32,64,128):
            if a>t:
                break
            r=F(t,a)
            item=pair(a,tuple(sorted(c)))
            if item is None:
                continue
            v,w=item
            h=w**ratio(r/2) if r>=2 else v**ratio(2-r)*w**ratio(r-1)
            choices.append(up(h))
        assert choices
        return min(choices)
    return clock


def extend(p,c,t,l,clock,odd):
    e=clock(c,t)
    assert 0<p<A(1)/2 and t<l and e>0
    d=up(-(((-2*p).log1p()-e.log1p())*l/(l-t)).expm1())
    deduct=A(0)
    if 2*t>l and (t>4 or odd):
        assert l==3*t//2 and t in (4,8)
        if t==4:
            assert c in ((6,6,6),(6,6,12))
            if c==(6,6,6):
                M=up(A(".459"))
            else:
                M=up((2*A(".459").log1p()+clock(c,6).log1p()/3).expm1())
        else:
            M=clock(c,2*t-l)
        assert 2*e.sqrt()<A(3)/2*M
        deduct=(1-2*p)*e*e/M
    for _ in range(40):
        d=min(d,up(2*p+(e-((-d).log1p()*t/l).expm1())**(A(l)/t)-deduct))
    assert 0<d<1
    den=clock(c,2*l)
    return up(-(((-d).log1p()*2-den.log1p()).expm1())/2)


def logprice(x):
    return fl(-x.log())


def estimate(seed,odd,rate,coef):
    u=up(A(seed)/10**8)
    clock=traces(u)
    p=up(u*u.sqrt())
    if odd:
        assert seed==970600
        assert 11384**2*26754 < 3500000000000
        p=up(A(35)/10**7)
    record=[]
    for m in (1,2,4):
        n=6*m
        l=n*m
        for j in (1,2):
            t=2*l//3 if m==1 else l//2
            for L in (l,2*l):
                c=(n,j*n,L)
                p=extend(p,c,t,l,clock,odd)
                record.append(["spectator",list(c),l,t,logprice(p)])
            l*=2
            c=(j*n,l,l)
            p=up((p*(1+clock(c,n)))**2)
            assert 0<p<A(1)/2
            record.append(["flux",list(c),n,n,logprice(p)])
    z=clock((48,48,48),32)
    a=A(36)*rate/1000
    b=A(coef)/100
    assert rate>=25 and coef>=199
    assert p<(-a*64-5).exp()
    assert 5*z<(-8*b).exp()
    assert (b-A(40).log()/8)*A(3)/2-a>(5+A(1000).log())/64
    return dict(seed_e8=seed,sector=odd,sigma_e3=rate,decay_e2=coef,
                trace_cost_e8=logprice(z),flux_cost_e8=logprice(p),steps=record)


def go(prec):
    ctx.prec=prec
    u=A(1)/10**6
    c=A(21)/10
    vmax=c*c*u
    assert 6*(6*vmax).exp()<7
    assert 7*(7*vmax).sqrt()<A(4)/100
    assert (2+vmax)+(1+vmax)**2*A(4)/100<c
    assert c**3<10
    assert vmax**2+(1+vmax**2)*(10*u)**(A(3)/2)<A(33)/1000*u
    assert w2(3,c**3,A(33)/1000)<5
    h=A(199)/100
    assert (-8*h).exp()/5 < u
    assert (24*8)**3*(-8*h).exp()/5 < A(173)/1000
    assert ((A(173)/1000).expm1())**(A(3)/2)<A(1)/10
    assert 24*8*(-8*h).exp()/5<A(1)/100
    assert (A(1)/100).exp()<A(25)/24
    assert A(40).log()>1
    assert 70*(-A(9)/10*64-5).exp()<A(1)/1000
    assert A(18).log()*4+A(6)/10<15
    assert A(70).log()+A(2)/10<5
    for v,cap in [(4,18),(8,70)]:
        r=A(1)
        for i in range(2):
            r=(v+A(32)/1000)*r+A(33)/1000
        assert r<cap
    return [estimate(*row) for row in (
        (970600,True,100,300),(970600,False,82,300),
        (1050000,False,78,290),(1200000,False,71,270),
        (1500000,False,59,240),(1800000,False,47,216),
        (2000000,False,38,199))]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    a=go(160)
    assert a==go(256)
    out=dict(scope="Scalar flux powers and thermal estimates conditional on input traces",
             rows=a)
    s=json.dumps(out,sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    for r in a:
        print(*(r[k] for k in ("seed_e8","sector","sigma_e3","decay_e2",
                                "trace_cost_e8","flux_cost_e8")))


if __name__=="__main__":
    main()

