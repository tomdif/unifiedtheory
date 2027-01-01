#!/usr/bin/env python3
"""Thermal crossing estimates using order-by-order spatial interpolation."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json

from flint import arb as A, ctx
import wilson_bessel_field_score as b
import wilson_grade_response as g
import wilson_nested_pressure as p
import wilson_pressure_response as w

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/"data/wilson_half_shift_slopes.json"
C,B,R,D = 648, F("1.020"), F("1.0235"), F(".0791")
STEP = F(1,2000)
TRIAL = F(p.TRIAL)
SCALE = 10**8
PARTS = 12
SEEDS = (970600,888500,878700,869917)
TARGETS = (1050000,1200000,1500000,1800000,2000000,2500000,
           3000000,3300000,3400000,3500000,3510000,3520000,3521400)
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def panel(full,tails,stop):
    z0=(stop/B)**2
    vals=w.moments(full,tails,Z=z0,D=D)
    z=g.cv(z0)
    log=z.log()
    l,r=g.cv(B),g.cv(stop)
    q=b.r(1,l)
    assert l*(q-b.r(2,r))>g.cv(D) and b.r(2,r)>r/8 and r/8>r/10
    assert 1/r>b.r(2,l)
    vac=4*(1/r+b.r(2,l)-b.r(1,r))*(1-1/(1+C*4*q**6))
    assert vac>0
    def nonzero(a):
        return 3*(a[1]+a[2])+a[3]
    cap=min(A("1.459")*z**k+log*(vals[k][0]+nonzero(vals[k]))
            for k in range(42,49)).upper()-1
    # The cap on the nonzero sectors includes the total before the derivative.
    odd=range(60,73,2)
    assert 1015+4350+5565+454<=11384
    assert 3*(1015+4350+1360)+560+5565+454<=26754
    v=min(A(".011384")*z**k+log*max(vals[k][1:]) for k in odd).upper()
    t=min(A(".026754")*z**k+log*nonzero(vals[k]) for k in odd).upper()
    def score(floor):
        a=min((k*t+nonzero(vals[k])).upper() for k in odd)
        ret=min((c+vals[c][0]/floor.sqrt()+v*(a-c*t)/floor).upper()
                for c in range(42,49))
        ans=((ret/l-vac)/C).upper()
        assert ans>0
        return ans
    return cap,score,dict(stop=str(stop),caps_e9=list(map(b.upper,(cap,v,t))),
             vacuum_lower_e9=b.lower(vac),
             hinges_e9={str(k):list(map(b.upper,v0)) for k,v0 in vals.items()})


def spatial(bits):
    assert p.BASE=="1.020" and B<R<TRIAL and (R-B)/(TRIAL-B)<F(1,2)
    margins=p.go(bits,FINAL="1.0235")
    assert F(margins["stop"])==R
    l,h=g.cv(B),g.cv(TRIAL)
    extra=A(margins["difference_e9"])/10**9
    slope=((b.Z(h).log()-b.Z(l).log()+extra/C)/(h-l)-b.r(1,l)).upper()
    assert slope>0
    return slope,margins


def go(bits,full,tails):
    ctx.prec=bits
    slope,pressure=spatial(bits)
    panels=[panel(full,tails,B+i*STEP) for i in range(1,8)]
    assert B+len(panels)*STEP==R
    def iso(u,q2,x):
        assert 0<u<q2
        return (u*(4*C*g.cv(x)*(slope+(q2/u).log()/(2*C*g.cv(TRIAL-B)))).exp()).upper()
    table={}
    for seed in SEEDS:
        v=A(seed)/SCALE
        h=STEP/PARTS
        pieces=[]
        endpoints={}
        for j,(q2,score,_) in enumerate(panels):
            for m in range(PARTS):
                x0=j*STEP+m*h
                rate=score(v)
                def test(d):
                    u=(v*(4*C*g.cv(d)*rate).exp()).upper()
                    return iso(u,q2,x0+d)
                end=test(h)
                left=test(F(0))
                pieces.append((x0,left,end,v))
                for y in TARGETS:
                    target=A(y)/SCALE
                    if y in endpoints or end<target:
                        continue
                    if left>=target:
                        k=0
                    else:
                        k=0
                        hi=int(h*10**8)+1
                        while hi>k+1:
                            z=(k+hi)//2
                            if test(F(z,10**8))<target:
                                k=z
                            else:
                                hi=z
                        assert F(k,10**8)<=h and test(F(k,10**8))<target
                    endpoints[y]=int((B+x0+F(k,10**8))*10**8)
                v=(v*(4*C*g.cv(h)*rate).exp()).upper()
        assert set(endpoints)==set(TARGETS)
        table[str(seed)]={"endpoints_e8":{str(y):k for y,k in endpoints.items()},
                         "pieces_e12":[[str(x),b.upper(l,10**12),b.upper(r,10**12),
                                        b.upper(u,10**12)] for x,l,r,u in pieces]}
    return dict(base=str(B),stop=str(R),debit=str(D),pressure=pressure,
                spatial_slope_e9=b.upper(slope),panels=[row for _,_,row in panels],
                substeps=PARTS,table=table)


def main():
    par=ArgumentParser(description=__doc__)
    par.add_argument("--write",action="store_true")
    args=par.parse_args()
    full,_,theta=g.recover()
    assert theta<F("2.605")
    tails={f:w.tail(f,theta) for f in (0,4,6,12,18)}
    ans=go(160,full,tails)
    print("First pass",ans["spatial_slope_e9"],flush=True)
    for seed,d in ans["table"].items():
        print(seed,list(d["endpoints_e8"].values()),flush=True)
    assert ans==go(256,full,tails)
    body=json.dumps(ans,sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print("Both precisions agree")


if __name__=="__main__":
    main()

