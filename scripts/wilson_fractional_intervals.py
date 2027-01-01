#!/usr/bin/env python3
"""Propagate the six-cube inputs with a tangent bound on the electric response."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json

from flint import arb as A, ctx
from wilson_half_shift_steps import ratio as cv, up, ce, fl
from wilson_bessel_field_score import Z, r

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
DATA = Path(__file__).resolve().parents[1]/"data"
OUT = DATA/"wilson_fractional_intervals.json"
B, R, H = F("1.020"), F("1.0235"), F("1.28")
C, SCALE, PARTS = 648, 10**8, 12
SEEDS = (970600,888500,878700)
TARGETS = (1050000,2000000,3000000,3500000,3521400,3600000,3700000,
           3800000,3850000,3880000,3882000)


def panel(data):
    Q,v,t = (cv(F(x,10**9)) for x in data["caps_e9"])
    M = cv(F(data["vacuum_lower_e9"],10**9))
    vals = {int(k):[cv(F(x,10**9)) for x in row] for k,row in data["hinges_e9"].items()}
    def nz(h):
        return 3*h[1]+3*h[2]+h[3]
    coeff = []
    for c in range(42,49):
        excess = min(up((k-c)*t+nz(vals[k])) for k in range(60,73,2))
        abc = up(4*(c/cv(B)-M)),up(4*vals[c][0]/cv(B)),up(4*v*excess/cv(B))
        assert all(x>0 for x in abc)
        coeff.append(abc)
    return up(Q),coeff


def tangent(L,coeff):
    lines = [(up(a+b/(2*L.sqrt())),up(c+b*L.sqrt()/2)) for a,b,c in coeff]
    def flow(d):
        assert d>=0
        if d==0:
            return L
        return min(up(L+(L+y/x)*(x*cv(d)).expm1()) for x,y in lines)
    return flow


def go(bits):
    ctx.prec = bits
    src=json.loads((DATA/"wilson_half_shift_slopes.json").read_text())
    thermal=json.loads((DATA/"wilson_fractional_shifts.json").read_text())
    assert F(src["base"])==B and F(src["stop"])==R and 2*(R-B)<H-B
    assert H==F(src["pressure"]["trial"])
    prices = {k["seed_e8"]:k["rate_e8"]["16"] for k in thermal["rows"]
              if k["aspect_min"]=="3/2" and k["new_time_min"]=="2"}
    per_step = {str(u):prices[u]//6 for u in SEEDS+TARGETS}
    base = cv(B)
    slope=cv(F(src["spatial_slope_e9"],10**9))
    q = r(1,base)
    # The spatial factor remains increasing over the full interval.
    assert q+slope>r(1,cv(R)) and r(1,cv(R))>q
    logbase=Z(base).log()
    def iso(u,Q,x):
        assert B<=B+x<=R and 0<u<Q
        if not x:
            return u
        y=cv(x)
        cost=(q+slope)*y+logbase-Z(cv(B+x)).log()
        assert cost>0
        return up(u*(4*C*cost+2*cv(x/(H-B))*(Q/u).log()).exp())
    panels=[(F(j["stop"]),*panel(j)) for j in src["panels"]]
    table={}
    for seed in SEEDS:
        L=up(A(seed)/SCALE)
        left=B
        endpoints={}
        steps=[]
        for stop,Q,coeff in panels:
            assert stop-left==F(1,2000)
            h=(stop-left)/PARTS
            for _ in range(PARTS):
                flow=tangent(L,coeff)
                def test(b):
                    return iso(flow(b-left),Q,b-B)
                end=test(left+h)
                start=test(left)
                assert start<end
                for u in TARGETS:
                    target=A(u)/SCALE
                    if u in endpoints or end<target:
                        continue
                    if start>=target:
                        # Prior panels cover this boundary by continuity.
                        endpoints[u]=int(left*SCALE)
                        continue
                    lo=int(left*SCALE)
                    hi=int((left+h)*SCALE)+1
                    while hi>lo+1:
                        mid=(lo+hi)//2
                        if test(F(mid,SCALE))<target:
                            lo=mid
                        else:
                            hi=mid
                    if F(lo,SCALE)>left:
                        assert test(F(lo,SCALE))<target
                    endpoints[u]=lo
                L=flow(h)
                left+=h
            assert left==stop
            steps.append(dict(stop=str(left),electric_e12=ce(L),full_e12=ce(end)))
        assert left==R
        for u in TARGETS:
            if u not in endpoints:
                assert end<A(u)/SCALE
                endpoints[u]=int(R*SCALE)
        table[str(seed)]=dict(panels=steps,endpoints_e8={str(u):endpoints[u] for u in TARGETS})
    return dict(scope="Requires the six-cube graph bounds and recorded panel coefficients",
                substeps=PARTS,rate_per_tick_e8=per_step,table=table)


def main():
    par=ArgumentParser(description=__doc__)
    par.add_argument("--write",action="store_true")
    args=par.parse_args()
    result=go(160)
    assert result==go(256)
    body=json.dumps(result,sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print("Both precisions agree",result["rate_per_tick_e8"])
    for seed,d in result["table"].items():
        print(seed,list(d["endpoints_e8"].values()),d["panels"][-1])


if __name__=="__main__":
    main()
