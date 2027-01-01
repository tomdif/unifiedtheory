#!/usr/bin/env python3
"""Normalized Wilson fourth moment from the two-pressure/grade comparison."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import json

from flint import ctx, arb as A
import wilson_grade_response as g
import wilson_bessel_field_score as b
import wilson_nested_pressure as p

OUT=Path(__file__).resolve().parents[1]/'data/wilson_pressure_response.json'
C=648
B=F(p.BASE)
R=F(p.FINAL)
Z=(R/B)**2
D=F(7965,10**5)
if not __debug__:
    raise RuntimeError('Assertions required.')


def tail(f,theta):
    # At fixed residual support lower bound f, disjoint positions for ordered marks.
    limits=[F(1)]
    for j in range(162):
        limits.append(limits[-1]*theta*max(C-f-4*j,0)/C)
    fall=[1]
    for j in range(1,163):
        fall.append(fall[-1]*j)
    a=[min(limits[r]*fall[j-r]/fall[j] for r in range(j+1)) for j in range(163)]+[F(0)]
    assert a[0]==1 and all(t>=u>=0 for t,u in zip(a,a[1:]))
    return [a[k]-a[k+1] for k in range(163)]


def moments(full,tails,*,Z=Z,D=D):
    z=g.cv(Z)
    log=z.log()
    assert log>0 and Z*949<948*F(1075,1000)
    cost=81*948*z**948/g.cv(F(1075,1000))**300
    slope=4*(1-D)
    sums={}
    for f,pp in tails.items():
        seq0=[A(0)]*164
        seq1=[A(0)]*164
        u=(log*g.cv(slope)).exp()
        for j in range(162,-1,-1):
            v=g.cv(pp[j])*u**j
            seq0[j]=seq0[j+1]+v
            seq1[j]=seq1[j+1]+j*v
        sums[f]=seq0,seq1
    powers=[z**(2*j) for j in range(150)]
    adjust={f:(-log*f*g.cv(D)).exp() for f in tails}
    def calc(c):
        a=[A(0)]*4
        for i,row in enumerate(full):
            n=2*i
            for h,v in enumerate(row):
                if not v:
                    continue
                f=6*h if h else 4*int(n!=0)
                offset=n-f*D-c
                k=max(0,(-offset)//slope+1)
                assert k<=162
                s0,s1=sums[f]
                t=g.cv(offset)*s0[k]+g.cv(slope)*s1[k]
                assert t>0 or (t==0 and s0[k]==0)
                a[h]+=t*powers[i]*adjust[f]*v/10**24
        return [g.cv(g.RHO)*(u+cost) for u in a]
    return {i:calc(i) for i in (42,43,44,45,46,47,48,60,62,64,66,68,70,72)}


def secondary(s,t):
    # Arbitrary coefficients in [0,t] on the two-period torus. The temporal
    # test keeps only its two temporal links. Then iterate on spatial faces.
    H=5*t
    cap=b.shortcap(t,H,2)
    e,h=b.fields(t,H)
    x=A(1)
    for _ in range(24):
        y=t*(3*x+2*cap)
        x=(b.r(1,t)+y*h)/(1+y*e)
        assert 0<x<1
    return cap,x


def go(bits,full,tails):
    ctx.prec=bits
    a=p.go(bits)
    z=g.cv(Z)
    delta=z.log()
    l,r=g.cv(B),g.cv(R)
    q=b.r(1,l)
    assert l*(q-b.r(2,r))>g.cv(D) and b.r(2,r)>r/8 and r/8>r/10
    assert 1/r>b.r(2,l)
    vac=4*(1/r+b.r(2,l)-b.r(1,r))*(1-1/(1+C*4*q**6))
    assert vac>0
    vals=moments(full,tails)
    def nonzero(t):
        return 3*t[1]+3*t[2]+t[3]
    base=vals[44]
    Q=A('1.459')*z**44+delta*(base[0]+nonzero(base))
    assert 1015+4350+5565+454<=11384
    assert 3*1015+3*4350+3*1360+560+5565+454<=26754
    odd=vals[62]
    v=A('.011384')*z**62+delta*max(odd[1:])
    t=A('.026754')*z**62+delta*nonzero(odd)
    jt,js=secondary(l,r)
    U=Q*(2*C*(r-l)*(js-q)).exp()-1
    assert U>0
    table=[]
    windows=[]
    for seed in (1020000,970600,961408,923402,888500,879637,878700,874745,869917,850000,800000):
        F0=A(seed)/10**8
        def score(c,k):
            ret=c+vals[c][0]/F0.sqrt()+v*((k-c)*t+nonzero(vals[k]))/F0
            return b.upper((ret/l-vac)/C),c,k,b.upper(ret)
        e,c,k,d=min(score(c,k) for c in range(42,49) for k in range(60,73,2))
        en=(U/F0).log()/2
        s=a['magnetic_excluding_energy_e9']+b.upper(en/(C*(A(p.TRIAL)-r)))
        total=e+s
        table.append([seed,c,k,d,b.upper(en),e,s,total])
        for target,rate in ((1050000,1100),(1043000,2370),(1020000,5320),(970600,10006),
                            (923402,13450),(888500,16235),(878700,16924)):
            if seed>=target: continue
            wish=(A(target)/seed).log()/(4*C)
            j=min(5500,b.lower(wish*10**9/total,10**7))
            assert 0<A(j)*total/10**16<wish and B+F(j,10**7)<=R
            windows.append([seed,target,rate,10200000+j])
    return dict(stop=str(R),debit=str(D),vac_low_e9=b.lower(vac),short_e9=list(map(b.upper,[jt,js])),
                grades_e9={str(k):list(map(b.upper,p0)) for k,p0 in vals.items()},
                caps_e9=list(map(b.upper,[Q,v,t,U])),slopes=table,windows=windows)


def main():
    arg=ArgumentParser()
    arg.add_argument('--write',action='store_true')
    opt=arg.parse_args()
    full,_,theta=g.recover()
    assert theta<F('2.605')
    tails={f:tail(f,theta) for f in (0,4,6,12,18)}
    x=go(160,full,tails)
    assert x==go(256,full,tails)
    x.update(theta=str(theta))
    data=json.dumps(x,sort_keys=True,indent=2)+'\n'
    if opt.write:
        OUT.write_text(data)
    assert OUT.read_text()==data
    print({k:x[k] for k in ('vac_low_e9','short_e9','caps_e9','slopes')})
    for s in x['slopes']:
        print(s[0],[w[-1] for w in x['windows'] if w[0]==s[0]])


if __name__=='__main__':
    main()
