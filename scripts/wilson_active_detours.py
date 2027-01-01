#!/usr/bin/env python3
"""Magnetic pressure variation after the grade comparison. Run with assertions."""
from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path
import json

from flint import arb as A, ctx
import wilson_bessel_field_score as fs
import wilson_grade_response as gr

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'data/wilson_active_detours.json'
if not __debug__:
    raise RuntimeError('Assertions required.')


def geometry():
    def move(x,k):
        y=list(x)
        y[abs(k)-1]+=1 if k>0 else -1
        return tuple(y)
    def link(x,k):
        return (x,k) if k>0 else (move(x,k),-k)
    def other(e,k):
        x,d=e
        return frozenset([e,link(x,k),link(move(x,k),d),link(move(x,d),k)])
    def star(e):
        return {other(e,j) for j in [1,2,3,4,-1,-2,-3,-4] if abs(j)!=e[1]}
    o=(0,0,0,0)
    target=other((o,1),2)
    active={}
    pairs=[]
    for i,e in enumerate(sorted(target)):
        a=next(j for j in (1,2,-1,-2) if abs(j)!=e[1] and other(e,j)!=target)
        b=(3,-3,4,-4)[i]
        ys=[(move(e[0],k),e[1]) for k in (a,b)]
        active[i]={e,*ys}
        pairs.extend([(e,y,other(e,k)) for y,k in zip(ys,(a,b))])
    lines=set.union(*active.values())
    assert len(lines)==12
    hit={}
    for e in lines:
        for s in star(e):
            if s==target: continue
            hit[s]=s & lines
    assert {s:g for s,g in hit.items() if len(g)>1}=={s:{e,y} for e,y,s in pairs}
    # Coordinates in all incident faces have diameter < 6, so no aliases.
    corners=[p for s in hit for x,j in s for p in (x,move(x,j))]
    widths=[max(col)-min(col) for col in zip(*corners)]
    assert max(widths)<6
    return dict(active=len(lines),pair_faces=len(pairs),retained=len(hit),widths=widths)


def fields(x,H,y):
    c,d=fs.fields(x,H)
    lost=4*fs.r(1,x)*A('.07458')*(1-(1-y)**2)
    return c-lost,d-lost*(1/x+fs.r(2,x))


def sharpen(a,b):
    assert 1<b and (b is a or b<a) and a<A('1.21')
    # a is the larger of the two caps. k,v are decreasing with the argument.
    k=fs.r(1,5*a)/(5*a)
    v=fs.r(1,6*a)/(6*a)
    T=A('.07458')*5*a*fs.r(1,5*a)
    y=k*k*2*(2*v+A('1.5')*v*v)/T.sqrt()
    assert 0<y<A('.03')
    c,d=fields(a,3*a+2*b,y)
    e,f=fields(b,4*a+b,y)
    g,h=fields(b,5*b,y)
    ra,rb=fs.r(1,a),fs.r(1,b)
    s,t=fs.update(a,b)
    for _ in range(16):
        a0=3*a*s+2*b*t
        a1=4*a*s+b*t
        a2=5*b*t
        for u in (a0,a1,a2):
            assert 2*y*u<ra*(1-y) and 2*y*u<rb*(1-y)
        s,t=(ra+d*a0)/(1+c*a0),(rb+(f*a1+h*a2)/2)/(1+(e*a1+g*a2)/2)
        assert ra<s<1 and rb<t<1
    return s,t,y


def rates(bits,ref):
    ctx.prec=bits
    b=gr.cv(gr.B)
    x=gr.cv(gr.STOP)
    q=fs.r(1,b)
    raw=fs.shortcap(x,5*x,4)
    s,t,y=sharpen(x,x)
    assert abs(s-t)<A('1e-30')
    C=ref['bounds_e9']['total']
    U=A(C)/10**9*(2*648*(x-b)*(raw-q)).exp()-1
    # Use the spatial upper bound uniform in each interval, including its right endpoint.
    cells=[]
    for i in range(1,91):
        cells.append(sharpen(x+A(i)/500,x)[0])
    slopes=[]
    for low,N,e,_ in ref['slopes']:
        F=A(low)/10**8
        E=(U/F).log()/(2*648)
        w=[]
        for h in (55,60,65,70,75,80,85,90):
            srate=sum(cells[:h])/h+E*500/h-q
            w.append((fs.upper(srate),h))
        v,h=min(w)
        slopes.append([low,e,v,h,e+v])
    out=[]
    for seed in (1020000,970600,923402,888500,878700,850000,800000,730000):
        low,e,v,h,r=max(z for z in slopes if z[0]<=seed)
        for target,rate in ((1050000,1100),(1043000,2370),(1020000,5320),(970600,10006),
                            (923402,13450),(888500,16235)):
            if seed>=target: continue
            wish=(A(target)/seed).log()/2592
            d=min(4000,fs.lower(wish*10**9/r,10**7))
            assert 0<A(d)*r/10**16<wish and d<=4000
            out.append([seed,target,rate,10200000+d])
    return dict(cells_up_e9=list(map(fs.upper,cells)),iso_e9=fs.upper(s),
                saving_low_e9=fs.lower(y),short_e9=fs.upper(raw),vac_low_e9=fs.lower(q),
                moment_e9=fs.upper(U),slopes=slopes,windows=out)


def main():
    cli=ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    g=geometry()
    assert fs.cap_poly()['tests']==680
    ref=json.loads(gr.OUT.read_text())
    full,tail,m=gr.recover()
    for bits in (160,256):
        data=gr.evaluate(bits,full,tail)
        assert all(ref[k]==v for k,v in data.items())
    p=rates(160,ref)
    assert p==rates(256,ref)
    body=json.dumps(dict(geometry=g,comparison=p),sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    del p['cells_up_e9']
    print(json.dumps(p))


if __name__=='__main__':
    main()

