#!/usr/bin/env python3
"""Outward checks of the slope argument and of fixed cut tests."""
import argparse
import json
from pathlib import Path
from fractions import Fraction as F
from flint import ctx,arb

PATH=Path(__file__).resolve().parents[1]/'data'/'wilson_slope_barrier_tests.json'
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def rational():
    drop=2*(1+F(1,5)+F(1,25))
    keep=3*F(24,25)**3
    assert drop<keep
    assert 3*(5**4-1)==1872
    assert 4*338*189*4*2048**2<10**13
    assert F(490,100000)/1000**3>F(1,10**15)
    margins={}
    for q in (1,6):
        c=2*F(1,10**18)*8**q/q
        assert c<F(1,4)
        margins[str(q)]=str(c)
    # Identity for J(x*g(x)), with g_inf the independent spectator bound.
    cases=0
    for g0 in range(4):
        for gap in range(40):
            for u in range(5):
                for v in range(5):
                    g1=g0+gap
                    g2=g0+gap*F(u,16)
                    g5=g0+gap*F(v,100)
                    J=F(3,4)*g1+F(5,4)*g5-2*g2
                    assert J>=F(1,4)*(g1-g0)>=F(1,4)*(g1-g5)
                    cases+=1
    return dict(pressure_slack=str(keep-drop),J_cases=cases,powers=margins)


def interval(prec):
    ctx.prec=prec
    def floor(y):
        d=y.floor()
        assert d.is_exact()
        return int(d.unique_fmpz())
    a=arb(1)/10**18
    target=arb(1)/10**32
    factor=8*a*arb(8).sqrt().sqrt()
    assert factor<arb(1)/4
    assert 2*a*arb(2).log()+arb.pi()*target<arb(2)/10**18
    assert 1-(-arb(1)/10**15).exp()>arb(9)/10**16
    rows=[]
    for r,p,q,kind,lb in [(128,1,8,'correlation',83),
                           (256,1,2,'correlation',81),
                           (512,1,2,'gap',79),
                           (1024,1,10,'gap',77)]:
        u=arb(p)/q
        b=u if kind=='correlation' else 2/(1+(1+2*u).sqrt())
        k=r//8-1
        rate=2*k*(1/b).acosh()
        assert rate>lb
        assert 2*k<r//4 and 2*(-rate).exp()<target
        # Evaluate the Chebyshev denominator by an independent recurrence.
        x=2/(b*b)-1
        v,w=arb(1),x
        for _ in range(1,k):
            v,w=w,2*x*w-v
        assert w>0 and 1/w<target
        assert (1/w-1/rate.cosh()).contains(0)
        rows.append(dict(cuts=r,kind=kind,test=str(F(p,q)),
                         exponent_e6=floor(rate*10**6),
                         chebyshev_e40=floor(10**40/w)))
    delta=(arb(1)/4).exp()-1
    weak=4*(625*delta*delta-128).exp()+(-arb(625)/8).exp()+8*arb(1)/10**35
    fine=5*arb(-80).exp()+arb(1)/10**34
    assert 36*640**2==80*184320 and 14745600==80*184320
    assert weak<target and fine<target
    return dict(rows=rows,weak_e40=floor(weak*10**40),fine_e40=floor(fine*10**40))

def main():
    cli=argparse.ArgumentParser()
    cli.add_argument('--write',action='store_true')
    args=cli.parse_args()
    checks=rational()
    a=interval(160)
    b=interval(256)
    assert a==b
    record=dict(scope="conditional scalar estimates only",rational=checks,
                interval_precision=[160,256],sweeps=a)
    txt=json.dumps(record,sort_keys=True,indent=2)+'\n'
    if args.write:
        PATH.write_text(txt)
    assert PATH.read_text()==txt
    print(txt,end='')


if __name__=='__main__':
    main()
