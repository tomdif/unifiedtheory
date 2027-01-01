"""Kinetic Wilson bridge diagnostics in SU(2) and exact tensor algebra."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from scipy.special import ive,roots_legendre
from math import prod,hypot

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_kinetic_spin_checks.json"



def spin(cnt):
    for b in [0.02,.25,1.,3.,10.,24.,100.,360.,1024.]:
        ns=np.arange(1,51)
        r=ive(ns+1,b)/ive(ns,b)
        r2=ive(ns+1,2*b)/ive(ns,2*b)
        q=r*r
        v=b*(1-q)/r-(2*ns+1)
        S=b/(b+3)
        c=.5*((2*b+6)/(2*b+3))**(1/3)
        assert q.max()<S
        assert np.all(v>0) and np.all(v<1)
        assert np.all(6*q*v<=(1-q)*(2+q)+1e-8)
        assert np.all((1-r2*r2)/(1-q)>c)
        cnt['bessel_ratios_and_barriers']+=len(ns)


def bridges(cnt):
    a,g=roots_legendre(320)
    theta=(a+1)*np.pi/2
    for b in [.125,.25,1.,4.,12.,36.,128.,512.,1024.,4096.]:
        R=2*b*np.cos(theta/2)
        w0=lambda y: 2*ive(1,y)/y
        w=g*np.sin(theta)**2*np.exp(R-2*b)*w0(R)/w0(b)**2
        assert abs(w.sum()-1)<2.e-10
        ns=np.arange(1,11)
        t=w@((ive(1+ns,R[:,None])/ive(1,R[:,None]))**2)
        s=(ive(1+ns,b)/ive(1,b))**2
        S=b/(b+3)
        c=.5*((2*b+6)/(2*b+3))**(1/3)
        L=lambda n: (1-(1-c+c*S)**n)/(1-S**n)
        assert np.all((1-t)/(1-s)>=L(ns)-1.e-8)
        assert (1-t[0]**4)/(1-s[0]**4)>=L(4)
        if b>1000:
            assert abs(b*((1-t[0])/(1-s[0])-.5)-.625)<.004
            assert abs(b*((1-t[0]**4)/(1-s[0]**4)-.5)-1.75)<.01
        cnt['single_link_radial_quadratures']+=len(ns)
        cnt['invariant_four_link_squares']+=1


def tensor(cnt):
    rng=np.random.default_rng(91876)
    for m in range(1,17):
        for j in range(20):
            c=F(j+1,21)
            x=[F(int(k),100) for k in rng.integers(0,100,size=m)]
            S=max(x)
            r=lambda a:(1-prod(1-c+c*y for y in a))/(1-prod(a))
            assert r(x)>=r([S]*m)>=c
            assert r([S]*(m+1))>=r([S]*m)
            cnt['exact_tensor_ratios']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    tensor(cnt)
    spin(cnt)
    bridges(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite arithmetic and quadrature diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

