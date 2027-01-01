"""Finite checks for Wilson kinetic interpolation and spin-network rate bounds."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from math import exp, factorial, log, sqrt
import re
from scipy.special import ive

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_clock_flow_checks.json"


ROWS=[[6,0.1,0.89,1.13],[8,0.125,1,1.26],[10,0.15,1.13,1.06],[12,0.17,1.24,0.9],[16,0.2,1.42,0.68],[20,0.22,1.54,0.64],[24,0.23,1.56,0.96],[32,0.25,1.66,1.08],[64,0.3,2.09,0.61],[100,0.32,2.24,0.65],[200,0.34,2.36,0.8],[256,0.35,2.55,0.47],[500,0.36,2.63,0.5],[1000,0.365,2.65,0.58],[2000,0.37,2.77,0.39],[10000,0.374,2.91,0.16]]


def expup(x):
    assert 0<=x<=3
    # Include the first omitted term with a geometric tail.
    return sum(x**j/factorial(j) for j in range(32))+x**32/factorial(32)/(1-x/33)


def test_row(row,lean):
    b,d,u,gap=map(lambda x: F(str(x)),row)
    l=u-24*d/b
    H=F(1,2)+1/b
    a=F(1,2)-5/(8*b*b)
    assert b>=6 and 0<l<=u<=3
    assert [b,d*1000,u*100,gap*100]==lean[:4]
    assert expup(l)<=F(lean[4],1000000)
    assert expup(u)<=F(lean[5],1000000)
    loss=H*l**2/6+5*l**3/(12*b)+6/b**2*(expup(l)-1-l-l*l/2-l**3/6)
    slope=H*u/3+5*u*u/(4*b)+6/b**2*(expup(u)-1-u-u*u/2)
    assert a*l-loss-2*d>F(1,20000)
    assert 12*(a-slope)>gap>0


def C(n):
    return n*(n+2)


def W(n):
    return F(2*C(n),n+1)


def casimir(cnt):
    for n in range(1,27):
        for m in range(1,27):
            ks=range(abs(n-m),n+m+1,2)
            p=lambda k: F(k+1,(n+1)*(m+1))
            h=lambda k: C(k)-C(n)-C(m)
            assert sum(p(k) for k in ks)==1
            assert sum(p(k)*h(k) for k in ks)==0
            assert sum(p(k)*h(k)**2 for k in ks)==F(4*C(n)*C(m),3)
            assert sum(p(k)*abs(h(k)) for k in ks)<=W(n)*W(m)/3
            assert W(n+m)<=W(n)+W(m)
            cnt["exact_fusion_rows"]+=1
            for tau in (1.e-6,1.e-4,.001,.01,.1,1.,8.):
                y=1-exp(-tau*C(n))-exp(-tau*C(m))
                v=sum(float(p(k))*abs(y+exp(-tau*C(k))) for k in ks)
                assert v<=float(W(n)*W(m))*tau/3+1.e-13
                cnt['fixed_heat_time_fusion_rows']+=1


def rates(cnt):
    for b in [2.,3.,4.,6.,8.,16.,40.,128.,250.,640.]:
        j=np.arange(51)
        c=j*(j+2)
        A=(j+1)+b*ive(j+2,b)/ive(j+1,b)
        alpha=b/(sqrt(b*b+4)+sqrt(b*b+1))
        a=b*(A-A[0])
        assert np.all(a>=alpha*(2*c/(j+1))-1.e-8)
        assert np.all(a<=c*(.5+1/b)+1.e-8)
        assert -1.e-7<=8*a[1]-3*a[2]<=96/b**2+1.e-7
        # Check the derivative with respect to the inverse coefficient.
        logs=lambda t: np.log(ive(j+1,1/t)/ive(1,1/t))
        t=1/b
        h=.00001*t
        deriv=(logs(t+h)-logs(t-h))/(2*h)
        assert np.allclose(-a,deriv,rtol=2e-6,atol=2e-6)
        cnt["inverse_coefficient_derivatives"]+=len(a)
        for n in range(1,26):
            for m in range(1,26):
                ks=np.arange(abs(n-m),n+m+1,2)
                p=(ks+1)/((n+1)*(m+1))
                assert p@abs(a[n]+a[m]-a[ks])<=(.5+1/b)*float(W(n)*W(m))/3+1.e-8
                cnt['bessel_fusion_diagnostics']+=1


def isolated_square(cnt):
    # Class functions of a single square holonomy. This has four links
    # and only one potential term, unlike the spatial torus in the proof.
    j=np.arange(36)
    theta=np.arange(1,len(j)+1)*np.pi/(len(j)+1)
    O=np.sqrt(2/(len(j)+1))*np.sin(np.outer(theta,j+1))
    assert np.allclose(O@O.T,np.eye(len(j)))
    for b,d,u,gap in ROWS:
        s=d/b
        m=np.exp(s*np.cos(theta)/2)
        kinetic=lambda b: (ive(j+1,b)/ive(1,b))**4
        T=(m[:,None]*O*kinetic(b))@O.T*m[None,:]
        w,v=np.linalg.eigh(T)
        assert b*log(w[-1]/w[-2])>=gap
        z=m*v[:,-1]/O[:,0]
        z*=np.sign(z[0])
        assert z.min()>0
        f=O.T@(z*O[:,0])
        for rel in (.1,.5,1.):
            bb=b/rel
            r=(O@(kinetic(bb)*f))/O[:,0]
            assert r.min()>0
            if rel==1:
                assert np.max(abs(np.log(z)-s*np.cos(theta)-np.log(r)+log(w[-1])))<1.e-10
            # Off-diagonal heat clock on the four independent links.
            A=(j+1)+bb*ive(j+2,bb)/ive(j+1,bb)
            rate=4*bb*(A-A[0])
            y=-(O@(rate*kinetic(bb)*f))/(O[:,0]*r)
            g=lambda t: np.log((O@(kinetic(1/t)*f))/O[:,0])
            h=1.e-6/b
            assert np.max(abs((g(1/bb+h)-g(1/bb-h))/(2*h)-y))<3e-5
            cnt['isolated_square_log_derivatives']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    src=(OUT.parents[1]/"UnifiedTheory/Audit/WilsonClockFlowBounds.lean").read_text()
    cert=[list(map(int,a.split())) for a in
          re.findall(r": clockCertificate ([0-9 ]+) :=",src)]
    assert len(cert)==len(ROWS)==16
    for row,lean in zip(ROWS,cert):
        test_row(row,lean)
        cnt['rational_rate_certificates']+=1
    casimir(cnt)
    rates(cnt)
    isolated_square(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact scalar rate checks and finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

