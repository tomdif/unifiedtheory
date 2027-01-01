"""Enclose the Wilson lowest-mode block cost and the uniform overlap bound."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from math import factorial
from itertools import combinations_with_replacement
from wilson_conditional_rate_tests import pi_bounds

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_sine_block_checks.json"


GRID=10**15
P=40


def bracket(x,y):
    assert 0<x<=y
    return (x*GRID).__floor__(),(y*GRID).__ceil__()


def sin_bounds(x):
    p,q=pi_bounds()
    assert 0<x*p<x*q<1
    def sn(t,n):
        return sum((-1)**i*t**(2*i+1)/factorial(2*i+1) for i in range(n))
    return sn(x*p,8),sn(x*q,9)


def cos_bounds(x):
    p,q=pi_bounds()
    assert 0<x*p<x*q<1
    def cn(t,n):
        return sum((-1)**i*t**(2*i)/factorial(2*i) for i in range(n))
    return cn(x*q,8),cn(x*p,9)


def compute(n,c,cnt):
    d=n-1+c
    rho=c/d
    pi0,pi1=pi_bounds()
    a,b=sin_bounds((c-1)/d)
    e,f=sin_bounds(1/d)
    z0,z1=a/f,b/e
    c0,c1=cos_bounds(rho)
    t0,t1=sin_bounds(rho)
    jl=n*rho+z0*t0/pi1
    ju=n*rho+z1*t1/pi0
    assert 1<jl<=ju<2
    lo,hi=[0],[0]
    parity={1:((1+c0)*(n+z0),(1+c1)*(n+z1)),
            0:((1-c1)*(n-z1),(1-c0)*(n-z0))}
    for k in range(1,P+1):
        a=4*rho*k*k/(k*k-rho*rho)**2
        b0,b1=parity[k%2]
        u,v=bracket(a*b0/pi1**2,a*b1/pi0**2)
        assert 0<u<=v and v-u<100000
        lo.append(u)
        hi.append(v)
        cnt["frequency intervals"]+=1
    assert Q(sum(hi),GRID)<jl
    # All positive. Sum integer bounds on the same grid cubed.
    lb,ub=0,0
    for p,q,r in combinations_with_replacement(range(1,P+1),3):
        mul=3*[0,1,3,6][len({p,q,r})]
        den=p*p+q*q+r*r
        lb+=mul*lo[p]*lo[q]*lo[r]//den
        ub+=(mul*hi[p]*hi[q]*hi[r]+den-1)//den
        cnt["symmetric triples"]+=1
    mult=n*rho**3
    l=mult*Q(lb,GRID**3)
    h=mult*Q(ub,GRID**3)
    tail=mult*3*(ju**3-Q(sum(lo),GRID)**3)/((P+1)**2+2)
    assert 0<l<h and h-l<Q(1,10**8) and tail>0
    # Check independent direct numerical integrals at several frequencies.
    xs,ws=np.polynomial.legendre.leggauss(80)
    xs=(xs+1)/2
    originals=np.array([np.sin(np.pi*(float(j/d)+float(rho)*xs)) for j in range(n)])
    for k in (1,2,3,4,7,15,27,40):
        y=np.sqrt(float(rho))*originals@(ws*np.sin(np.pi*k*xs))
        s=float(y@y)
        assert lo[k]/GRID-1e-13<=s<=hi[k]/GRID+1e-13
        cnt["numerical overlap diagnostics"]+=1
    return l,h+tail


def endpoints(l,h):
    return {"lower":str(Q((10**9*l).__floor__(),10**9)),
            "upper":str(Q((10**9*h).__ceil__(),10**9))}


def check(cnt):
    tab=json.loads((OUT.parent/"wilson_cube_threshold_checks.json").read_text())
    assert sorted(map(int,tab))==[6,8,10,12,16,20,24,32,48,64]
    assert pi_bounds()[0]>Q(314,100)
    rows={}
    for sn,row in tab.items():
        n=int(sn)
        threshold=Q(row["critical"])
        upper=Q(4*n,(n+1)**3)*(8+(1+Q(200,314))**3)
        assert upper<threshold
        if n==6:
            assert upper<Q(867,1000)<Q(870,1000)<threshold
        a,b=compute(n,Q(3,2),cnt)
        e,f=compute(n,Q(2),cnt)
        assert 0<a<b<e<f<upper
        if n==32:
            assert Q(6332,10**6)<a and b<Q(6334,10**6)
            assert Q(33951,10**6)<e and f<Q(33955,10**6)
        cnt["all-width comparisons"]+=1
        rows[sn]={"c=1.5":endpoints(a,b),"c=2":endpoints(e,f),
                  "uniform bound using pi>3.14":str(upper)}
    return rows


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rows=check(cnt)
    s=json.dumps({"counts":cnt,"rows":rows,"cutoff":P, "scope":"rational series bounds and comparison thresholds, quadrature for diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(cnt,rows["32"])


if __name__=="__main__":
    main()

