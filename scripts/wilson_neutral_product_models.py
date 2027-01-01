"""Check exterior powers, product bounds, paired spectra and the reciprocal analytic disc."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from math import log, exp, sqrt, prod, comb, factorial
from itertools import combinations
from fractions import Fraction as F
from wilson_half_shift_models import modes, top, logexc

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_neutral_product_models.json"


def newton(cnt):
    for m in range(1,15):
        values=[(-1)**j*F((j*j+3)%9,8) for j in range(m)]
        e=[F(1)]
        for k in range(1,9):
            e.append(sum((-1)**(i+1)*e[k-i]*sum(x**i for x in values)
                         for i in range(1,k+1))/k)
            assert e[k]==sum(prod(z) for z in combinations(values,k))
            cnt["exact exterior sums"]+=1
    # Absolute coefficients from replacing the signs and all powers by one.
    e=[F(1)]
    for k in range(1,81):
        e.append(sum(e)/k)
        assert e[k]==1
        cnt["Newton absolute coefficients"]+=1


def negative_pairs(cnt):
    rng=np.random.default_rng(804717)
    for _ in range(5000):
        m=int(rng.integers(1,16))
        u=np.sort(-rng.exponential(16,2*m))[::-1]
        b=log(rng.uniform(1,20))
        d=rng.uniform(.3,1)
        # Put the full prefactor on the first element. Subtract a ground
        # contribution, then average adjacent blocks in log coordinates.
        z=d*u+(1-d)*b
        z[0]+=rng.uniform(0,(1-d)*b)
        t=np.repeat((z[::2]+z[1::2])/2,2)
        t-=rng.uniform(0,5,m).repeat(2)
        t=t[np.argsort(-t)]
        assert np.all(t.cumsum()<=z.cumsum()+1.e-10)
        assert np.exp(t/2).sum()<=2*exp(.75*(1-d)*b)*np.exp(
                (u[::2]+u[1::2])*d/4).sum()+1.e-10
        cnt["paired prefix comparisons"]+=1
        a=.34
        D=11/17
        vals=rng.dirichlet(np.ones(2*m)*rng.uniform(.001,4))
        if np.isnan(vals).any():
            vals=np.ones(2*m)/(2*m)
        vals*=a*a
        s=(vals**3).sum()+2*12**(.75*(1-D))*(
                   (vals[::2]*vals[1::2])**(9*D/4)).sum()
        assert s<=a**6+1.e-12
        cnt["shared moment comparisons"]+=1


def disc(cnt):
    # Check both arcs and integrate their costs independently by quadrature.
    from scipy.integrate import quad
    for p,t in [(1/18,2/3),(.21,.85),(.1,.34),(.08,.98)]:
        d=(t-p)/(1-p)
        a=sqrt(1-d*d)
        for y in np.geomspace(.0001,10000,201):
            w=1j*y
            P=np.sqrt(a*a+d*d*w*w+0j)
            Q=np.sqrt(d*d+a*a/(w*w)+0j)
            for k in [2.,50.,8192.]:
                g=lambda z:(k+1)*z/(k+z)
                q=16*(.25+.75*g(P))
                r=p+(t-p)/(.01+.99*g(Q))
                assert q.real>=4-1.e-11 and r.real>p
                if y>a/d:
                    assert abs(r.imag)<1.e-11
                else:
                    assert abs(q.imag)<1.e-11
                cnt["reciprocal boundary points"]+=1
        # y=(a/d)sin u on the complementary arc
        f=lambda u:2/np.pi*(a*a/d)*np.cos(u)**2/(1+(a*np.sin(u)/d)**2)
        x,e=quad(f,0,np.pi/2,epsabs=1.e-13,epsrel=1.e-13)
        assert abs(x-(1-d))<5.e-12 and e<5.e-12
        cnt["complement integrals"]+=1

def shifted(cnt):
    # Check the shorter clock equality using two spectral lists for a free
    # lattice scalar. These finite tori are only a test of the rotation.
    for n in [6,12,18]:
        for m in [.15,.4,.8,1.6]:
            for sp in [(4,5),(5,6),(7,9)]:
                c=(n,)+sp
                e=top(m,c)
                for r in [2*n//3,4*n//3]:
                    alt=(r,)+sp
                    v=top(m,alt)-r/n*e
                    assert v*(n-r)>-1.e-10
                    left=logexc(m,n//2,alt,1)+n/2*v
                    right=logexc(m,r//2,c,1)
                    assert abs(left-right)<3.e-9
                    cnt["scalar shifted clock identities"]+=1


def tails(cnt):
    rng=np.random.default_rng(412907)
    for _ in range(4000):
        # Force an extremal tail on some tests. Retain the three leading
        # weights after deleting the unit vacuum.
        h=rng.uniform(.0000001,.04)
        y=np.array([1.,1.,1.-h])
        z=rng.dirichlet(np.ones(int(rng.integers(1,50))))*h
        v=np.r_[y,z]
        E=(v**(2/3)).sum()-3
        assert E>=max(h/3,h**(2/3)-h+(1-h)*h/3)-1.e-13
        assert (z**(2/3)).sum()<=E+(2/3)*h/(1-h)**(1/3)+1.e-13
        cnt["transverse tail comparisons"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    newton(cnt)
    negative_pairs(cnt)
    disc(cnt)
    shifted(cnt)
    tails(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite and numerical tests only, no analytic-continuation or Wilson-input certificate"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

