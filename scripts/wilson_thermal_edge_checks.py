"""Diagnostics for thermal comparison, finite multiplicities and spectral filters."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from math import comb, prod
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_thermal_edge_checks.json"


def linear_filters(cnt):
    # Exact power coefficient budgets and endpoint gains at rational x.
    for s in (Q(1), Q(7,6), Q(5,3), Q(5,2)):
        bound = 7 if s==1 else 15
        r0,r = [Q(1)],[-Q(1),2*s]
        for d in range(1,85):
            assert sum(map(abs,r)) <= bound**d
            edge = sum(r)
            assert edge>=1
            for x in (Q(1,2)/s, Q(1)/s, Q(1,6)/s, Q(3,7)/s):
                assert abs(sum(z*x**i for i,z in enumerate(r)))<=1
                cnt["chebyshev_exact"] += 1
            r1 = [-2*a- (r0[j] if j<len(r0) else 0) for j,a in enumerate(r)]+[Q(0)]
            for j,v in enumerate(r):
                r1[j+1]+=4*s*v
            r0,r = r,r1


def discrete_pressure(cnt):
    # A symmetric table realized by independent copies of a two-level chain
    # along all parallel lines, with independent variables for the four axes.
    # D(L)=product_i (1+q^Li)^(V/Li). At time t the excited multiplicities
    # are binomial. log convolution must exactly eliminate powers of volume.
    for n in (1, 3, 8, 24, 216, 3375, 262144):
        cap = 20
        def mul(a,b):
            return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(cap+1)]
        nu=[0]+[comb(n,k) for k in range(1,cap+1)]
        res=[Q(0)]*(cap+1)
        v = nu[:]
        for r in range(1,cap+1):
            res=[a+Q((-1)**(r-1)*b,n*r) for a,b in zip(res,v)]
            v=mul(v,nu)
        for j in range(1,cap+1):
            assert res[j]==Q((-1)**(j-1),j)
            cnt["binomial_connected_terms"] += 1
    ctx.prec=256
    q=arb(2)**(-24)
    for t in (1,2,4,8,16,32,64,128,256,512):
        y=(2*t)**3*(q**t).log1p()
        assert y.expm1() < arb(-12*t).exp()
        cnt["dyadic_seed_examples"]+=1

    def Zlog(n,m):
        return sum((prod(n)//x)*(m**x).log1p() for x in n)
    # Compare both readings including shifts of the Perron value.
    for q in (arb(2)**(-24), arb(1)/2, arb(7)/10):
        for t in (2,3,4,6):
            for n in (3,5,8):
                x = (n,n+1,n); y = (2*n,n+1,n)
                F1=Zlog((t,*x),q)
                F2=Zlog((t,*y),q)
                a=F1/prod(x)-F2/prod(y)
                b=(n+1)*n*t*((q**n).log1p()/prod(x)-(q**(2*n)).log1p()/prod(y))
                assert a.overlaps(b) and a>0
                cnt["vacuum_volume_cancellation"]+=1


def gaussian(cnt):
    # Nearest-neighbor massive scalar with transfer modes cosh e=cosh m + sum(1-cos p).
    # Check rotation cancellation and both edges of the first band.
    m = 1.5
    def modes(x):
        k = [1-np.cos(2*np.pi*np.arange(n)/n) for n in x]
        e = np.arccosh(np.cosh(m)+k[0][:,None,None]+k[1][None,:,None]+k[2][None,None,:])
        return e.ravel()
    def raw_log(s,x):
        e=modes(x)
        return -np.sum((s/2)*e+np.log1p(-np.exp(-s*e)))
    for n in range(4,10):
        for t in range(3,10):
            lengths=(t,n,n+1,n-1)
            a=[raw_log(lengths[i],lengths[:i]+lengths[i+1:]) for i in range(4)]
            assert np.ptp(a) < 1e-10
            cnt["gaussian_rotations"]+=1
    # Work at h = 16 ticks per unit. Elementary mode-count upper bound
    # tests the first of the Gaussian hypotheses.
    for s in (1,2,4,8,16):
        y=-(32*s)**3*np.log1p(-np.exp(-24*s))
        assert np.expm1(y) < np.exp(-12*s)
        cnt["gaussian_seed_examples"]+=1
    for n in (4,8,16,32,64):
        e=modes((n,)*3)
        assert abs(min(e)-m) < 1e-12
        first=(np.partition(e,1)[1]-m)*n*n
        assert 6 < first < 10
        # One antiperiodic direction has a genuine inverse-square edge shift.
        odd=(np.arccosh(np.cosh(m)+1-np.cos(np.pi/n))-m)*n*n
        assert 2 < odd < 3
        cnt["gaussian_edge_motion"]+=1

def angular(cnt):
    # Convolution via exact Fourier coefficients of the power of a Fejer kernel,
    # then evaluate on a fine grid. k>12 lets each interval fit on the circle.
    for k in (24,32,48,72):
        for p in (2,3,4,6):
            w=4*np.pi/k
            single=np.r_[np.arange(1,k),np.arange(k,0,-1)]/k**2
            poly=np.array([1.])
            for _ in range(p):
                poly=np.convolve(poly,single)
            D=(k-1)*p
            assert abs(sum(poly)-1)<1e-12 and poly[D] >= 1/(2*np.pi*k*p)
            pos=np.arange(1,D+1)
            co=np.r_[2*w/np.pi,2*poly[D+1:]/poly[D]*np.sin(2*w*pos)/(np.pi*pos)]
            ang=np.linspace(0,np.pi,1201)
            f=np.polynomial.chebyshev.chebval(np.cos(ang),co)
            tail=2*np.pi*k*p*4.**(-2*p)
            assert min(f)>-1e-10 and max(f)<1+1e-10
            assert min(f[ang<=w])>=1-tail-1e-10
            assert max(f[ang>=3*w])<=tail+1e-10
            cnt["angular_windows"] += 1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    linear_filters(cnt)
    discrete_pressure(cnt)
    gaussian(cnt)
    angular(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite models and polynomial identities, no verification of a Wilson trajectory"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

