"""Check the clock extrapolation, folded kernel signs and the large-distance iteration."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from itertools import product
import math
import random

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_bulk_neutral_checks.json"

def dd(f,nodes):
    w=[f(t) for t in nodes]
    for k in range(1,len(nodes)):
        w=[(w[j+1]-w[j])/(nodes[j+k]-nodes[j]) for j in range(len(w)-1)]
    return w[0]


def poly(f,x,ts):
    return sum(f(t)*math.prod((x-s)/(t-s) for s in ts if s!=t) for t in ts)


def clock_checks(cnt):
    rng=random.Random(18953)
    for scale in (3,11,83,1024):
        a=F(1,scale)
        ts=[i*a*a for i in range(1,5)]
        for j in range(8):
            r=[F(0),F(1),F(1,2),1-a**4,F(1,10**7)][j] if j<5 else F(rng.randrange(0,111),111)
            for mark in (0,1,-1):
                def f(t):
                    den=(1-r)**2+r*t
                    if not mark:
                        return (1-r**2)/den
                    return F(10)+mark*(2*(1-r)-t)/den
                for x in (ts[0]/2,ts[0]/100,ts[0]**4):
                    h=x/10
                    val=dd(f, [x]+ts[:3])
                    control=dd(f,ts)
                    assert abs(val)*x<=ts[-1]*abs(control)
                    err=f(x)-poly(f,x,ts[:3])
                    assert err==val*math.prod(x-t for t in ts[:3])
                    assert (mark or 1)*err>=0
                    assert (mark or 1)*(f(h)-poly(f,h,[x]+ts[1:3]))>=0
                    cnt['clock_kernel_sign_and_ratio']+=1
            # Cubic even transform. Directly check D = a^{-2} t^3 + ...
            D=lambda t: (5+t+7*t*t+t**3/a**2)
            assert dd(D,ts)==1/a**2
            assert abs(D(x)-poly(D,x,ts[:3]))<=6*a**4
            cnt['even_cubic_errors']+=1

def fold_and_shells(cnt):
    # A positive scalar covariance on a 2D torus restricted to the
    # index-two diagonal sublattice. Pull back by (u,v) -> (u+v,u-v).
    rng=np.random.default_rng(365)
    for l in (6,8,12,16):
        density=rng.uniform(size=(l,l))
        cov=np.fft.ifftn(density)
        u,v=np.indices((l,l))
        sub=cov[(u+v)%l,(u-v)%l]
        folded=np.fft.fftn(sub)
        for i,j in product(range(l),repeat=2):
            if (i+j)%2:
                assert abs(folded[i,j])<1e-13
            else:
                x=(i+j)//2
                y=(i-j)//2
                expected=(density[x%l,y%l]+density[(x+l//2)%l,(y+l//2)%l])/2
                assert abs(folded[i,j]/2-expected)<1e-13
                cnt['diagonal_fold_preimages']+=1
    for k in (2,4):
        for c in (2,5,10):
            lump=F(1,3*c**k)
            b=F(1)
            for level in range(1,20):
                b=F(1,c**(level*k))+lump*b
                assert b*c**(level*k)<=F(3,2)
                cnt['recursive_oscillation_bounds']+=1
    # Test the phase and large-separation direction selection on the
    # exceptional characters too.
    for p in product((0,np.pi,1.e-8,1.5),repeat=4):
        phase=abs(np.exp(1j*np.asarray(p))-1)
        q=max(phase)
        if q==0:
            continue
        for x in product((-2,0,1),repeat=4):
            if max(map(abs,x))==0:
                continue
            i=np.argmax(np.abs(x))
            if phase[i]>=q/2:
                continue
            j=np.argmax(phase)
            sign=1 if abs(x[i]+x[j])>=abs(x[i]-x[j]) else -1
            assert abs(x[i]+sign*x[j])>=max(map(abs,x))
            assert abs(np.exp(1j*(p[i]+sign*p[j]))-1)>=q/2-1e-15
            cnt['small_phase_diagonal_choices']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    clock_checks(cnt)
    fold_and_shells(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact rational extrapolation and recursive bounds, discrete Fourier and phase tests only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

