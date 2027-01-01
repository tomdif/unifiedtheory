"""Rational profile and wave propagation controls. No Wilson rate is assumed."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import factorial, prod

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_wave_cone_checks.json"

def integrals(cnt):
    def atan_partial(n,k):
        return sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(k))
    # Machin: tan(4 arctan(1/5)) = 120/119, subtraction gives 1.
    u=Q(1,5)
    v=2*u/(1-u**2)
    w=2*v/(1-v**2)
    assert w==Q(120,119)
    assert (w-Q(1,239))/(1+w/239)==1
    pi_hi=Q(355,113)
    assert 16*atan_partial(5,7)-4*atan_partial(239,4)<pi_hi
    terms=Counter()
    s=Q(0)
    t=Q(0)
    for idx in combinations_with_replacement(range(1,32,2),4):
        m=24//prod(factorial(n) for n in Counter(idx).values())
        q=sum(i*i for i in idx)
        terms[q]+=m
        piece=Q(m,q*prod(idx)**2)
        s+=piece
        t+=piece/q
        cnt["sorted_sine_patterns"]+=1
    cnt["sine_modes"]=sum(terms.values())
    assert cnt["sine_modes"]==16**4
    integral=4096*s/pi_hi**10
    square=4096*t/pi_hi**12
    critical=1/(8*integral)
    gain=integral**2/square
    assert critical<Q(94426,10000)
    assert gain*(10-critical)>Q(33352,100000)>Q(1,3)
    assert gain*(Q(9443,1000)-critical)>Q(2,10000)

    # Integrate 2t(1-t)(1+4t(1-t)) and the two squares.
    f=[0,2,6,-16,8]
    grad=[i*f[i] for i in range(1,len(f))]
    def integral_sq(poly):
        return sum(Q(x*y,i+j+1) for i,x in enumerate(poly) for j,y in enumerate(poly))
    a=sum(Q(x,i+1) for i,x in enumerate(f))
    b=integral_sq(f)
    c=integral_sq(grad)
    assert (a,b,c)==(Q(3,5),Q(146,315),Q(164,35))
    threshold=c*b**3/(2*a**4)
    assert threshold==Q(255195152,141776649)
    assert (2-threshold)*a**4/b**4>Q(56,100)
    assert (Q(9,5)-threshold)*a**4/b**4>Q(5,10**5)
    cnt["profile_rows"]+=4


def geometry(cnt):
    eye=np.eye(4,dtype=int)
    for i in range(4):
        e=eye[i]
        mids=[]
        for j in range(4):
            if i==j:
                continue
            n=eye[j]
            for sign in (-1,1):
                # Doubled midpoint displacements to the three other edges.
                mids.extend((2*sign*n,sign*n-e,sign*n+e))
        assert len(mids)==len(set(map(tuple,mids)))==18
        assert sum(int(a[0])**2 for a in mids)==12
        assert sum(int(a@a) for a in mids)==48
        cnt["cofacial_neighbors"]+=len(mids)
    for L in range(4,22):
        for i in range(4):
            lengths=[L-1]*4
            lengths[i]+=1
            assert prod(lengths)==L*(L-1)**3
            cnt["patch_incidence_forms"]+=1

def wave(cnt):
    # Periodic line with massive tridiagonal Gram of normalized update vectors.
    # In the dual basis only one update can see each of the two probe vectors.
    for d in (8,16,32,64,128,256):
        N=32*d
        p=2*np.pi*np.arange(N)/N
        for m in (.5,1.,2.):
            norm=2+(m/d)**2
            lam=((m/d)**2+4*np.sin(p/2)**2)/norm
            x=d*d*lam
            for dist in (1,2,4):
                coeff=(np.cos(p*(dist*d))/lam)/np.sum(1/lam)
                total=coeff.sum()
                assert abs(coeff).sum()<1+1e-12
                # At finite d the heat bound uses two adjacent projections.
                for time in (0.05,.25,1.,2.):
                    theta=np.log1p(dist/(2*d*time))
                    exponent=-theta*d*dist+np.expm1(theta)**2*time*d*d
                    pairing=coeff@(-np.expm1(-time*x))
                    assert abs(pairing)<=4*np.exp(exponent)+1e-12
                    cnt["finite_heat_comparisons"]+=1
                # Check convergence in a strict subinterval of the limiting cone.
                if d>=64:
                    shift=min(x)
                    for u in (dist/4,dist/2,dist*.8):
                        cosine=coeff@np.cos(u*np.sqrt(x))
                        shifted=coeff@np.cos(u*np.sqrt(x-shift))
                        assert abs(cosine-total)<1e-10
                        assert abs(shifted-total*np.cosh(u*np.sqrt(shift)))<1e-10
                        cnt["cosine_pairs"]+=1
                    assert abs(total)*np.cosh(dist*np.sqrt(shift))<1
                    cnt["line_bounds"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    integrals(cnt)
    geometry(cnt)
    wave(cnt)
    s=json.dumps({"counts":cnt, "scope":"rational profile checks and finite matrix controls, no Wilson rate certified"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

