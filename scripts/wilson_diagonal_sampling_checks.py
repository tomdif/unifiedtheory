"""Check the sampling geometry, a joint complex cycle and rare dyadic readings."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from random import Random
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_diagonal_sampling_checks.json"


def geometry(cnt):
    d={0,1,3,4,5,8}
    decomp={(a+b)%12:(a,b) for a in d for b in d}
    assert set(decomp)==set(range(12))
    assert not d & {(a+6)%12 for a in d}
    unit=12000
    spacing=unit//12
    width=unit//30
    pad=unit//1000
    def dist(x,y):
        return min((x-y)%unit,(y-x)%unit)
    # One full spatial cell, exactly in integer ticks.
    for x in range(unit):
        k=(2*x+spacing//2)//spacing
        e=2*x-k*spacing
        assert e%2==0 and abs(e)<=spacing//2
        a,b=decomp[k%12]
        t=unit//4+(a*spacing+e//2-x-unit//4)%unit
        assert unit//4<=t<5*unit//4
        assert dist(x+t,a*spacing)+unit//120+2<=width
        assert dist(x-t,b*spacing)+unit//120+2<=width
        cnt["covered_x_ticks"]+=1
    for m in [9,11,15,17,21]:
        n=m*unit
        for sign in (-1,1):
            moving={(sign*a+6)%12 for a in d}
            for delta in range(-pad,pad+1):
                c=[j*spacing + 2*delta*(j%12 in moving) for j in range(12*m)]
                gaps=[(c[(j+1)%len(c)]-x)%n-2*(width+pad)
                      for j,x in enumerate(c)]
                assert min(gaps)>2*n//(500*m)
                assert all(g%2==0 for g in gaps)
                h=(sum(gaps)+len(c)*2*(width+pad))//2
                assert h==n//2
                assert (n//2)%unit==unit//2
                assert n//(1000*m)*1000*m==n
                cnt["positive_diagonal_gaps"]+=len(c)
        # An even period multiplier makes the two sets coincide.
        assert (((m+1)*unit)//2)%unit==0
        cnt["even_m_failures"]+=1


def cycles(cnt):
    rng=np.random.default_rng(63258)
    for i in range(24):
        a=rng.uniform(.01,1,(3,3))
        k=a@a.T+np.eye(3)
        vals,U=np.linalg.eigh(k)
        vals/=vals[-1]
        def power(z): return (U*(vals**z))@U.T
        # A joint reading of the six boundary variables of three bands.
        raw=rng.normal(size=(3**6,5))+1j*rng.normal(size=(3**6,5))
        raw/=np.linalg.norm(raw,axis=1)[:,None]
        joint=(np.sum(raw.conj()*np.roll(raw,i+1,axis=0),axis=1)).reshape([3]*6)
        for x in (-.7,.1,.9):
            for y in (0.,.8,5.):
                z=x+1j*y
                exponents=[2,2.5+z,1,3,2,2.5-z]
                klist=[power(e) for e in exponents]
                orig=np.einsum("abcdef,ab,bc,cd,de,ef,fa->",joint,*klist,optimize=True)
                bound=np.prod([np.sqrt(sum(vals**(2*np.real(e)))) for e in exponents])
                absolute=np.trace(np.linalg.multi_dot([abs(p) for p in klist]))
                assert abs(orig)<=absolute+1e-10<=bound+2e-10
                cnt["floating_joint_cycles"]+=1


def bins(cnt):
    r=Random(914)
    for k in [0,2,9,21]:
        eps=Q(1,2**k)
        def norm(a,s):
            return 2*Q(2)**s*min(1,max(0,2*abs(a)/eps/Q(2)**s-1))
        for _ in range(350):
            a,b,h=[Q(r.randint(-9,9),r.randint(1,8))*2**r.randint(0,60)
                   for _ in range(3)]
            sset=set(range(-8,95))
            # Include independent rare-amplitude bins.
            for _ in range(3):
                sset.add(r.randint(-200,200))
            va=[norm(a,s) for s in sset]
            vb=[norm(b,s) for s in sset]
            assert sum(t*t for t in va)<=25*a*a/eps**2
            assert sum((u-v)**2 for u,v in zip(va,vb))<=16*(a-b)**2/eps**2
            f=[h/(2*Q(2)**s) if Q(2)**s<=abs(h)<2*Q(2)**s else 0 for s in sset]
            assert sum(w*w for w in f)<=1
            err=abs(a*(h-sum(u*w for u,w in zip(vb,f))))
            assert err<=abs(a-b)*abs(h)+eps*h*h
            cnt["exact_dyadic_pairs"]+=1
    # A unit state living on very rare events.  Small L1 alone
    # cannot force small L2, even with an exact prediction.
    for j in (3,10,30,100,1000):
        p=Q(1,4**j)
        g=2**j
        assert p*g*g==1 and p*g==Q(1,2**j)
        cnt["rare_negative_controls"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    geometry(cnt)
    cycles(cnt)
    bins(cnt)
    s=json.dumps({"counts":cnt, "scope":"integer heights and rational truncations, floating joint cycles, no continuum estimate"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

