"""Check the field degree induction, inversion subtractions and wave test."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from math import sin,pi

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_power_induction_checks.json"

def degrees(cnt):
    # x,c,bar-c slots of an action vertex. Force output is one removed slot.
    def verts(n):
        for k in range((n+2)%2,n+3,2):
            for c in range(k//2+1):
                yield k-2*c,c,c
    def linked(a,b):
        for i,j in ((0,0),(1,2),(2,1)):
            if a[i] and b[j]:
                v=tuple(a[t]+b[t]-(t==i)-(t==j) for t in range(3))
                assert min(v)>=0
                yield v
    for n in range(13):
        for i in range(n+1):
            for a,b in product(verts(i),verts(n-i)):
                for v in linked(a,b):
                    assert v in set(verts(n))
                    cnt["vertex_joins"]+=1
        for v in verts(n):
            k=sum(v)
            assert v[1]==v[2]
            if k==1:
                assert v==(1,0,0)  # No invariant color vector.
                cnt["color_forbidden_terms"]+=1
                continue
            for i in range(3):
                if v[i]==0:
                    continue
                out_sign=(-1)**(i==0)
                in_sign=(-1)**(v[0]-(i==0))
                if k==3:
                    assert out_sign!=in_sign
                    cnt["quadratic_force_inversion"]+=1
                if k==2:
                    assert out_sign==in_sign
                    if i==0:
                        assert v==(2,0,0)
                        cnt["gauge_identity_required"]+=1
                    else:
                        assert v==(0,1,1)
                        cnt["antighost_shift_required"]+=1
                assert k>=2 and k-1+max(0,4-k)>=3
            if k==2:
                assert (-1)**v[0]==1
                cnt["single_slope_cancellations"]+=1
            if k==3:
                assert (-1)**v[0]==-1
                cnt["price_inversion"]+=1


def wave(cnt):
    for r in (1,1.25,2,3,5,7,9.25,13,20,23.5,51,80,190,233,512):
        n=int(96*r)+1
        k=int(.73*n/(2*pi*r))
        p=2*pi*k/n
        assert .5<=p*r<=1
        w=np.cos(p*np.arange(n))/r
        x=r*(np.roll(w,-1)-w)
        assert abs((x@x)/n-2*sin(p/2)**2)<2e-13/r**2
        assert (x@x)/n>.08/r**2
        for j in range(3):
            assert np.max(abs(x))<=1.001/r**(1+j)
            x=np.roll(x,-1)-x
        cnt["gradient_wave_lengths"]+=1

def centered(cnt):
    # An inversion-invariant stencil on shifted link or site centers.
    from fractions import Fraction as F
    for off in (F(0),F(1,2)):
        for h in range(1,8):
            y=F(h)+off
            for k in (1,2,3):
                # A row with inversion parity (-1)^(total link count).
                for parity in (1,-1):
                    for slopes in product((0,1),repeat=k):
                        a=F(1)
                        t=F(1)
                        for j,q in enumerate(slopes):
                            z=y+j
                            a*=z**q
                            t*=(-z)**q
                        assert a+parity*t==a*(1+parity*(-1)**sum(slopes))
                        if (sum(slopes)%2==0)==(parity<0):
                            assert not a+parity*t
                            cnt["exact_centered_cancellations"]+=1

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    degrees(cnt)
    wave(cnt)
    centered(cnt)
    s=json.dumps({"counts":cnt, "scope":"Degree and signed-stencil checks plus finite longitudinal wave tests."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

