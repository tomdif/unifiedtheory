"""Finite tests of the product insertion, exponent margins and spectral deductions."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from math import factorial
from wilson_joint_flow_checks import (
    F, add, scale, mul, slot, heat, one, evaluate, analytic, order
)

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_polynomial_window_checks.json"

def product_insertion(cnt):
    # Three separated variables with an even insertion and local odd pair each.
    z=[slot(-1-i) for i in range(3)]
    V=add(*(order(add(mul(x,x,x),mul(slot(2*i+1),x,slot(2*i)))) for i,x in enumerate(z)))
    marks=[add(mul(x,x),scale(one,-1),order(mul(x,x,x),1)) for x in z]
    den=analytic(scale(V,-1),"exp")
    A={}
    B={}
    for i in range(3):
        A[-1-i,-1-i]=F(1,3)
        A[2*i,2*i+1]=F(2,5)
        A[2*i+1,2*i]=F(-2,5)
    for i,j in product(range(3),repeat=2):
        B[-1-i,-1-j]=F(2,3) if i==j else F(1,6)
        B[2*i,2*j+1]=F(1,5)+F(int(i==j),3)
        B[2*j+1,2*i]=-B[2*i,2*j+1]
    C={k:A.get(k,0)+v for k,v in B.items()}
    da=heat(den,A)
    dc=heat(den,C)
    ai=analytic(add(da,scale(one,-1)),"inv")
    ci=analytic(add(dc,scale(one,-1)),"inv")
    for k in (2,3):
        xy=mul(*marks[:k])
        independent=mul(*(mul(heat(mul(h,den),A),ai) for h in marks[:k]))
        assert independent==mul(heat(mul(xy,den),A),ai)
        cnt["exact_product_before_contact"]+=1
        after=mul(heat(mul(independent,da),B),ci)
        assert after==mul(heat(mul(xy,den),C),ci)
        cnt["exact_propagated_products"]+=1
        const=evaluate(after)
        assert all(q[0]%2==0 for q in const)
        assert const[0,(0,0,0),0]==(2 if k==2 else 8)*F(1,6)**k
        assert after!=mul(*(mul(heat(mul(h,den),C),ci) for h in marks[:k]))
        cnt["broken_product_after_contact"]+=1

def margins(cnt):
    for k,K,J in product(range(2,28),range(1,14),range(12)):
        d=(8*k+20)*(K+J+3)
        n=4*d+12
        w=F(1,100*(k+1))
        assert (1-4*w)*n-2*k*w-3*(K+J+2)>d
        assert (1-w)*(n+1)-2*k*w>d
        assert d>4*k*K+2*J+2
        assert 1-(2*k+1)*w>0
        cnt["product_margins"]+=1
    for n in range(2,55):
        vals=[F(i,n) for i in range(1,n)]
        q=vals[-1]
        for j in (1,3,8):
            assert sum(v**(2*j) for v in vals)<=q**j*sum(v**j for v in vals)
            cnt["positive_time_bounds"]+=1
    integ=F(1,3)-F(2,5)+F(1,7)
    assert integ==F(8,105)
    assert 4*F(3,512)*integ*factorial(7)==9
    cnt["mass_profile_constants"]+=2

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    product_insertion(cnt)
    margins(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact examples for separated insertions, scalar exponent inequalities and positive kernels."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

