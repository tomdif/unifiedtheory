"""Exact earlier-time differentiation with arbitrary later odd and even factors."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from wilson_joint_flow_checks import (
    F, add, scale, mul, slot, order, lap, heat, cross, analytic, one, evaluate
)

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_joint_future_checks.json"

def blocks(times,indices):
    G={}
    def put(s,t,v):
        G[-s-1,-t-1]=v
        G[2*s,2*t+1]=v
        G[2*t+1,2*s]=-v
    for i,j in indices:
        put(i,j,times[max(i,j)])
    return G


def joint(cnt):
    a,x,y=[slot(i) for i in [-1,-2,-3]]
    c,b,u,v,w,z=[slot(i) for i in range(6)]
    V=add(order(add(mul(a,a,a),mul(b,a,c))),
          order(add(mul(a,a,a,a),scale(mul(b,a,a,c),-2)),2))
    density=analytic(scale(V,-1),"exp")
    marks=[x,u,v,mul(x,x),mul(x,u),mul(x,v),mul(u,v),mul(x,u,v),mul(x,x,v)]
    future=[one,y,mul(w,z),mul(y,y),mul(y,w),mul(y,z),w,z,mul(y,w,z)]
    for s,t in [(F(1,4),F(2,3)),(F(1,4),F(1,4)),(F(0),F(1,2))]:
        # The free smoothed fields have covariance 1-max. The derivative
        # at coinciding times here means the earlier-side extension.
        Q=blocks([1,1-s,1-t],product(range(3),repeat=2))
        def normal(h):
            return evaluate(heat(h,Q))
        Qprime=blocks([0,-1,0],[(1,1),(0,1),(1,0)])
        current=blocks([0,1,0],[(1,1)])
        mixed=blocks([0,1,0],[(0,1),(1,0)])
        for h,P in product(marks,future):
            dh=add(scale(lap(h,current),-1),cross(h,V,mixed))
            left=normal(lap(mul(h,P,density),Qprime))
            right=normal(mul(dh,P,density))
            assert left==right
            cnt["earlier_current_derivatives"]+=1
            if left:
                cnt["nonzero_identities"]+=1
                if h in (u,v,mul(x,u),mul(x,v),mul(x,x,v)):
                    cnt["odd_tests_with_nonzero_result"]+=1
            # Dropping the sign on the drift would fail for some tests.
            if normal(mul(cross(h,V,mixed),P,density)):
                cnt["sign_controls"]+=1
    assert cnt["odd_tests_with_nonzero_result"]>=10
    assert cnt["sign_controls"]>=20

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    joint(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact finite polynomial examples, graded drift signs and later-time tests only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

