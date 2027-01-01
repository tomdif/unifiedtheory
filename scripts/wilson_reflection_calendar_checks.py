"""Exact geometry checks and asymptotic exponent budgets."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_reflection_calendar_checks.json"


def dist(x,y,L):
    return min((x-y)%L,(y-x)%L)


def calendar(cnt):
    for i in range(101):
        d=Q(i,7)
        a=64*(d+1)
        assert d+10<a/2 and d+14<a
        assert 4+1+d-(d+6)==-1
        eps=Q(1,1024)/a
        assert (1+eps)**128<1+Q(1,4)/a
        assert a*(1+eps)**128<a+Q(1,4)<a+1
        assert a+1+d==65*(d+1)
        k=10**7//eps+1
        theta=eps/300
        assert 8*theta+Q(620,k)<eps/2
        cnt["rational_exponent_choices"]+=1
    for v in range(129):
        assert Q(1,2)+v*Q(5,10000)<Q(60,100)
        cnt["erosion_bounds"]+=1


def geometry(cnt):
    # Coordinates in half physical units. Verify both walls including the wrap.
    for r,B,w in product((64,80,96,144),(32,64),(1,3,6)):
        S=r*B
        anchors=[y for y in range(0,S,r//8)
                 if min(dist(y,x,S) for x in (0,S//2))<=r*w+r//8]
        groups=[[y for y in anchors if (8*y//r)%8==i] for i in range(8)]
        for g in groups:
            assert all(dist(x,y,S)>=r for x,y in product(g,g) if x!=y)
            for y in g:
                assert y%(r//8)==0
                assert r//8+2<r//4
                for parity in (0,1):
                    chosen=[z for z in range(y-r//8,y+r//8+1) if z%2==parity]
                    assert all(dist(x,z,r)>=2 for x,z in product(chosen,chosen) if x!=z)
                    cnt["periodic_parity_groups"]+=1

        for x in range(2*S):
            towall=min(dist(x,y,2*S) for y in (0,S))
            if towall>2*r*w+6:
                assert Q(towall,2)-Q(64,2000)>r*w+2
                cnt["bulk_kept"]+=1
                continue
            z=(x+1)//2%S
            assert dist(x,2*z,2*S)<=1
            assert min(dist(z,y,S) for y in anchors)<=r//8
            cnt["strip_covered"]+=1
        assert len(anchors)<=32*w+6
        cnt["wrapped_calendars"]+=1

    for n in (2,3,5,7,17,50,200):
        for den in (2,5,13,37,101):
            t=Q(1,den)
            U=Q(n+2)
            target=-Q(n)
            right=U-Q(1,2)
            inside=(1-t)*target+t*right
            assert (inside-t*U)/(1-t)<=target
            cnt["convex_recovery"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    calendar(cnt)
    geometry(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite arithmetic checks for margins, colors and exponent choices"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

