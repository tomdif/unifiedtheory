"""Finite checks for matching chart lengths, volume factors and local reflected counts."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from math import ceil

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_chart_entropy_checks.json"


def schedule(cnt):
    xi=F(1,128)
    d=F(1,100000)
    assert 10*xi+18*d+xi/2<11*xi
    assert 23*xi/2+2*d<12*xi
    assert 23*xi/2-12*xi<0
    assert xi/4>5*d and 6*d<xi/4
    assert 3*100/xi<50000
    cnt["exponent_margins"]+=5
    for B in [2,3,5,15,60,128,400,1024]:
        for D in [4,9,17,32,127,600,3000,17023,2250001]:
            r=1
            while True:
                step=max(1,r//B)
                n=1+(D+step-1)//step
                assert n*r<=8*B*D
                if step>1:
                    assert B*step<=r
                assert n**4*r**4<=(8*B*D)**4
                cnt["scale_matched_net_volumes"]+=1
                if r>=D:
                    break
                r*=2
    for start in [8,9,33,40,100,137]:
        for period in [4001,8080,65537,1048585]:
            for D in [1,2,4,7]:
                # Mark lower corners of closed aligned subintervals of length D.
                marks=set(range(start-D+1))
                width=start
                copies=1
                while 8*width<period:
                    reflected={2*width-x-D for x in marks}
                    assert not marks&reflected
                    marks.update(reflected)
                    width*=2
                    copies*=2
                assert max(marks)+D<=width<=period/2
                assert len(marks)==copies*(start-D+1)
                assert period<=8*copies*start
                cnt["count_doubling_rectangles"]+=1

def geometry(cnt):
    for n in [4,9,24,57,98,110,1003,10000]:
        for step in [8,9,20,60,92,134,273]:
            if n<13*step:
                continue
            count=(n-1+step-1)//step+1
            local=(12*step+1)
            assert count*local<=17*n
            assert count**4*local**4<=(17*n)**4
            cnt["coarse_tilings"]+=1
    for t in range(1,15):
        for r in range(t+1):
            R=2**r
            # log-shell integration in unit intervals, dyadic upper sums.
            cost=sum(F((2**s)**2,R**3) if s<=r else F(R**2,(2**s)**3)
                     for s in range(t+1))
            assert cost*R<=2
            cnt["cutoff_row_sums"]+=1
    # A scalar entropy recurrence, with integer factors substituted.
    for l in [1,5,8,10,23,42,51]:
        for m in range(1,150):
            low=F(l*m,1000)
            high=F(m+l,500)
            t=F(1,4*m)
            assert 2*(low+m*high)-high/t<=2*low
            cnt["absorption_controls"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    schedule(cnt)
    geometry(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact scalar and integer geometry checks only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

