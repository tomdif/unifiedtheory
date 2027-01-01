"""Exact exponent margins and independent tail summation tests."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_stretched_window_checks.json"

def rates(cnt):
    d=F(1,100000)
    x=F(1,128)
    assert x/6>3*d and x/4>6*d
    assert 10*x+18*d+x/2<11*x
    assert 23*x/2+2*d<12*x<F(1,10)
    assert -1+24*x<0
    assert 23*x/2-3*4*x<0
    assert 4*d<5*d
    cnt["chart_margins"]+=8
    for m in range(1,4097):
        full=5*d*400*(m+1)-m+F(2*m+4,10)
        plain=full-F(4,10)
        price=plain+F(2-m,10)
        assert full<=F(1,2)-F(3*m,4)
        assert plain<=-F(7*m,10)
        assert price<=-F(3*m,5)
        assert 5*d*300*(m+1)-m<=-F(9*m,10)
        assert 5*d*1024*m-m<=-F(9*m,10)
        cnt["paired_exponents"]+=5
    for k in range(2,65):
        for m in (1,17,32,130,1024,100000):
            a=5*d*1400*(m+k+1)-m+F(2*m+2*k+2,10)
            assert a<=-F(7*m,10)+k
            cnt["product_exponents"]+=1
        for j in range(k):
            # m comparable to S is the most costly case.
            assert -4*j-5*(k-j)<=-4*k-1
            cnt["sublist_centering"]+=1


def scale_sum(cnt):
    from math import log,log1p
    # Integrating polynomial log losses times a geometric factor.
    for d in (1,2,7,19,33,64):
        for s in (0,1,7,100,500):
            p=2+d+s
            t=max(0.,130*d/log(2)-p)
            peak=260*d*log1p(t/p)-2*t*log(2)
            assert peak<=260*d*log(200)
            cnt["time_tail_maxima"]+=1
    for s in range(1,65):
        # Scalar finite version of the bad-set recurrence.
        q=1  # In units of the starting failure probability.
        a=2**s
        z=q
        for i in range(1,s+1):
            z=a*z+q
            assert z<=(i+1)*a**i*q
            cnt["bad_set_propagations"]+=1

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rates(cnt)
    scale_sum(cnt)
    s=json.dumps({"counts":cnt, "scope":"Power counting, finite scalar recurrences and numerical checks on the tail maxima."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

