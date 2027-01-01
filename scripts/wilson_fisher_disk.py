#!/usr/bin/env python3
"""Rational bounds for WILSON_FISHER_DISK.md and checks of the Haar moments."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from collections import Counter
import argparse
import json

if not __debug__:
    raise RuntimeError("Assertions required")

REC = Path(__file__).resolve().parents[1]/"data/wilson_fisher_disk.json"
jet = F(7,24)


def log_lower(x):
    assert x >= 1
    t = (x-1)/(x+1)
    return 2*sum(t**i/i for i in range(1,160,2))


def coeffs():
    # Equalities for the second derivatives in the elementary square basis.
    kinetic = 4*(F(1,12)-F(1,8))
    for n in (3*5**3,3*6**3,3*7*8*9):
        diag = F(n+1,8)-F(1,4)
        off = F(2,8)-F(1,4)
        vacuum = F(n,8)
        assert off == 0 and diag-vacuum+kinetic == -jet
    return str(kinetic)


def check():
    rows = []
    for m,lo,hi,qs in (
        (1,"3.33817633","3.33817634",[("3.35",7),("3.40",5),("3.5",4),("3.6",3),("3.75",3),("4",2)]),
        (2,"3.48221644","3.48221645",[("3.5",8),("3.6",5),("3.75",4),("4",3)])):
        def root_poly(r):
            c=(r/4)**4
            return c**(m+1)*jet*r*r+c*c-1
        assert root_poly(F(lo))<0<root_poly(F(hi))
        estimates = {}
        for rs,q in qs:
            r = F(rs)
            c = (r/4)**4
            rat = jet*r*r*c**(m+1)*sum(c**(2*j) for j in range(q))/(1+c**q)
            d = 2*m+2*q+1
            assert rat>1
            floor = int(10**9*log_lower(rat)/d)
            assert floor>0
            estimates[rs] = dict(q=q,lower_times_1e9=floor)
        rows.append({"m":m,"root_interval":[lo,hi],"weighted_count":estimates})
    # Two-level purity dominates the purity after appending a smaller state.
    for a,b,c in product(range(1,12),repeat=3):
        if not a>=b>=c:
            continue
        d = a*a+b*b
        s = a+b
        assert (d+c*c)*s*s<=d*(s+c)**2
        assert F(d,s*s-d)==(F(a,b)+F(b,a))/2
    return dict(kinetic_correction=coeffs(),full_correction=str(-jet),tests=rows)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    r=check()
    if args.write:
        REC.write_text(json.dumps(r,indent=2)+"\n")
    assert r==json.loads(REC.read_text())
    print(json.dumps(r,indent=2))

