"""Check sharp exponents for all faces of the scale simplex and mixed errors."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_sublinear_power_checks.json"


def charges(cnt):
    # B -> infinity, L=B^a, r=B^t. All exponent checks are affine on
    # this quadrilateral. Testing the vertices includes the limiting a=1.
    for a in (Q(1,2),Q(1)):
        x=a-1
        for t in (0,a):
            def bd(k,l,r):
                assert l<=r,(k,l,r)
                cnt[k]+=1
            # Short insertion on a variable coefficient.
            for y in [-1,-a,-3*t/2]:
                bd('one_power_test',y,-t)
            for y in [-2,-1+x-2*t]:
                bd('same_transport',y,2*x-2*t)
            bd('partner_pair',x-3*t+x-t,2*x-4*t)
            for y in [-1-x+a,-1-x+a+x,-1+a]:
                bd('combined_velocity',y,0)
            for y in [-2*a,-1-a,-2]:
                bd('force_residual',y,-2*a)
            for y in [-1-3*a,-2-2*a,-3-a,-4]:
                bd('action_square',y,-1-3*a)
            for y in [x+2*t-2*a,-1+t,-2+2*t]:
                bd('scaled_readings',y,x)
            bd('smoothed_nonlinearity',-2+a,-a)
            bd('wall_mean',-3*a+2*a,-a)
            bd('log_moment_error',-1-a,-2*a)
            bd('operator_correction',-1+a,0)
    # Every interior scale in this check must save a fixed power.
    for d in range(5,151):
        sig=Q(1,d)
        a=1-sig
        eps=sig/21
        assert -1+a+2*eps<0
        assert 2-4*a==-2+4*sig<0
        assert -1-3*a==-4*a-sig
        assert -2-2*a==-4*a-2*sig
        cnt['strict_subcritical_scales']+=1
        s=a/2
        assert -8*s==-4+4*sig
        assert -6*s==-3+3*sig
        assert -4*s-1==-3+2*sig
        assert -4*s+1==-1+2*sig
        cnt['pressure_and_bulk_powers']+=4
    a=Q(99,100)
    assert -2+a>-2*a and -3>-4*a
    assert -1+a>0-Q(1,9)
    cnt['naive_losses']+=3


def square(cnt):
    for X,Y,T,U in product(range(-4,5),repeat=4):
        assert X*X==(2*X*Y-Y*Y)+(X-Y)**2
        assert (X+T)*(Y+U)-X*Y==X*U+T*Y+T*U
        cnt['finite_moment_identities']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    charges(cnt)
    square(cnt)
    s=json.dumps({"counts":cnt, "scope":"affine exponent checks and finite algebra only, with no uniformity as sigma tends to zero"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

