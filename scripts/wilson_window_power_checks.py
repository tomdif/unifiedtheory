"""Check the exponents by endpoint evaluation on each affine piece."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_window_power_checks.json"


def verify(cnt):
    # The variable a is log_B R.  Every row below is affine in a
    # on each of the two intervals split at 2/3, including its ends.
    u,h,t=Q(1,2),Q(2,3),Q(3,4)
    for a in (u,h,t):
        s=min(h,a)
        def cost(name,x,y=0,log=False):
            assert (x<y if log else x<=y), (name,a,x,y,log)
            cnt[name]+=1
        cost('arbitrary_rows',(-1+u+a)/2,Q(1,8))
        cost('line_moments',Q(1,8)+a/2,u)
        cost('line_moments',-1+2*a,u)
        cost('unrotated_path',-2+2*a,-u)
        cost('noise_correction',-4+a,-2*a)
        cost('frame_residual',-1-u,-2*a)
        cost('frame_partner',-u+u-1+a,-Q(1,4))
        for e in [-1+u,-2+2*a,-2+a]:
            cost('smooth_log',e,-u)
        cost('smooth_log',-1,-u,True)
        cost('double_cross_residual',-1+a+s,u,True)
        for e in [s,a,-1+s+a,-1+2*a,-1+a+s]:
            cost('double_cross_partner',e,1,True)
        for e in [-2+u,-3+a,-1+a-2*s,-3+a+s]:
            cost('corrected_force',e,-3*u)
        cost('corrected_force',-3+a,-3*u,True)
        cost('squared_residual',-3,-3*u-2*a)
        cost('squared_residual',-3*u-2*a,-4*a)
        cost('ward_error',-1+a,-Q(1,8),True)
        cost('ward_error',-2+2*a,-Q(1,8))
        cost('wall_hs',-2+a,-1)
        cost('wall_hs',-1-a,-1,True)
    assert (-2+t)>-3*u and -2+2*t>-2*t
    assert (-2+u)>-2*Q(4,5)
    cnt['absolute_error_controls']+=3

    # Change B=sqrt(b), then use S=b^(3/8).
    S=Q(3,8)
    for k,x in [(4,-Q(3,2)),(6,-Q(9,4)),(8,-3)]:
        assert -k*S==x
        cnt['bulk_powers']+=1
    assert -4*S-1+2==-Q(1,2)
    assert -4*S-1+1==-Q(3,2)
    cnt['pressure_powers']+=2
    # Suppress pi^-5 in densities, pi^-4 after angular integration.
    # Integrate s^2=(E^2-|p|^2)^2 over the unit spatial ball.
    ball=4*(Q(1,3)-Q(2,5)+Q(1,7))
    scalar=Q(3,512)
    assert scalar*ball*factorial(7)==9
    assert scalar/6==Q(1,1024)
    # Angular means of z and z^2 on a radius-one sphere are 2/3 and 8/15.
    ball12=ball+4*(Q(2,3)*(Q(1,5)-Q(1,7))+Q(8,15)/7)
    assert ball12/2560*factorial(7)==Q(3,2)
    cnt['spectral_integrals']+=3


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    verify(cnt)
    s=json.dumps({"counts":cnt, "scope":"rational powers and elementary integral constants, no estimates of Wilson correlations"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

