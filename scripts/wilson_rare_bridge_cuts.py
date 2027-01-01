"""Verify the missed-column obstruction and the changed sampling law."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_rare_bridge_cuts.json"

def check(cnt):
    for q in (F(1,4), F(3,4), F(9,10), F(31,32), F(511,512)):
        for l in (1,2,4,16,64):
            y=q**(2*l)
            for eps in (min(y,F(1,8*l)),min(y,F(1,8*l))/128):
                h=1-2*(1-q)*eps
                assert 2*eps<1
                assert h**(2*l)>=1-4*l*eps>=F(1,2)
                # The (common, rare) block in coordinates normalized by the
                # stationary square roots has two eigenvalues 1 and q.
                aa=1-(1-q)*eps
                bb=1-aa
                cc=(1-q)*(1-eps)
                dd=1-cc
                assert aa>h and bb>0 and cc>0 and dd>0
                assert aa*dd-bb*cc==q
                for m in (1,2,4,7,16,100,1000000):
                    z=1+y+(m-1)*h**(2*l)
                    p=(eps+(1-eps)*y)/z
                    pr=(eps+(1-eps)*y)/(1+y)
                    assert 0<p<=pr<1
                    assert p<=4*y/m
                    assert F(1,2)/p>=(m+1)/(16*y)
                    assert pr/p==z/(1+y)
                    assert 1+q**l+(m-1)*h**l<=m+1
                    cnt["ordinary_and_projected"]+=1
                    if m==1:
                        assert pr==p
                        cnt["two_state"]+=1

    # v0 stands for exp(-Qv), z0 for the upper bound exp(a).
    for j in range(1,31):
        v0=F(1,2**j)
        for z0 in (2,7,1024,1000000,10**20):
            d1=1/(1/v0**2+z0/v0)
            for i in range(17):
                b=v0+(1-v0)*F(i,16)
                assert b*b/(1+b*z0)>=d1
                b=v0*v0*F(i,16)
                assert v0*v0/(1+b*z0)>=d1
                cnt["paired_thresholds"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    check(cnt)
    s=json.dumps({"counts":cnt, "scope":"rational model obstructions and sampling denominators only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

