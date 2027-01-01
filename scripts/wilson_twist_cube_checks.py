"""Scalar Wilson twist propagation comparisons, with no estimate of the input."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations_with_replacement
from wilson_neutral_disc import A,ctx,first_moment


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_twist_cube_checks.json"


def interval_proof(cnt,bits):
    ctx.prec=bits
    first_moment()  # the same 2048 intervals, including the endpoint restrictions
    cnt["first_moment_cells"]+=2048
    a=A(17)/50
    p,h=A(2)/96,A(3)/96
    B=8*(1+a**2)
    e=4*a**96
    assert 2*a**145<2**(-224)
    assert 8*B<72
    H=None
    for r0,t0,U0,T0 in [
        ("4.75","5","0.00039",".12"),
        ("3.5","4","5.34e-7",".008"),
        ("2.8","3.1","8.01e-11",".00008"),
        ("2.5","2.7","3.17e-13",".000005"),
        ("2.42","2.5","1.09e-14",".000003")]:
        r,t,U,T=map(A,(r0,t0,U0,T0))
        assert 2<r<t<2*r
        d=(1-p)/(t-p)
        J=4**(t-1)*(1+a**3)**t
        V=B**(1-d)*a**(48*d)
        lo=A(1)/4-J*V**(1-h)
        assert lo>0
        assert A(1)/4-J*(V**2/lo)**(1-h)>A(".249")
        E=4*J*(V**2/A(".249"))**(1-h)+2*t*e
        assert E<U
        if H is None:
            assert U<A(".00046")
        else:
            v=t/r
            f=(1-(1-H)**r)/H
            bracket=v*(v-1)*f**2/24-v*H**(r-2)
            assert U<bracket*T**2
        H=T
        cnt["strict_rows"]+=1
    assert 1-2*H-e>(1+e)*H
    assert 7*H+8*e<A(".000022")
    assert (A(".91")-p)/(1-p)>A(".904")
    prev=A(".000111")
    assert A(".000022")**A(".904")*A(72)**A(".096")<prev
    v=A(1000)/911
    for bound in (".00035",".00122",".00495"):
        z=A(bound)
        assert v*z.log1p()-(z**v).log1p()>2*prev.log1p()
        prev=z
        cnt["propagation_steps"]+=1
    assert (1+prev)**(-2)>A(".99")
    assert A(".785")/A(".911")>A(".86") and prev<(-A(1)).exp()
    assert (A(1)/40).exp()<A("1.03")
    assert A("93.06742357")/1800-A("3.003")/1799>A("0.05")
    cnt["checked_precisions"]+=1

def scalar(cnt):
    assert 24*F(17,50)-F(17,50)**2>8
    assert 16*F(103,200)**8<F(1,12)
    assert 16*F(7,12)**10<F(1,12)
    for k in [2,3,4,5,10]:
        for m in range(2,7):
            for p in combinations_with_replacement(range(1,9),m):
                u=sum(x**k for x in p)
                pairs=u*u-sum(x**(2*k) for x in p)
                assert pairs*2**(2*k-1)<=sum(p)**(2*k)
                if m>2:
                    x,y=p[:2]
                    rest=u-x**k-y**k
                    assert ((x+y)**k-x**k-y**k)*rest>=(x*y)**k
                cnt["merger_examples"]+=1



def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    scalar(cnt)
    for bits in (192,320):
        interval_proof(cnt,bits)
    s=json.dumps({"counts":cnt, "scope":"exact integer examples and 192 / 320 bit Arb implications only, no Wilson integral input"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

