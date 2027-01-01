"""Check degree gains, scale induction and fixed-order bounds."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Q
from math import ceil

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_flow_order_checks.json"


def recurrence(cnt):
    floor=lambda a:a//2
    vals=range(1,513)
    for n in vals:
        for i in range(n):
            assert floor(i)+floor(n-i)<=floor(n)
            cnt["product_orders"]+=1
        if n<5:
            continue
        for k in range(n+1,0,-2):
            assert min(k,3)>=3-floor(n)
            cnt["force_slot_gains"]+=1
        for k in range(n+2,1,-2):
            assert min(k,3)>=4-floor(n)
            cnt["marked_slot_gains"]+=1


def budget(sigma,cnt):
    w=sigma/1000
    chi=sigma/4
    step=sigma/100000
    N=ceil(64/sigma)
    assert chi*N>=16 and w<1/100
    assert 12*step<w/2
    assert -1+24*step<0
    assert 11*step-3*4*step==-step
    assert 10*step+step/4<11*step
    a=2-2*sigma
    j=ceil(a/step)
    assert (j-1)*step<a<=j*step
    assert (j-1)*step+5*step<2-sigma
    cnt['induction_length_checks']+=1
    cnt['exact_scale_budgets']+=7
    for n in (1,2,3,4,5,6,N-1,N,N+1,N+2,2*N):
        assert -n+(2-sigma)*(n//2)<=-sigma*n/2
        assert -sigma*n/2+(n+2)*w<-chi*n
        cnt["fixed_perturbation_checks"]+=2
    assert -(N+1)+(N+2)*w<-16
    assert -(N+1)+(N+3)*w+4*a<-chi
    assert -12+4*a+3*w<-chi
    assert -2+5*w+a<-chi
    assert -2+2*w<-chi and -12+3*(2-sigma)<-chi
    cnt["weak_error_exponents"]+=6
    for n in range(1,17):
        assert (2*n/a-4<0)==(n<4)
        cnt["coefficient_sign_checks"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    recurrence(cnt)
    for sigma in (Q(1,5),Q(1,10),Q(1,20),Q(1,99),Q(249,1000),Q(1,65536)):
        budget(sigma,cnt)
    s=json.dumps({"counts":cnt, "scope":"Rational budgets and degree inequalities, with no sampling of a Gibbs law."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

