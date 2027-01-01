"""Independent rational power counts for force, mark, remainder and conditional covariance."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_running_power_checks.json"


def verify(cnt):
    force={1:0,2:0,3:1,4:2}
    mark={0:0,1:0,2:1,3:1,4:2}
    for n in [3,4]:
        for i in range(1,n):
            assert force[i]+force[n-i]<=force[n]
            assert mark[i]+force[n-i]<=mark[n]
            cnt["recursive_sources"]+=2
        assert mark[0]+force[n]<=mark[n]
        for k in range(n+1,0,-2):
            assert k>=3-force[n]
            cnt["force_rescalings"]+=1
        for k in range(n+2,1,-2):
            assert k>=4-mark[n]
            cnt["mark_rescalings"]+=1
    for table,dim,want in ((force,3,[-1,-1,0,1]),(mark,4,[-2,-1,-1,0])):
        for total,k in enumerate(want,5):
            src=[table[i]+force[j]-dim for i,j in product(range(1,5),repeat=2) if i+j==total]
            assert max(src)==k
            cnt["maximum_remainder_exponents"]+=1
    L=Q(51,50)
    for r in (0,L):
        for n,d in force.items():
            assert -n+r*d<=-1
            cnt["absolute_iteration_norms"]+=1
        for n,d in mark.items():
            assert -n+r*d<=0
            cnt["marked_row_norms"]+=1
        for i,j in product(range(1,5),repeat=2):
            if i+j>=5:
                assert -i-j+r*(force[i]+force[j]-3)<=-5
                assert -i-j+r*(mark[i]+force[j]-4)<=-5
                cnt["discarded_product_bounds"]+=2
        for term in (-5+4*r,-2+r,-1):
            assert term+Q(1,10)<-Q(4,5)
            cnt["price_relative_bounds"]+=1
    assert Q(1,50)+6*Q(1,1000)<Q(1,25)
    assert 3*L+Q(1,25)-5<-Q(9,5)
    assert Q(1,25)-2<-Q(9,5)
    assert 4/L-4==-Q(4,51)
    assert 2*L==Q(51,25) and 2*L+1==Q(76,25) and 2*L-1==Q(26,25)
    cnt["terminal_and_pressure_budgets"]+=7
    # Check constants extracted by the two stencil comparison.
    for i,j in product(range(-4,5),repeat=2):
        a=Q(i,11)
        b=Q(j,17)
        v=a+b
        u=a/4+b/16
        assert (16*u-v)/3==a and (4*v-16*u)/3==b
        cnt["coefficient_inversions"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    verify(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact power counts and scalar coefficient extractions only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

