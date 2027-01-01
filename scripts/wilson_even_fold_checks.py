"""Exact tests for the odd contribution in even convolution."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_even_fold_checks.json"


def coefficients(cnt):
    # Each label may have either sign.  Positive total trace is
    # unnecessary for this identity at one transverse label.
    pool=[Q(0),Q(1,51),Q(1,7),Q(1),Q(3,2)]
    for n in range(1,5):
        for vals in product(pool,repeat=n):
            for signs in product([-1,1],repeat=n):
                a=sum(z*s for z,s in zip(vals,signs))
                b=sum(z*z*s for z,s in zip(vals,signs))
                o=sum(z*z for z,s in zip(vals,signs) if s<0)
                error=a*a-b-2*o
                target=sum(vals[i]*vals[j]*signs[i]*signs[j]
                           for i in range(n) for j in range(n) if i!=j)
                assert error==target
                tail=sum(vals[1:])
                assert abs(error)<=2*vals[0]*tail+tail*tail
                cnt["defect_expansions"]+=1
                if vals[0] and signs[0]<0 and not tail:
                    assert a*a!=b and a*a==b+2*o
                    cnt["negative_parity_controls"]+=1


def square(cnt):
    rng=Random(480)
    for n in range(1,16):
        for _ in range(120):
            u=Q(rng.randint(1,9),rng.randint(1,13))
            seq=[[Q(rng.randint(0,9),rng.randint(1,9)) for i in range(n)]
                 for v in range(3)]
            a,b,c=([seq[0][i]+seq[1][i]*Q(5,7)**j+seq[2][i]*Q(11,9)**j
                    for i in range(n)] for j in range(3))
            assert all(x*z>=y*y for x,y,z in zip(a,b,c))
            lhs=(u*sum(a)-sum(c)/u)**2/n**2
            center=sum((u*x-z/u)**2 for x,z in zip(a,c))/n
            rhs=sum((u*x)**2+(z/u)**2-2*y*y for x,y,z in zip(a,b,c))/n
            assert lhs<=center<=rhs
            cnt["rational_midpoints"]+=1

def phases(cnt):
    unit=[(Q(1),Q(0)),(Q(0),Q(1)),(Q(3,5),Q(4,5)),
          (Q(5,13),Q(-12,13)),(Q(20,29),Q(21,29))]
    phases=unit+[(-a,-b) for a,b in unit]+[(Q(0),Q(0))]
    def dot(x,y):
        return x[0]*y[0]+x[1]*y[1]
    for x,y,z in product(phases,repeat=3):
        d=[1+dot(x,y),1+dot(y,z),1+dot(z,x)]
        assert min(d)>=0 and sum(d)>=Q(3,2)
        for w in [(Q(1),Q(1),Q(1)),(Q(1,32),Q(17),Q(5,3)),(Q(1),Q(2),Q(0))]:
            assert sum(a*b for a,b in zip(w,d))>=Q(3,2)*min(w)
            cnt["rational_triangles"]+=1
    # Coefficient bounds for the explicit obstruction.
    s=Q(0)
    c=Q(1)
    for k in range(1,1501):
        c*=Q(2*k-1,2*k)
        assert Q(1,4*k)<=c*c<=Q(1,k+1)
        s+=c*c
        cnt["coefficient_bounds"]+=1
    assert s>2


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    coefficients(cnt)
    square(cnt)
    phases(cnt)
    s=json.dumps({"counts":cnt, "scope":"rational checks only, no Wilson spectral lower bounds"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

