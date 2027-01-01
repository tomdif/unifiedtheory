"""Check the power margins for curvature and log tests past the square root of b."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_superlinear_power_checks.json"


def powers(cnt):
    s=Q(99,100)
    L=Q(51,50)
    m=Q(1,20)
    g=-1
    theta=-Q(2,5)
    d=Q(1,8)
    eps=Q(1,12500)
    u=Q(4,5)
    h=Q(9,40)
    cut=Q(2,5)
    slack=lambda v:Q(v,100)
    # L and r below denote the maximal and minimal relevant exponents,
    # since each expression is monotone in the respective sizes.
    assert eps+L-s<m and g+s<=0 and theta>=g
    assert g+L-s/2==-Q(19,40)<theta
    assert 4*g+3*L<0 and 2*g+L<0
    cnt['chart_and_noise_bounds']+=6
    errors=(2*g+4*d+m-s,2*g-d,2*g+theta,2*g-s,3*g,g+theta-2*s)
    assert max(errors)==-Q(17,8)
    rel=tuple(a+2*s for a in errors)+(theta+m,theta/2)
    assert max(rel)==-Q(29,200)<-Q(1,10)
    assert 2*(L-s)-Q(1,10)==-slack(4)<-slack(3)
    cnt["transfer_bounds"]+=len(rel)+1
    wall=(g+m+L-s,2*g+L,m+L-2*s,g+theta)
    assert max(wall)==-slack(91)
    assert (g+L)/2<m
    cnt["wall_velocity_bounds"]+=len(wall)+1
    r=u
    residuals=(2*g+L+max(wall),2*g+m+L-s,3*g+L)
    assert max(residuals)<=-Q(3,2)
    near=g+cut+max(max(wall),m-r)
    assert near==-Q(27,20)
    far=(g+m+h-cut,g+2*m+L-s-h)
    assert far==(g-Q(1,8),g-Q(19,200))
    errors=(2*m+L-r-2*s,m+2*g+L-r,m+g+theta-2*r)
    assert max(errors)==-Q(83,50)
    partner=(m+max(0,g+L)-3*r)/2
    assert partner==-Q(233,200)
    self_terms=(g+4*d+m-r,g-d,g+theta,g-r,2*g)
    terms=residuals+(near,)+far+errors+(partner,)+self_terms
    q=-slack(107)
    assert max(terms)==-Q(219,200)<q
    cnt["cross_product_bounds"]+=len(terms)
    link=(g+m+r,g+2*L+q,2*g+2*r,2*g+2*L+max(max(wall),m-min(s,r)),3*g+2*L)
    assert link==(-slack(15),-slack(3),-slack(40),-slack(71),-slack(96))
    assert max(link)<0
    cnt["link_row_bounds"]+=len(link)
    # Check affine inequalities at both ends of xi in [0,1/4].
    for xi in (Q(0),Q(1,4)):
        big=Q(38,25)-xi
        M=big-L
        eta=xi/10
        assert M==Q(1,2)-xi
        assert 2*M+g+eta+xi==-Q(9,10)*xi
        assert M+eta-L<=-Q(13,25)
        cnt["reassembly_endpoint_checks"]+=3


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    powers(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact rational exponents of stated analytic bounds only."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

