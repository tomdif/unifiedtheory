"""Check power budgets of the joined gauge and ordered summation on long segments."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from wilson_second_price_checks import exp, qmul, im, inv

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_chart_scale_checks.json"


def budgets(cnt):
    for den in range(5,205):
        d=Q(1,den)
        s=1-d/4
        e=d/500
        for r in (s,Q(3,2)-d):
            M=r-s
            assert M<=Q(1,2)-3*d/4
            assert -1+e+2*M<-d
            assert e+M-s<-Q(1,2)
            assert e+M-s/2<0
            assert -1+M+s/2<=-7*d/8
            assert -1+s<0
            assert 2*(-1+M+s/2)==-2+2*r-s
            cnt['chart_endpoint_exponents']+=7
    assert -1+2*(Q(3,2)-1)==0
    cnt['endpoint_without_slack']+=1


def ordered(cnt,rng):
    for length in [1,2,7,28,101,234]:
        g=.75/length
        V=rng.normal(size=(length,3))
        coeff=np.column_stack((np.zeros(length),V))
        Qs=exp(g*V)
        right=exp(rng.normal(size=3))
        one=np.array([1.,0.,0.,0.])
        prod=[one]
        for z in Qs:
            prod.append(qmul(prod[-1],z))
        p=np.array(prod)
        q=np.cumsum(coeff,axis=0)
        remainder=Qs-one-g*coeff
        direct=qmul(p[:-1],coeff).sum(axis=0)
        partial=qmul(p[-2],q[-1])-qmul(p[1:-1]-p[:-2],q[:-1]).sum(axis=0)
        assert np.max(abs(direct-partial))<2e-12
        assert np.max(abs(g*partial+qmul(p[:-1],remainder).sum(axis=0)-
                          p[-1]+one))<2e-12
        if length>1:
            assert np.linalg.norm(direct-qmul(coeff,p[:-1]).sum(axis=0))>1e-3
            cnt['wrong_order_controls']+=1
        dist=np.linalg.norm(qmul(p[-1]-one,right))
        assert abs(dist**2-2*(1-p[-1,0]))<2e-13
        assert np.allclose(qmul(p[-1],inv(p[-1])),one)
        cnt['ordered_segments']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    budgets(cnt)
    ordered(cnt,np.random.default_rng(23941))
    s=json.dumps({"counts":cnt, "scope":"rational endpoint exponents and finite quaternion summation only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

