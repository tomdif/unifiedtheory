"""Rational comparisons for the 18-clock neutral criterion and directed amplification."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as F
from wilson_half_shift_steps import A, ctx, update, TAIL, reserve_test, up, fl, ratio

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_shifted_neutral_checks.json"


def rational(cnt):
    a=F(17,50)
    d=F(11,17)
    C=F(2483,1000)
    E=F(1245,100000)
    T=F(157,100000)
    assert d==(F(2,3)-F(1,18))/(1-F(1,18))
    assert 9*d/4>1 and C<3
    # 68th powers of the coefficient of xy after bounding its residual power.
    assert 68*(3*(1-d)/4)==18 and 68*(9*d-6)==-12 and 68*(9*d/4-1)==31
    assert 2**68*12**18*a**(-12)*F(1,4)**31<C**68
    cnt["paired exponent and power comparisons"]+=1
    margin=E/4-((1+a**6)**2-1)
    assert margin>0 and margin**17>12**12*a**198
    assert 17*2*(1-d)==12 and 17*18*d==198
    cnt["short-clock bound"]+=1
    # f'(x)>0 for x<=3E via x^(-1/3)>2
    assert 0<T<3*E<F(1,8)
    assert (E+F(2,3)*T+T*T/3)**3<T*T
    assert 1-2*T-a**18>(1+4*a**18/3)*T
    cnt["tail and sector margins"]+=1
    K=F(134973,10**7)
    assert K>E and (K-E)**3*(1-T)>(F(2,3)*T)**3
    assert a**12+F(7,3)*K<F(315,10000)
    cnt["shortened symmetric trace"]+=1


def propagation(cnt):
    table=json.loads((OUT.parent/"wilson_half_shift_steps.json").read_text())
    row,=[r for r in table["rows"] if r["ratio"]=="3/2" and r["seed_e8"]==3150000]
    assert row["rates_e8"]["16"]==112028453
    for bits in [160,256]:
        ctx.prec=bits
        reserve_test()
        u=[A(0)]*3+[up(A(315)/10000)]
        for _ in range(16):
            u,_=update(u,F(3,2))
            assert all(0<x<1 for x in u)
        for f,x in enumerate(u):
            r=F(3,2) if f==3 else F(2)
            price=-(TAIL*x).log()*ratio(r)/(2**16)
            assert price>A(112028)/100000
            cnt["amplified terminal bounds"]+=1
        assert min(fl(-(TAIL*x).log()*ratio(F(3,2) if f==3 else F(2))/(2**16))
                   for f,x in enumerate(u))==112028453

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rational(cnt)
    propagation(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact scalar comparisons and 160, 256 bit propagation assuming transfer inequalities"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

