"""Power budgets for the strong gauge law and Gaussian product sensitivities."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_polynomial_tile_tests.json"


def budgets(cnt):
    # All exponents are in powers of s, so B is comparable to s^100.
    B=100
    A=Q(1,10**7)
    K=Q(1,100)
    m=120
    bounds=[
        (-B+A+m*Q(5,8),0),
        (-B+2*A+2*K,0),
        (A-Q(3,16)*K,-Q(1,600)),
        (-B+2*K+2*A,-Q(1,600)),
        (-B+31,-Q(B,2)),
        (-2*B+22,-Q(B,2)),
        (Q(1,4)-B+2+2*A,A-Q(1,8)),
        (-B+18,A-Q(1,8)),
        (K+A-Q(1,8),-Q(1,16)),
        (2*K-2,-Q(1,16)),
        (K-2,-Q(1,16)),
        (63*A+K-B+18,-Q(1,16)),
        (63*A-Q(1,600),-Q(1,1000)),
        (65*A+K-B+3,-Q(1,1000)),
        (-K,-Q(1,1000)),
        (1+64*A-50,0),
        (Q(1,64)+Q(7,32)+Q(1,16),Q(1,3)),
        (Q(9,8),2)]
    for a,b in bounds:
        assert a<b
        cnt["strict_rational_exponents"]+=1


def sensitivity(cnt):
    rng=np.random.default_rng(99071)
    N=60
    P=np.linalg.qr(rng.normal(size=(N,28)))[0]
    Y=P@P.T
    for m in (5,20,40):
        for r in (1,2,3,5,8):
            v=rng.normal(size=N)
            a=rng.normal(size=N)
            ops=rng.normal(size=(r,m,N))/np.sqrt(N)
            Z=ops@Y
            c=rng.normal(size=(r,m))
            def fun(x):
                return np.mean(np.prod(Z@x+c,axis=0))
            X=Z@v+c
            coeff=np.stack([np.prod(np.delete(X,i,axis=0),axis=0)/m for i in range(r)])
            D=np.einsum("kij,ki->j",Z,coeff)
            bound=sum(np.linalg.norm(o,2)*np.linalg.norm(t) for o,t in zip(ops,coeff))
            assert np.linalg.norm(D)<=bound+1.e-10
            h=1.e-5
            assert abs((fun(v+h*a)-fun(v-h*a))/(2*h)-D@a)<1.e-6*(1+bound)
            cnt["polynomial_gradient_comparisons"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    budgets(cnt)
    sensitivity(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

