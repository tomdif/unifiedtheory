"""Finite resolvents, covariance trace tails and rational powers for the conditional variance estimate."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from wilson_relative_coulomb_tests import cube,delta

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_relative_trace_tests.json"


def traces(cnt):
    rng=np.random.default_rng(12004)
    for d,m in ((2,2),(3,2),(4,1),(4,2)):
        d0,_,free,_,_=cube(d,m)
        A=delta(d,m,free)
        A0=d0.T@d0
        I=np.eye(len(free))
        I0=np.eye(len(A0))
        P=I-d0@np.linalg.solve(A0,d0.T)
        H=I-A/16
        H0=I0-A0/16
        B=rng.normal(size=A.shape)
        D=(B+B.T)*.5
        for k in (.005,.25,.88):
            C=np.linalg.solve(A+k*I,P)
            Hm=I-(A+k*I)/17
            for n in (1,2,9,32):
                L0=sum(np.linalg.matrix_power(H0,j)/16 for j in range(n))
                Lm=sum(np.linalg.matrix_power(Hm,j)/17 for j in range(n))
                Cn=(I-np.linalg.matrix_power(H,n)-d0@L0@d0.T)@Lm
                trunc=(I-np.linalg.matrix_power(H,n))@(I-np.linalg.matrix_power(Hm,n))@C
                assert np.linalg.norm(trunc-Cn)<1e-11
                E=C-Cn
                assert np.linalg.eigvalsh(E)[0]>-1e-10
                assert np.linalg.eigvalsh(Cn)[0]>-1e-10
                lhs=np.trace(C@D@C@D-Cn@D@Cn@D)
                rhs=np.trace(E@D@(C+Cn)@D)
                assert abs(lhs-rhs)<1e-9
                assert -1e-10<=lhs<=2/k*np.trace(E@D@D)+1e-9
                cnt["covariance_polynomial_and_trace"]+=1
                B1=rng.normal(size=d0.shape)
                B2=rng.normal(size=d0.shape)
                w,q=np.linalg.eigh(A0)
                R=(q*w**(-.5))@q.T
                p=I0-np.linalg.matrix_power(H0,n)
                X=R@d0.T@B1@R@p
                Y=R@d0.T@B2@R@p
                X0=d0.T@B1@L0
                Y0=d0.T@B2@L0
                assert abs(np.trace(Y-X@X)-np.trace(Y0-X0@X0))<1e-9
                cnt["volume_cyclic_projection"]+=1


def powers(cnt):
    # Exponents of B, ignoring logarithms only with strict room.
    small=Q(1,2000)
    m=1+small
    h=Q(-1)
    r=Q(1,100)
    k=-2*r
    n=Q(1,20)
    M=Q(1,5000)
    e=Q(-1,500)
    A=Q(1,10**9)
    beta=Q(5,8)
    tests=(
        A<M,
        h+beta*m+M<0,
        h+M+n<-Q(1,125),
        h+M+m-3*n/16<-Q(1,125),
        3*k/16+A<e,
        k<2*e,
        k+n>0,
        h+M-k<-Q(9,10),
        h+2*M-k+m*(1-beta)<0,
        h+2*M-k<e,
        M+(n-1)/2<e,
        M+r-1<e,
        h+3*M<2*e,
        -Q(9,10)-2*k<2*e,
        2*h+4*M-k<2*e,
        h+2*M-3*k/2<2*e,
        -k-n<-Q(1,100),
        -n/2<-Q(1,100),
        2*n-2*k+(n-1)/2<-Q(1,100),
        k<-Q(1,100),
        small+e<-Q(1,1000),
        2*small+2*e<-Q(1,1000),
        2*small-Q(1,100)<-Q(1,1000))
    assert all(tests)
    cnt["rational_power_budgets"]+=len(tests)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    traces(cnt)
    powers(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

