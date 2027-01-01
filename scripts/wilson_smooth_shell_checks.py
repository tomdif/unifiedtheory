"""Exact filter divisibility and finite-grid transverse covariance identities."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from wilson_chart_row_checks import grid

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_smooth_shell_checks.json"


def conv(a,b):
    s=[0]*(len(a)+len(b)-1)
    for j,v in enumerate(a):
        for k,w in enumerate(b):
            s[j+k]+=v*w
    return s


def exact(cnt):
    # Build powers in x=lambda/16. T_{2n}(cos theta) gives
    # the Fejer ratio (1-T_n(1-2x))/(2*n*n*x).
    T=[1,-2]
    M=[1]
    for n in (2,4,8,16):
        T=[2*z for z in conv(T,T)]
        T[0]-=1
        assert T[0]==1
        D=[1]
        for _ in range(12):
            D=conv(D,[-Q(z,2*n*n) for z in T[1:]])
        assert D[0]==1
        D[0]-=1
        K=conv(D,D)
        assert K[:2]==[0,0] and K[2]>0
        dot=conv(M,K)
        assert dot[:2]==[0,0]
        M=[(M[i] if i<len(M) else 0)-z for i,z in enumerate(dot)]
        assert M[:2]==[1,0] and len(M)-1<=48*n
        cnt["exact_dyadic_divisions"]+=1
        cnt["exact_polynomial_coefficients"]+=len(M)


def filters(l):
    theta=2*np.arcsin(np.sqrt(np.maximum(l,0)/16))
    yield np.ones_like(l)
    m=np.ones_like(l)
    for n in [2,4,8,16,32]:
        D=(np.sinc(n*theta/(2*np.pi))/np.sinc(theta/(2*np.pi)))**24
        new=m*D*(2-D)
        for a in (.125,.5,1):
            yield m+a*(new-m)
        m=new

def bridge(cnt):
    for v in np.geomspace(1e-7,16.,160):
        m=np.array(list(filters(np.array(v))))
        assert np.min(m)>-1e-12 and np.max(m)<1+1e-12
        assert np.max(np.diff(m))<1e-12
        K=np.triu((1-m[:,None])*m[None,:])
        K+=np.triu(K,1).T
        assert abs(K[0]).max()<1e-13
        assert np.min(np.linalg.eigvalsh(K))>-2e-13
        assert np.max(abs(K-np.minimum.outer(m,m)+np.outer(m,m)))<1e-13
        cnt["bridge_gram_tests"]+=1


def operators(cnt):
    for shape in [(2,2,2,2),(3,2,2,2),(3,2,3,3)]:
        _,D,d,_,J,P,_=grid(shape)
        l,E=np.linalg.eigh(D.T@D)
        a,Qe=np.linalg.eigh(d.T@d+D@D.T)
        I=np.eye(len(P))
        assert min(a)>0
        for fv,fe in zip(filters(l),filters(a)):
            M=(Qe*fe)@Qe.T
            Mv=(E*fv)@E.T
            JT=(np.eye(len(J))-Mv)@J
            C=(Qe*((1-fe)/a))@Qe.T@P
            assert np.max(abs(C-C.T))<1e-12
            assert np.linalg.eigvalsh(C).min()>-1e-12
            assert np.max(abs(JT@d.T))<1e-12
            assert np.max(abs(JT-J@(I-M)))<1e-12
            assert np.max(abs(C@d.T@d-(I-M)@P))<2e-12
            assert np.max(abs(D.T@C))<2e-12
            cnt["finite_open_shell_matrices"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    exact(cnt)
    bridge(cnt)
    operators(cnt)
    s=json.dumps({"counts":cnt, "scope":"Rational filter coefficients and finite Gaussian and open incidence tests."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

