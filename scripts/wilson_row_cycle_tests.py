"""Cyclic row estimates including indefinite modified matrices and Gaussian tests."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from wilson_curvature_averages import mult,star

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_row_cycle_tests.json"

power=np.linalg.matrix_power


def finite_cycles(cnt):
    rng=np.random.default_rng(184842)
    # Diagonal U_ii=1, off-diagonal 4/5 before the common congruence.
    # U-U[phi^2] is PSD, whereas U[phi] is indefinite.
    for n in [2,3,7]:
        w=rng.uniform(.8,1.2,size=n)
        base=.8*np.ones((n,n))+.2*np.eye(n)
        P=base*np.outer(w,w)
        P/=np.linalg.norm(P,2)
        choices=[P]
        for k in range(2):
            d=np.full(n,1.)
            d[k::2 if k==0 else 3]=-1.
            d[k]=-1.
            d[1-k]=1.
            phi=np.sqrt(1-.7*np.outer(d,d)/base)
            T=P*phi
            T2=T*phi
            assert np.linalg.eigvalsh(T)[0]<-.001
            assert np.linalg.eigvalsh(P-T2)[0]>=-1.e-12
            choices.append(T)
            cnt["indefinite_transfers"]+=1
            x,y=np.eye(n)[k],np.eye(n)[1-k]
            assert (x@T@y)>np.sqrt(x@P@x)*np.sqrt(y@P@y)
            cnt["unit_mixed_multiplier_fails"]+=1
            for m in range(1,10):
                B=power(T,m-1)
                H=B@P@B
                assert np.linalg.eigvalsh(H)[0]>-1.e-12 and H.min()>0
                u=np.trace(power(T,2*m))
                v=np.trace(T2@H)
                z=np.trace(P@H)
                assert u<=v+2.e-12 and v<=z+2.e-12
                assert z<=np.trace(power(P,2*m))**(1/m)*u**(1-1/m)+2.e-12
                cnt["even_intermediate_bounds"]+=1
            for _ in range(150):
                u=rng.random(n)
                v=rng.random(n)
                assert u@T@v<=2*np.sqrt(u@P@u)*np.sqrt(v@P@v)
                cnt["mixed_function_pairs"]+=1
        for length in range(2,9):
            Z=np.trace(power(P,length))
            for word in product(range(3),repeat=length):
                B=np.eye(n)
                for j in word:
                    B=B@choices[j]
                marks=sum(j!=0 for j in word)
                bound=Z*(2**marks if length%2 else 1)
                assert np.trace(B)<=bound+1.e-11
                cnt["odd_words" if length%2 else "even_words"]+=1


def conditional(cnt):
    rng=np.random.default_rng(594859)
    A=rng.normal(size=(7,4))
    A=A/np.linalg.norm(A,axis=1)[:,None]
    u=np.array([[mult(y,star(x))[1:] for y in A] for x in A])
    assert np.allclose(u,-u.transpose(1,0,2))
    for b in [.125,1.,3.,12.]:
        P=np.exp(b*(A@A.T-1))
        for _ in range(120):
            L=rng.random((7,9))
            M=L@L.T
            w=rng.normal(size=4)
            B=np.exp(-b*np.sum((w-A)**2,axis=1))
            H=M*np.outer(B,B)
            a=rng.normal(size=3)*np.sqrt(b)
            s=np.hypot(b,np.linalg.norm(a))
            K=np.exp((b*b/s)*(A@A.T)+(b/s)*(u@a)-b)
            tilted=P*np.exp(u@a-(s-b))
            assert np.all(tilted<=K+2.e-12)
            assert np.sum(H*K)<=np.sum(H*P)*(1+2.e-12)
            cnt["conditional_psd_tests"]+=1


def quadratic(cnt):
    rng=np.random.default_rng(20261227)
    for n in range(1,11):
        signs=np.array(list(product([1,-1],repeat=n)))
        for _ in range(40):
            T=rng.normal(size=(n,n))
            A=T.T@T
            l=.24/np.linalg.norm(A,2)
            s=np.sum((signs@A)*signs,axis=1)
            det=-.5*np.linalg.slogdet(np.eye(n)-2*l*A)[1]
            assert np.log(np.exp(l*s).mean())<=det+1.e-12
            assert det<=2*l*np.trace(A)+1.e-12
            cnt["rademacher_quadratics"]+=1
            cnt["sign_vectors"]+=len(s)
    # Identical one-dimensional signs with no joint sub-Gaussian proxy 1.
    u=np.ones(10)/np.sqrt(10)
    A=np.outer(u,u)
    assert .2*np.sum(A)>-.5*np.linalg.slogdet(np.eye(10)-.4*A)[1]
    cnt["coordinate_only_counterexamples"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    finite_cycles(cnt)
    conditional(cnt)
    quadratic(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite matrix and discrete probability tests only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

