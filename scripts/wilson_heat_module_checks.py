"""Test the heat approximation, trace splitting and tensor comparison in finite models."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_heat_module_checks.json"


def random_projector(rng,d,k):
    U=np.linalg.qr(rng.standard_normal((d,k)),mode="reduced")[0]
    return U@U.T


def psd(a):
    assert np.max(abs(a-a.T))<1.e-9
    assert np.linalg.eigvalsh(a)[0]>-1.e-9


def tensors(cnt,rng):
    for d in [2,3,4,5]:
        for seed in range(5):
            mats=[random_projector(rng,d,1+(j%(d-1))) for j in range(4)]
            one=sum(mats)
            lam=np.linalg.eigvalsh(one)[0]
            for r in [1,2,3]:
                H=np.zeros((d**r,d**r))
                for C in mats:
                    T=np.eye(1)
                    for _ in range(r):
                        T=np.kron(T,np.eye(d)-C)
                    D=np.eye(d**r)-T
                    E=np.kron(C,np.eye(d**(r-1)))
                    psd(D-E)
                    assert np.max(abs(D@D-D))<1.e-10
                    H+=D
                    cnt["tensor projector inclusions"]+=1
                psd(H-lam*np.eye(d**r))
                psd(H@H-lam*H)
                cnt["tensor rate comparisons"]+=1


def regression(cnt,rng):
    # A Gaussian precision perturbed around the identity with added noisy low coordinates.
    for m in (21,101,5001):
        for n in (2,4,8,16):
            d=32
            k=m**(-.02)
            lambdas=3*(np.pi*np.arange(1,d+1)/m)**2
            J=k*lambdas/(k+lambdas)
            G=rng.standard_normal((d,d))
            G=G+G.T
            H=np.eye(d)+G/(3*np.linalg.norm(G))
            C=np.linalg.inv(H)
            P=np.eye(d)[:n,:]
            A=np.linalg.inv(np.eye(n)/n**2+P@C@P.T)
            post=C-C@P.T@A@P@C
            assert np.max(np.abs(post-np.linalg.inv(H+n*n*P.T@P)))<1.e-11
            U=np.diag(J**(-.5))
            psd((2*m*m/n**2+2/k)*np.eye(d)-U@post@U)
            cnt["low observation inequalities"]+=1


def trace_test(cnt,rng):
    for d in (4,8,16,32):
        for L in (2,7,21):
            U=rng.standard_normal((d,L))
            G=rng.standard_normal((d,d))
            A=G@G.T/d
            Q=U@U.T/L
            E=lambda X,Y: np.sum(X*Y)/L
            for r in (1,d//2,d-1,d):
                R=np.diag((np.arange(d)<r).astype(float))
                V=R@U
                W=U-V
                assert np.isclose(E(U,A@V),np.trace(Q@A@R),rtol=1.e-12,atol=1.e-11)
                assert np.isclose(E(V,A@V),np.trace(Q@R@A@R),rtol=1.e-12,atol=1.e-11)
                assert np.isclose(E(W,A@V),np.trace(Q@(np.eye(d)-R)@A@R),rtol=1.e-12,atol=1.e-11)
                cnt["trace decompositions"]+=1


def spectrum(cnt):
    stop=150
    rates=set()
    for q in product(range(13),repeat=4):
        e=sum(a*a for a in q)
        if e<=stop and q.count(0)<=1:
            rates.add(e)
    assert 3 in rates and 4 in rates
    occ={0}
    for r in range(stop+1):
        if r in occ:
            occ.update(r+a for a in rates if r+a<=stop)
    assert occ==set(range(6,stop+1))|{0,3,4}
    cnt["integer energy levels checked"]=stop+1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(281221)
    tensors(cnt,rng)
    regression(cnt,rng)
    trace_test(cnt,rng)
    spectrum(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite models and integer energy enumeration, no Wilson simulation"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

