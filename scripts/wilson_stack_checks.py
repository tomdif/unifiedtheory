"""Numerical checks of simultaneous plaquette inequalities and conditioning formulas."""
import argparse
from collections import Counter
import json
import numpy as np
from pathlib import Path
from scipy.special import ive, roots_chebyu

if not __debug__:
    raise RuntimeError("Assertions required")
OUT=Path(__file__).resolve().parents[1]/"data/wilson_stack_checks.json"


def fourier(c):
    x,w=roots_chebyu(320)
    w*=2/np.pi
    coeff=np.array([b for b in (.02,.1,.2,.37,.8,1.,2.,6.,12.,32.,128.,450.,900.)])
    prev=None
    scal=np.array([ive(k,coeff)/ive(1,coeff) for k in range(1,30)])
    assert np.all(np.diff(scal[1:])>0)
    for j,b in enumerate(coeff):
        weight=w*np.exp(-b*(1-x))
        W=weight.sum()
        assert abs(W*b/(2*ive(1,b))-1)<2e-11
        if prev is not None:
            assert W*b**1.5>=prev
        prev=W*b**1.5
        a,fn=np.zeros_like(x),np.ones_like(x)
        for d in range(1,30):
            val=weight@fn/(d*W)
            assert abs(scal[d-1,j]-val)<3e-11
            c["character_integrals"]+=1
            a,fn=fn,2*x*fn-a
        for r in np.linspace(.0001,.999,80):
            assert ive(1,r*b)/(r*ive(1,b)) < r**(-1.5)
            c["radial_comparisons"]+=1


def product_transfers(rng,c):
    # Finite quaternion group convolution with a noncommuting spatial weight.
    X=np.concatenate([np.eye(4),-np.eye(4)])
    def k(b):
        L=np.exp(-b*(1-X@X.T))
        return L/L[0].sum()
    for n in (2,3,4,5,8,17):
        for b in (.07,.9,2.5,6.):
            K=k(b)
            d=rng.uniform(.02,1.,64)
            # Diagonal center action (permutation on the 8x8 tensor square).
            flip=np.roll(np.arange(8),4)
            perm=(8*flip[:,None]+flip[None,:]).ravel()
            P=(np.eye(64)+np.eye(64)[perm])/2
            D=d[:,None]*P
            T=D@np.kron(K,K)@D.T
            varied=np.eye(64)
            T0=None
            for i in range(n):
                b1,b2=rng.uniform(.02,1.,2)*b
                A=D@np.kron(k(b1),k(b2))@D.T
                assert np.linalg.eigvalsh(T-A)[0]>-1e-12
                if T0 is not None and np.linalg.norm(T0@A-A@T0)>1e-7:
                    c["noncommuting_neighbors"]+=1
                T0=A
                varied=varied@A
                c["positive_compressions"]+=1
            num=np.trace(varied)
            den=np.trace(np.linalg.matrix_power(T,n))
            assert 0<num<den*(1+1e-10)
            c["periodic_trace_bounds"]+=1

def conditioning(rng,c):
    for n in (6,8,16,64):
        for _ in range(16):
            # Strong local Gaussian with arbitrary pin subset.
            R=np.eye(n)+rng.uniform(-.43,.43,n)*np.roll(np.eye(n),1,0)
            B=R.T@R+.25*np.eye(n)
            mu=rng.normal(size=n)
            cov=np.linalg.inv(B)
            I=np.sort(rng.choice(n, size=rng.integers(1,n), replace=False))
            F=np.setdiff1d(np.arange(n),I)
            CFF=cov[np.ix_(F,F)]
            vals=rng.normal(size=len(F))
            K=B[np.ix_(I,I)]
            source=-(B@mu)[I]+B[np.ix_(I,F)]@vals
            expected=mu[I]+cov[np.ix_(I,F)]@np.linalg.solve(CFF,vals-mu[F])
            assert np.max(abs(np.linalg.solve(K,-source)-expected))<2e-11
            c["Gaussian_conditionals"]+=1
            H=np.eye(len(I))-K/3.
            T=np.eye(len(I))
            P=T
            for j in range(1,180):
                P=P@H*(1-.5/j)
                T=T+P
            T=T/np.sqrt(3)
            E=T@K@T-np.eye(len(I))
            assert np.linalg.norm(E,ord=np.inf)<1e-11
            for x in rng.normal(size=(10,len(I))):
                z=np.linalg.solve(T,x)
                assert np.linalg.norm(z-T@K@x+E@z)<1e-10
                assert abs(x@K@x+2*x@source-z@z-z@E@z-2*z@T@source)<1e-10
                c["whitening_identities"]+=1


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    counts=Counter()
    rng=np.random.default_rng(272115)
    fourier(counts)
    product_transfers(rng,counts)
    conditioning(rng,counts)
    body=json.dumps(counts,sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=="__main__":
    main()
