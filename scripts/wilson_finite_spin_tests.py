"""Finite spin projection, correction support and quantitative power budgets."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_finite_spin_tests.json"


def test(cnt):
    rng=np.random.default_rng(9025)
    for d,m in ((3,5),(4,5),(4,6)):
        N=m**d
        p=2*np.pi*np.indices((m,)*d).reshape(d,-1).T/m
        g=np.exp(1j*p)-1
        w=np.sum(abs(g)**2,axis=1)
        den=np.where(w>0,w,1.)
        P=g[:,:,None]*g.conj()[:,None,:]/den[:,None,None]
        J=lambda y:-np.sum((1+g.conj())*np.diagonal(y,axis1=1,axis2=2),axis=1)
        def Js(u):
            return -np.eye(d)[None,:,:]*((1+g)*u[:,None])[:,:,None]
        def norm2(a):
            return np.sum(abs(a)**2).real
        for j in (1,2,4,9,16):
            s=(1-w/16)**j
            l=(1-s)/den
            x=rng.normal(size=(N,d))+1j*rng.normal(size=(N,d))
            q=-g[:,:,None]*x[:,None,:]
            W=rng.normal(size=(N,d,d))+1j*rng.normal(size=(N,d,d))
            e=rng.normal(size=N)/100
            R=-J(q)+e
            U=(1-s)[:,None,None]*(P@W)
            r=R-J(U)
            V=(1-s)[:,None,None]*(P@Js(r))
            assert np.linalg.norm(J(V)-(1-s)*r)<1.e-11
            assert abs(norm2(V)-norm2((1-s)*r))<1.e-8
            lhs=norm2(q+U)
            rhs=norm2(q+U+V)+norm2(r)-norm2(s*r)-2*np.vdot(e,(1-s)*r).real
            assert abs(lhs-rhs)<1e-8
            cnt["exact_finite_penalty_squares"]+=1
            Y=rng.normal(size=(N,d))
            xcorr=x-l[:,None]*np.sum(g.conj()[:,:,None]*(W+Js(r)),axis=1)+Y
            Yd=-g[:,:,None]*Y[:,None,:]
            assert np.linalg.norm(q+U+V+Yd+g[:,:,None]*xcorr[:,None,:])<1e-10
            assert abs(norm2(q+U+V)+2*np.vdot(q,Yd).real-
                       (norm2(q+U+V+Yd)-norm2(Yd)-2*np.vdot(U+V,Yd).real))<1e-8
            cnt["reconstructed_spatial_potentials"]+=1

def powers(cnt):
    n=Q(1,20000)
    A=Q(1,10**7)
    assert 8*n-Q(1,1000)<-n
    assert -100+1+4*A+12*n<-n
    assert n/200==Q(1,4000000)
    assert 2*Q(1,10000000)<n/200
    cnt["rational_budgets"]+=4
    for n in (5,10,20,45,71):
        t=np.arange(1,n+1)
        u=np.sin(np.pi*t/(n+1))
        lam=np.sum(np.diff(np.r_[0.,u,0.])**2)/np.sum(u**2)
        assert abs(lam-4*np.sin(np.pi/(2*n+2))**2)<1e-13
        cnt["zero_extension_sine_checks"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    test(cnt)
    powers(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

