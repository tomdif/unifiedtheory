"""Independent split congruence and twisted heat trace tests."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
import math
from fractions import Fraction
from numpy.polynomial.legendre import leggauss
import mpmath as mp

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_affine_arm_checks.json"


def two_arm_factors(n):
    i=np.arange(n,dtype=float)
    d=i[:,None]-i
    def primitive(r):
        return (4/3)*np.maximum(r,0.)**1.5
    g=primitive(d+1)-2*primitive(d)+primitive(d-1)
    v,w=g.ravel(),g.T.ravel()
    a,b=v@v,v@w
    R=np.eye(n*n).reshape(n,n,-1).transpose(1,0,2).reshape(n*n,n*n)
    F=np.outer(v,v)+np.outer(w,w)
    return a,b,F,R


def positive_integral(n,sgn):
    # Independent of the cell antiderivative in two_arm_factors.
    # h breakpoints occur at images of cell endpoints. Integrate
    # the piecewise polynomial in h exactly, then quadrature in sqrt(s).
    ix=np.arange(n)[:,None]
    iz=ix.T
    nodes,weights=leggauss(23)
    cuts=sorted({math.sqrt(float(Fraction(p,q))) for q in range(1,n+1)
                 for p in range(q+1)})
    S=np.zeros((n*n,n*n))
    for lo,hi in zip(cuts,cuts[1:]):
        for u,wt in zip((lo+hi+(hi-lo)*nodes)/2,weights*(hi-lo)):
            s=sgn*u*u
            corners=np.arange(n+1)
            h=np.unique((corners[:,None]-s*corners).ravel())
            l,r=h[:-1],h[1:]
            zeta=(l+r)/2
            err=(r-l)/(2*math.sqrt(3))
            hpts=np.r_[zeta-err,zeta+err][:,None,None]
            wts=np.tile((r-l)/2,2)
            a=np.maximum(s*ix+min(s,0)+hpts,iz)
            b=np.minimum(s*ix+max(s,0)+hpts,iz+1)
            L=np.maximum(0,b-a).reshape(-1,n*n)/abs(s)
            G=(L.T*wts)@L
            S+=wt*G.reshape(n,n,n,n).transpose(0,2,1,3).reshape(n*n,n*n)
    # Slopes of absolute value above 1 follow by reversing the axes.
    return S+S.T


def line_checks(cnt):
    for n in (2,3,4,5,6):
        a,b,F,R=two_arm_factors(n)
        assert abs(b-16*n/9)<1e-13
        assert np.allclose(F@R,R@F,rtol=0,atol=1e-14)
        for sign,target in ((1,F),(-1,F@R)):
            G=positive_integral(n,sign)
            assert np.max(abs(G-target))<4e-11
            cnt['affine_integral_entries']+=G.size
        T=F@F/(a+b)**2
        assert T.min()>0
        ev=np.linalg.eigvalsh(T)
        lam=((a-b)/(a+b))**2
        assert np.allclose(ev,np.r_[np.zeros(n*n-2),lam,1],atol=3e-14)
        for k in (1,2,3,5,9,16,32):
            Tm=np.linalg.matrix_power(T,k)
            assert abs(np.trace(Tm)-1-lam**k)<1.e-12
            assert abs(np.trace(R@Tm)-1+lam**k)<1.e-12
            cnt['rank_two_power_pairs']+=1
    for n in (8,21,317,3900,100000,10**6):
        j=np.arange(1,n,dtype=float)
        # Stable second difference for d^(3/2).
        u,v,w=np.sqrt(j+1),np.sqrt(j),np.sqrt(j-1)
        f=(4/3)*(2/(u+w))*(1-j/((u+v)*(v+w)))
        b=16*n/9
        a=b+np.sum((n-j)*f*f)
        assert np.all(f+1.e-13>1/u)
        assert a>n/2*np.sum(1./(j[:n//2]+1))
        assert 4*a*b/(a+b)**2<=4*b/a
        cnt['cell_minorants']+=j.size


def rotor_checks(cnt):
    for n in (2,3,5):
        a,b,F,R=two_arm_factors(n)
        zeta=(a-b)/(a+b)
        for M in (4,6,8,12):
            U=np.roll(np.eye(M),M//2,axis=0)
            step=np.roll(np.eye(M),1,axis=0)
            D=2*np.eye(M)-step-step.T
            rho,V=np.linalg.eigh(D)
            for s in (.7,1.2,1.8):
                H=(V*np.exp(-s*(M/(2*math.pi))**2*rho))@V.T
                T=(np.kron(H,F)+np.kron(H@U,F@R))/(2*(a+b))
                RR=np.kron(np.eye(M),R)
                assert T.min()>0
                k=np.arange(M)
                raw=np.exp(-s*(M/math.pi*np.sin(k*math.pi/M))**2)
                lam=raw*zeta**(k%2)
                vals=np.linalg.eigvalsh(T)
                assert np.max(abs(vals[:-M]))<3.e-14
                assert np.max(abs(vals[-M:]-np.sort(lam)))<3.e-14
                for j in range(M):
                    v=np.exp(2j*math.pi*k*j/M)/math.sqrt(M)
                    Q=np.kron(v[:,None],np.eye(n*n))
                    mat=Q.T.conj()@T@Q
                    assert np.linalg.norm(R@mat-(-1)**j*mat)<1.e-14
                    assert abs(np.trace(mat)-lam[j])<1.e-14
                    cnt['momentum_parities']+=1
                for l in (1,2,4):
                    Tm=np.linalg.matrix_power(T,l)
                    for j in range(M):
                        A=Tm.reshape(M,n*n,M,n*n)
                        close=np.roll(A,j,axis=0).reshape(T.shape)
                        for power in (0,1):
                            Z=close.trace() if not power else np.sum(RR*close.T)
                            pred=np.sum(lam**l*(-1)**(k*power)*np.cos(2*math.pi*j*k/M))
                            assert Z>0 and abs(Z-pred)<3.e-14
                            cnt['translated_trace_values']+=1


def gaussian_checks(cnt):
    with mp.workdps(240):
        for q in (1,2,4,7,12,16,40,72,128,160):
            # At x=1/160 the parity cancellation costs about 171 digits.
            x=mp.mpf(1)/q
            r=mp.pi**2/x
            K=int(mp.sqrt(570/x))+2
            z=1+2*mp.fsum(mp.exp(-x*k*k) for k in range(1,K))
            j=1+2*mp.fsum((-1)**k*mp.exp(-x*k*k) for k in range(1,K))
            p=2*mp.sqrt(mp.pi/x)*mp.fsum(mp.exp(-r*(n+mp.mpf('.5'))**2)
                                         for n in range(30))
            assert abs(j/p-1)<mp.mpf('1e-54')
            assert 0<j<3*mp.sqrt(mp.pi/x)*mp.exp(-r/4)
            assert 1<z<1+mp.sqrt(mp.pi/x)
            cnt['gaussian_periodizations']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    line_checks(cnt)
    rotor_checks(cnt)
    gaussian_checks(cnt)
    s=json.dumps({"counts":cnt, "scope":"abstract nonnegative congruences and a circle model, no Wilson estimate"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

