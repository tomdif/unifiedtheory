"""Wilson one-crossing projections, shifted pins and Gaussian calibrations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from math import cosh, log, sinh
from numpy.polynomial.hermite_e import hermegauss


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_midpoint_transfer_checks.json"


def gaussian(cnt):
    for z in (0., .02, .2, log(2.), 1., 1.8, 4.):
        for n in (2,3,5,11,24,80):
            h=z/n
            b=1.94
            N=3*n
            i=np.arange(1,N)[:,None]
            j=np.arange(1,N)[None,:]
            u=np.minimum(i,j)
            v=N-np.maximum(i,j)
            if z:
                C=np.sinh(h*u)*np.sinh(h*v)/(b*sinh(h)*sinh(3*z))
            else:
                C=u*v/(N*b)
            Q=2*cosh(h)*np.eye(N-1)-np.eye(N-1,k=1)-np.eye(N-1,k=-1)
            assert np.max(np.abs(Q@C*b-np.eye(N-1)))<2.e-12
            corr=C[n-1,2*n-1]/np.sqrt(C[n-1,n-1]*C[2*n-1,2*n-1])
            assert abs(corr-.5/cosh(z))<1.e-13
            k=np.arange(n-1,2*n-1)
            s2=(C[k,k]+2*C[k,k+1]+C[k+1,k+1])/4
            upper=np.prod(1/(1+1/(2*b*s2)))
            assert upper>=corr-1.e-13
            if not z:
                assert np.allclose(b*s2,(k+1.5)*(N-k-1.5)/N-.25,atol=1.e-12,rtol=1.e-13)
            cnt["strip_inverses"]+=1
        t=np.linspace(1.,2.,4097)
        if z:
            a=z*(1/np.tanh(z*t)+1/np.tanh(z*(3-t)))
        else:
            a=1/t+1/(3-t)
        integral=(a[0]+a[-1]+4*a[1:-1:2].sum()+2*a[2:-1:2].sum())/(3*4096)
        assert abs(integral-2*log(2*cosh(z)))<2.e-12
        cnt["profile_integrals"]+=1


def model(rng,cnt):
    # Independent finite priors on two sets of unit quaternions
    # in a complex plane. Extra noise directions integrate to one.
    w,weight=hermegauss(60)
    W=np.array(np.meshgrid(w,w)).reshape(2,-1).T
    wt=np.outer(weight,weight).ravel()/(2*np.pi)
    for it in range(28):
        n=5+it%3
        theta=rng.uniform(-np.pi,np.pi,2*n)
        X,Y=np.split(np.column_stack([np.cos(theta),np.sin(theta)]),2)
        h,k=np.exp(rng.uniform(-2,2,(2,n)))
        b=(.035,.125,.25,.48)[it%4]
        prob=np.outer(h,k)*np.exp(b*X@Y.T)
        prob/=prob.sum()
        f=rng.uniform(-1,1,n)
        f-=prob.sum(axis=1)@f
        A=prob.sum(axis=1)@(f**2)
        p=f@prob/prob.sum(axis=0)
        B=prob.sum(axis=0)@(p**2)
        M=(X[:,None]+Y[None,:])/2
        Z=M.reshape(-1,1,2)+W[None]/(2*np.sqrt(b))
        L=h*np.exp(2*b*Z@X.T)
        L/=L.sum(axis=2,keepdims=True)
        g=L@f
        G=g@wt
        grad=2*np.sqrt(b)*(g*wt)@W
        C=prob.ravel()@((g*g)@wt)
        R=prob.ravel()@(G**2)
        H=prob.ravel()@np.sum(grad**2,axis=1)
        assert abs(f@prob@p-B)<1.e-12
        assert abs(prob.ravel()@G)<1.e-10
        assert abs(f@(G.reshape(n,n)*prob).sum(axis=1)-C)<1.e-10
        assert abs((G.reshape(n,n)*prob).sum(axis=0)@p-B)<1.e-10
        assert R>=B-1.e-10 and (R-B)*(A-B)>=(C-B)**2-1.e-10
        assert H/(4*b)<=C-R+1.e-10 and R>0
        assert B*(1+H/(2*b*R))**2<=A+1.e-9
        for price in (0.,.01,1.,3.,33.):
            q=1/(1+price/(2*b))**2
            if price:
                assert B<=q*A+(1-q)*(R-H/price)+1.e-9
                cnt["signed_error_tests"]+=1
        cnt["asymmetric_quaternion_pairs"]+=1

def mirror(rng,cnt):
    for it in range(96):
        n=2+it%7
        B=rng.uniform(.01,1,(n,n))+np.eye(n)*(.2+it%6)
        T=B@B.T
        T/=np.linalg.eigvalsh(T)[-1]
        K=6+it%9
        d=1+it%3
        r=rng.integers(1,K-d)
        f=rng.uniform(-1,1,n)
        for lags in (1,2):
            U=T if lags==1 else T@T
            powers=[np.linalg.matrix_power(U,int(j)) for j in range(2*K+1)]
            def forecast(length):
                return (powers[r]*f)@powers[length-r]/powers[length]
            long,same,short=[forecast(t) for t in (K+d,K,K-d)]
            law=(powers[K][:,:,None]*powers[d][None,:,:]
                 *powers[K-d][:,None,:])/np.trace(powers[2*K])
            assert abs(law.sum()-1)<1.e-12
            wt=law.sum(axis=1)
            c=np.sum(same**2*law.sum(axis=2))
            a=np.sum(long**2*wt)
            b=np.sum(short**2*wt)
            gain=np.sum((short[:,None,:]-same[:,:,None])**2*law)
            loss=np.sum((long[:,None,:]-same[:,:,None])**2*law)
            assert abs(np.sum(long*short*wt)-c)<1.e-12
            assert abs(a+loss-c)<1.e-12 and abs(c+gain-b)<1.e-12
            assert c*c<=a*b+1.e-12 and loss<=gain+1.e-12
            cnt["shifted_pin_comparisons"]+=1



def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(294514)
    gaussian(cnt)
    model(rng,cnt)
    mirror(rng,cnt)
    s=json.dumps({"counts":cnt, "scope":"Gaussian, finite quaternion and finite transfer tests only. No scaled Wilson inequality certified."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

