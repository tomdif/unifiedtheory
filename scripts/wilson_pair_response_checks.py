"""Check pair modulation before combining energies, on small refresh chains and continuous spectra."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.sparse import coo_matrix,eye
from scipy.stats import binom
from fractions import Fraction as F
from flint import arb as A,ctx

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_pair_response_checks.json"


def binary(m,cnt,rng):
    X=np.arange(2**m)
    Y=(X[:,None]>>np.arange(m))%2
    T=np.array([[1.41,.41],[.41,.92]])
    Q=np.prod(T[Y,np.roll(Y,1,axis=1)],axis=1)
    Q/=sum(Q)
    L=eye(len(X),format="csr")*0
    for j in range(m):
        Yp=X^(1<<j)
        e=Q[Yp]/(Q+Q[Yp])
        L+=coo_matrix((np.r_[e,-e],(np.tile(X,2),np.r_[X,Yp])),L.shape).tocsr()
    f=rng.uniform(-1,1,(2,2))
    F=f[Y,np.roll(Y,-1,axis=1)]
    Z=2*Y[:,0]+Y[:,m//2]
    def v(col):
        return np.bincount(Z,weights=Q*col)/np.bincount(Z,weights=Q)
    def basis(col):
        return np.fft.fft(v(col)[2*Y+np.roll(Y,-m//2,axis=1)],axis=1)/m
    K=basis(F[:,1])
    G=basis(F[:,2])
    # Reflection is about tick zero. Disjoint reflected events and exact
    # conditioning on both endpoints give the same Gram matrix.
    for i in (1,2):
        for j in (1,2):
            left=Q@(f[Y[:,-i],Y[:,-1-i]]*F[:,j])
            right=Q@(v(F[:,i])[Z]*v(F[:,j])[Z])
            assert abs(left-right)<1.e-11
            cnt['reflected_predictions']+=1
    for h in range(2,m//2+1,2):
        s=2*(1-np.cos(2*np.pi*h/m))
        w=np.zeros_like(K)
        for _ in range(360):
            w=(K+m*w-L@w)/(m+s)
        assert np.max(abs(K-L@w-s*w))<1e-10
        loss=np.real(Q@(K.conj()*(L@w)))
        assert loss.min()>-1.e-12
        for j in range(m):
            kp,km=(j+h)%m,(j-h)%m
            # Optimize any real multiple of the second reading.
            E=lambda x: Q@(abs(x)**2)
            D=E(G[:,kp])+E(G[:,km])
            b=0 if D<1.e-16 else np.real(Q@(K[:,km].conj()*G[:,km]
                                              -K[:,kp].conj()*G[:,kp]))/D
            upper=(E(K[:,kp]+b*G[:,kp])+E(K[:,km]-b*G[:,km]))/2
            assert upper>=loss[j]-5.e-12
            cnt['shifted_resolvents']+=1

def mixture(cnt):
    hm=lambda x,y: 2*x*y/(x+y)
    p=lambda e,x: e/(e*e+x*x)
    # A single weight after mixing can be strictly worse than the target.
    for E in (F(1,5),F(3,4)):
        for q in (F(2,3),F(11,5)):
            for x in (F(1,8),F(4,3)):
                a,b=p(E,x+q),p(E,x-q)
                c,d=p(3*E,x+q),p(3*E,x-q)
                saving=hm(a+c,b+d)-hm(a,b)-hm(c,d)
                assert saving==2*(a*d-b*c)**2/((a+b)*(c+d)*(a+b+c+d))>0
                assert hm(a,b)==E/(E*E+q*q+x*x)
                cnt['strict_harmonic_mixtures']+=1

def test_limit(cnt):
    ctx.prec=192
    a,b,q=A(1)/4,A(3)/4,A(5)/4
    def I(x):
        return ((b/x).atan()-(a/x).atan())/x
    assert (b.atan()-a.atan())>0
    assert A(31)/24==q**2-(a*a+a*b+b*b)/3 or (q**2-(a*a+a*b+b*b)/3-A(31)/24).contains(0)
    assert ((b/q).atan()-(a/q).atan())/(q*(1/a-1/b))<A(11)/100
    assert I((A(31)/24+q*q).sqrt())/I((A(31)/24).sqrt())<A(1)/2
    cnt['interval_bounds']=3
    for q in (.6,1.25,4.):
        for e in (.15,.4,1.,7.):
            for t in (.5,1.,3.):
                I=quad(lambda x:e/(e**2+x*x+q**2),0,np.inf)[0]
                J=quad(lambda x:e/(e**2+x*x+q**2),0,np.inf,
                       weight="cos",wvar=t,epsabs=1.e-10)[0]
                c=np.hypot(e,q)
                assert abs(2*I/np.pi-e/c)<1.e-9
                assert abs(2*(I-J)/np.pi-e/c*(1-np.exp(-t*c)))<1.e-9
                cnt['cauchy_integrals']+=2
            for x in (-q,-1.65,0.,.35,q):
                target=2*x*q/(e*e+x*x+q*q)
                errs=[]
                u=np.exp(-e)
                for n in (8,32,128,512,16384):
                    k=np.arange(1,n+1)
                    approx=binom.pmf(k,n,u)@(2*x*q/(np.log(k/n)**2+x*x+q*q))
                    errs.append(abs(approx-target))
                    assert abs(approx)<1+1.e-9
                    cnt['polynomial_separations']+=1
                assert errs[-1]<.01


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(44913)
    for m in (8,10,12):
        binary(m,cnt,rng)
    mixture(cnt)
    test_limit(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact harmonic means, finite normalizations, small positive transfers and analytic quadrature checks only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

