"""Exercise Wilson thermal comparison algebra on finite positive transfers."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from flint import arb as A, ctx

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_thermal_rate_checks.json"


def budget(cnt):
    ctx.prec=192
    pi=A.pi()
    x=A(8698)/100000
    ell=20*pi/((1+2/(5*pi))*(1+pi**2/8))
    assert ell>A(2495)/100
    assert 2*(1+x*(ell/2).exp()).log()-(1+x).log()>A(199)/10
    cnt['arb_asymptotic']=2
    for m in (2000,5000,10000,1000000,10**10,2**64):
        theta=10*pi/m
        d=1-theta.cos()
        M=1/((m-1)*d)+1/(2*((2*d).sqrt()-d))
        j=1+(1+3/(theta/4).cos()**4).sqrt()
        rate=1/(M*(1+j*d*(A(m)**2)/1200))
        assert m*(1+rate).log()>24
        if m>=10000:
            assert 2*(1+x*((A(m)/2)*(1+rate).log()).exp()).log()-(1+x).log()>A(199)/10
        cnt['arb_finite_steps']+=1


def verify(T,m,f,cnt):
    r,U=np.linalg.eigh(T)
    r=r[::-1]; U=U[:,::-1]
    n=len(r)
    assert r.min()>0
    T=T/r[0]; r=r/r[0]
    trace=lambda k: np.sum(r**k)
    Z=trace(m)
    B=np.linalg.matrix_power(T,m-1)
    a=np.sqrt(np.diag(B))
    G=T*B/Z
    q=G.sum(axis=1)
    assert np.allclose(q,np.diag(B@T)/Z)
    f=f-q@f
    lag=np.array([f@(np.linalg.matrix_power(T,j)*np.linalg.matrix_power(T,m-j))@f/Z
                  for j in range(m)])
    fourier=np.fft.fft(lag)
    fmat=U.T@(f[:,None]*U)
    freqs=2*np.pi*np.arange(1,m//2+1)/m
    d=1-np.cos(freqs)
    A_m=1/((m-1)*d)+1/np.maximum(np.where(d<=.5,2*(np.sqrt(2*d)-d),1),1e-30)
    h=0.
    spec=np.zeros(len(d)+1)
    for i in range(n):
        for l in range(i,n):
            weight=(r[i]**m+(l!=i)*r[l]**m)*fmat[i,l]**2/Z
            if i==l or r[i]==r[l]:
                spec[0]+=m*weight
                continue
            t=r[l]/r[i]
            hm=(1-t)*(1-t**(m-1))/(1+t**m)
            K=(1-t)**2/((1-t)**2+2*t*d)
            assert (K<=A_m*hm+1e-12).all()
            h+=weight*hm
            b=(1+t)/(1-t)*(1-t**m)/(1+t**m)
            spec[0]+=weight*b
            spec[1:]+=weight*b*K
            cnt['pair_weights']+=len(d)
    assert abs(lag[0]-lag[1]-h)<1e-10
    assert np.allclose(fourier[:len(spec)],spec,atol=2e-11)
    assert (spec[1:]*lag[0]<=A_m*h*spec[0]+1e-10).all()
    cnt['fourier_sums']+=len(spec)

    V=U*r[None,:]**((m-1)/2)/a[:,None]
    W=V@V.T
    assert np.allclose(np.diag(W),1.)
    assert W.min()>=-1e-12
    assert np.allclose(W,B/np.outer(a,a))
    loss=(G*(1-W)).sum()
    upper=trace(m-1)-Z
    slack=np.sum(T*np.outer(a,a)*(1-W)**2)+trace(m-1)-a@T@a
    assert abs(upper-Z*loss-slack)<1e-11
    small=np.linalg.eigvalsh(np.diag(r**(m-1))-Z*V.T@(q[:,None]*V))
    assert small[0]>=-1e-11 and abs(small.sum()-upper)<1e-10
    cnt['row_Gram_and_deficit']+=1
    rates=np.linalg.eigvalsh(np.eye(n)-G/np.sqrt(np.outer(q,q)))
    for k in range(1,n):
        ell=rates[k]
        assert ell/(1+ell)*sum(r[k:]**(m-1))<=upper+2e-11
        cnt['exception_counts']+=1
    ell=rates[1]
    assert (Z-1)*(1+ell)<=trace(m-1)-1+2e-11
    for t in range(1,m):
        assert (Z-1)*(1+ell)**(m-t)<=trace(t)-1+2e-8
        cnt['excited_convexity']+=1


def check(cnt):
    budget(cnt)
    rng=np.random.default_rng(8011)
    for n in (2,3,4,8,17):
        for mode in range(4):
            X=rng.uniform(.2,1.2,(n,n))
            T=X@X.T/n
            T/=np.linalg.eigvalsh(T)[-1]
            if mode==0:
                T=(np.ones((n,n))/n+.8*np.eye(n))
            elif mode==1:
                T=.9999*np.eye(n)+.0001*T
            elif mode==2:
                T=.55*np.eye(n)+T
            else:
                T=T+.16*np.diag(rng.uniform(.1,1.,n))
            for m in (4,5,6,8,12,19,32):
                verify(T,m,rng.normal(size=n),cnt)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    check(cnt)
    s=json.dumps({"counts":cnt, "scope":"Arb for stated rate margins, finite positive matrices for thermal algebra, no measure bound"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

