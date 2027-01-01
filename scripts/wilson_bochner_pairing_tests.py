"""Finite Fourier and path tests for the integrated derivative pairing."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_bochner_pairing_tests.json"


def checks(cnt):
    rng=np.random.default_rng(9017)
    d,n=4,5
    m=n**d
    xs=np.indices((n,)*d).reshape(d,-1).T
    p=xs*(2*np.pi/n)
    g=np.exp(1j*p)-1
    w=np.sum(abs(g)**2,axis=1)
    W=np.where(w==0,1,w)[:,None,None]
    Q=g[:,:,None]*g.conj()[:,None,:]/W
    P=np.eye(d)[None,:,:]-Q
    # A deterministic link input and unrelated directions at each vertex.
    shape=(n,)*d+(d,3)
    X=rng.normal(size=shape)
    f=rng.normal(size=shape)
    axes=tuple(range(d))
    fft=lambda v:np.fft.fftn(v,axes=axes).reshape(m,d,3)
    def inv(a):
        r=np.fft.ifftn(a.reshape(shape),axes=axes)
        assert np.max(abs(r.imag))<1e-10
        return r.real
    score=inv(w[:,None,None]*(P@fft(X)))
    q=np.stack([f-np.roll(f,-1,axis=i) for i in range(d)])
    v=rng.normal(size=(d,3))
    for order in (1,2,7):
        L=np.sum([(1-w/16)**k for k in range(order)],axis=0)/16
        for k in range(d):
            s=(-2j*np.sin(p[:,k])*w*L**3)[:,None,None]*P
            t=s*w[:,None,None]
            kernel=np.fft.ifftn(t.reshape((n,)*d+(d,d)),axes=axes)
            assert np.max(abs(kernel.imag))<1e-10
            t0=kernel.real.reshape(m,d,d)
            assert np.linalg.norm(t0.sum(axis=0))<1e-12
            assert np.max(abs(t0[0].diagonal()))<1e-12
            assert np.max(abs(t@Q))+np.max(abs(Q@t))<1e-11
            cnt["double_transversality_and_centering"]+=1
            y=inv(t@fft(np.cross(X,v[k])))
            S=inv(t@fft(np.cross(score,v[k])))
            y1=inv(s@fft(np.cross(score,v[k])))
            assert np.linalg.norm(y-y1)<1e-9
            E=sum(np.sum(q[i]*(y-np.roll(y,-1,axis=i))) for i in range(d))
            assert abs(E-np.sum(f*S))<1.e-8
            cnt["score_difference_pairings"]+=1
            # Compute the longitudinal kernel in position space. Contract
            # its path sum against the input-dependent output coefficients.
            Qr=np.fft.ifftn(Q.reshape((n,)*d+(d,d)),axes=axes).real
            for order0 in (tuple(range(d)),(2,3,0,1)):
                error=np.zeros(d)
                for x,T in zip(xs,t0):
                    path=np.zeros(d,dtype=int)
                    value=np.zeros(d)
                    for i in order0:
                        delta=x[i] if x[i]<=n//2 else x[i]-n
                        while delta>0:
                            value+=Qr[tuple(path)+(i,)]
                            path[i]+=1
                            delta-=1
                        while delta<0:
                            path[i]-=1
                            value-=Qr[tuple(path)+(i,)]
                            delta+=1
                    assert np.all((path-x)%n==0)
                    error+=T@value
                assert np.linalg.norm(error)<1.e-11
                cnt["longitudinal_path_cancellations"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    checks(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

