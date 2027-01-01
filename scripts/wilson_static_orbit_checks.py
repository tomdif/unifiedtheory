"""Finite orbit tests, Chebyshev tail bounds and two-cut smoothing checks."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from flint import arb as A,ctx
from scipy.sparse import coo_matrix, eye
from scipy.sparse.linalg import spsolve

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_static_orbit_checks.json"


def tail(cnt):
    ctx.prec=192
    alpha=2/(1+(A.pi()/8).cos())
    assert 2*alpha-1>(A(39)/100).cosh()
    assert 4*513*(-256*A(39)/100).exp()<A(2)**(-132)
    assert 160*A.pi()**2 < 1600
    cnt['directed_margins']=3
    # Check the finite-degree profile filter at arbitrary real shifts.
    n=256
    m=4096
    grid=np.arange(m)/m
    def V(x):
        y=float(alpha)*(1+np.cos(2*np.pi*x))-1
        p=np.ones(len(y))
        q=y
        for j in range(2,n+1):
            p,q=q,2*y*q-p
        return 1+q
    mean=V(grid).mean()
    for z in (0.,1/13,1/57,-.0416):
        K=V(grid-z)/mean
        dist=abs((grid-z+.5)%1-.5)
        assert np.max(K[dist>=1/16])<2.**(-132)
        assert abs(K.mean()-1)<1e-10
        assert K.min()>-1e-40
        assert np.max(np.abs(np.fft.fft(K)[n+1:-n]/m))<1e-10
        cnt['profile_dft']+=m


def crossing(cnt,rng):
    # Small analogues, with the scaled level radius r = 1/(128 n^2).
    for n in (1,2,4,8):
        m=128*n*n*8
        grid=np.arange(m)/m
        for a in range(8):
            p=np.zeros(m)
            for k in range(1,n+1):
                p+=rng.normal()*np.cos(2*np.pi*k*grid)+rng.normal()*np.sin(2*np.pi*k*grid)
            p/=np.sqrt(np.mean(p*p))
            u=rng.uniform(.375,.625)
            w=8/m/128
            A=np.clip(np.minimum(
                np.maximum.reduce([np.roll(p,i) for i in range(-8,9)])-u,
                u-np.minimum.reduce([np.roll(p,i) for i in range(-8,9)]))/w,0,1)
            hits=np.flatnonzero(A)
            diff={int((x-y)%m) for x in hits for y in hits}
            assert len(diff)<=(2*n)**2*33
            assert sum(x not in diff for x in range(13*m//32,19*m//32+1))>m/16
            assert len(hits)>0
            cnt['level_differences']+=1

def rings(cnt,rng):
    # Complete finite scalar refresh matrices on binary positive transfer rings.
    # Root two sites and move by all translations. Tests use complex frequencies.
    for m in (8,12,16):
        labels=np.arange(2**m)
        sites=(labels[:,None]>>np.arange(m))%2
        T=np.array([[1.4,.85],[.85,1.8]])
        p=np.prod(T[sites,np.roll(sites,1,axis=1)],axis=1)
        p/=p.sum()
        L=eye(len(labels),format="csr")*0
        for i in range(m):
            jump=labels^(1<<i)
            q=p[jump]/(p+p[jump])
            L+=coo_matrix((np.r_[q,-q],(np.tile(labels,2),np.r_[labels,jump])),L.shape).tocsr()
        assert np.allclose(L@np.ones_like(p),0)
        f=rng.uniform(-1,1,(2,2))
        f=(f+f.T)/2
        # Endpoints at j and j+m/4, a translation of the centered convention.
        g=f[sites,np.roll(sites,-m//4,axis=1)]
        cov=(g[:,0]*p)@g-(p@g[:,0])**2
        assert min(cov[m//4:3*m//4+1])>=cov[m//2]-1e-12
        assert cov[m//2]>=-1e-12
        cnt['reflected_shifts']+=m//2+1
        G=np.fft.fft(g,axis=1)/m
        weights=p@(abs(G)**2)
        assert abs(weights.sum()-np.mean(p@(g*g)))<1e-10
        shifts=4*np.arange(1,m//8+1)
        s=2*(1-np.cos(2*np.pi*shifts[-1]/m))
        if m<=12:
            w=spsolve((L+s*eye(len(labels))).tocsc(),G)
        else:
            # Fixed-point inverse with positive uniformization, norm error
            # bounded by m/s * (m/(m+s))**260 at worst here.
            w=np.zeros_like(G)
            for i in range(260):
                w=(G+m*w-L@w)/(m+s)
        assert np.max(abs(G-L@w-s*w))<1e-9
        costs=np.real(p@(G.conj()*(L@w)))
        assert min(costs)>-1e-10
        for j in shifts:
            right=(np.roll(weights,j)+np.roll(weights,-j))/2
            assert np.all(costs<=right+1e-9)
            cnt['binary_refresh_frequencies']+=m


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(7141)
    tail(cnt)
    crossing(cnt,rng)
    rings(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"directional constants, trigonometric examples and complete small binary refresh chains only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

