"""Wilson frame visits, cutoff exponents and split Hodge identities."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as F
from wilson_paired_gauge_checks import check, quat, conj, rot
from itertools import combinations

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_rooted_frame_checks.json"


def visits(cnt):
    for r in [3*2**i for i in range(9)]:
        for m in [2*r-1,4*r-1,r//2*2+1]:
            n=2*r-1
            lo=min(-n//2,-m//2)
            hi=max(n//2,m//2)
            # Exact unoriented probability of crossing the unit edge at u.
            s=F(0)
            length=F(0)
            for u in range(lo,hi):
                a=F(max(0,min(n,u+n//2+1)),n)
                b=F(max(0,min(m,u+m//2+1)),m)
                v=a+b-2*a*b
                assert 0<=v<=1
                s+=v*v
                length+=v
            for j in range(4):
                sq=s/(m**j*n**(3-j))
                assert sq<=length/(r**3)<=F(4,r**2)
                cnt['exact_axis_visit_bounds']+=1


def frame(cnt,rng):
    def units(shape):
        x=rng.normal(size=shape+(4,))
        return x/np.linalg.norm(x,axis=-1,keepdims=True)

    for _ in range(16):
        u=units((6,1))
        v=units((1,25))
        a=units((6,25))
        # Random words with shared terminals. The interior factors have cancelled.
        b=quat(quat(u,a),conj(v))
        R=lambda z: quat(z,conj(z[0:1])).mean(axis=1)
        check(R(b),quat(quat(u[:,0,:],R(a)),conj(u[0,0])))
        x=units((6,))
        y=quat(quat(u[:,0],x),conj(u[:,0]))
        p=lambda z: conj(R(z))/np.linalg.norm(R(z),axis=1,keepdims=True)
        check(rot(p(b),y[:,1:]),rot(u[0,0],rot(p(a),x[:,1:])))
        cnt['random_quaternion_target_averages']+=1


def split(cnt,rng):
    for n in (4,5,6,8):
        shape=(n,)*4
        d=lambda v,j: np.roll(v,-1,axis=j)-v
        a=lambda v,j: np.roll(v,1,axis=j)-v
        def cur(v):
            return {(i,j):d(v[...,j],i)-d(v[...,i],j) for i,j in combinations(range(4),2)}

        def adj(f):
            z=np.zeros(shape+(4,))
            for (i,j),u in f.items():
                z[...,i]-=a(u,j)
                z[...,j]+=a(u,i)
            return z

        def H(v):
            z=sum(a(v[...,i],i) for i in range(4))
            return np.stack([d(z,i) for i in range(4)],-1)

        for _ in range(5):
            u=rng.normal(size=shape+(4,))
            lap=sum(a(d(u,i),i) for i in range(4))
            curl=cur(u)
            J=adj(curl)
            check(H(u)+J,lap)
            s,t=[rng.normal(size=shape)/n**2 for _ in range(2)]
            axes=tuple(range(4))
            def conv(k,x):
                q=np.fft.fftn(k)
                if x.ndim==5:
                    q=q[...,None]
                return np.fft.ifftn(q*np.fft.fftn(x,axes=axes),axes=axes).real
            f={k:v+0.001*rng.normal(size=v.shape) for k,v in curl.items()}
            j=J+0.001*rng.normal(size=u.shape)
            B=adj({k:conv(t-s,x) for k,x in f.items()})
            psi=u-conv(t,lap)
            error=conv(s,J-j)+conv(t-s,J-adj(f))
            check(H(conv(t,u))+conv(s,j)+B+psi+error,u)
            cnt['four_dimensional_perturbed_splits']+=1


def exponents(cnt):
    for i in range(1,1000):
        v=F(1,2)+F(i,6000)
        e=(F(2,3)-v)/100
        S=F(1,6)
        T=F(1,3)
        g=-F(1,2)
        h=-F(2,3)+4*e
        assert max(g+e+(-F(1,2)+e)*T,2*(g+e)+T,
                   g+e-S,2*(g+e)+2*S)<h
        assert max(-S,g+e+T)-h<-g-e
        assert max(v+h,g+e+T,g+e+2*S)+e/2<-e
        assert max(h-g,g-e+max(e/2+S,-g))<=-e
        cnt['exact_two_radius_power_choices']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(209731)
    visits(cnt)
    frame(cnt,rng)
    split(cnt,rng)
    exponents(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite checks only, no probability or continuum assertions"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

