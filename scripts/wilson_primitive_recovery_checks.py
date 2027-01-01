"""Reconstruct a local primitive and remove its low field on explicit grids."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from wilson_smooth_shell_checks import filters
from wilson_second_price_checks import qmul, exp, log, inv, rot

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_primitive_recovery_checks.json"


def diff(x,d):
    return np.roll(x,-1,axis=d)-x


def adj(x,d):
    return np.roll(x,1,axis=d)-x


def curl(a):
    return np.array([[diff(a[j],i)-diff(a[i],j) for j in range(4)] for i in range(4)])


def dstar(phi):
    return np.array([sum(adj(phi[i,j],i) for i in range(4)) for j in range(4)])


def convolve(x,H):
    axes=tuple(range(x.ndim-5,x.ndim-1))
    y=np.fft.fftn(x,axes=axes)*H[...,None]
    z=np.fft.ifftn(y,axes=axes)
    assert np.max(abs(z.imag))<2e-11
    return z.real


def check(n,rng,cnt):
    shape=(n,)*4
    lam=sum(2-2*np.cos(p) for p in
            np.meshgrid(*([np.fft.fftfreq(n)*2*np.pi]*4),indexing="ij",sparse=True))
    W=rng.normal(size=(4,4,*shape,3))*.1
    a=dstar(W-W.swapaxes(0,1))
    assert np.max(abs(sum(adj(a[j],j) for j in range(4))))<3e-14
    M=list(filters(lam))[::3]
    phi=np.zeros_like(W)
    for j in range(4):
        # The equivalent kernel (M_j-M_{j+1})/lambda includes M_j.
        K=np.divide(M[j]-M[j+1],lam,out=np.zeros_like(lam),where=lam>0)
        phi+=convolve(curl(a),K)
        z=convolve(a,M[j+1])
        assert np.max(abs(dstar(phi)+z-a))<4e-12
        cnt["recovered_link_components"]+=a.size
    z=convolve(a,M[1])
    # Add a harmonic gradient for testing the role of the constant part
    # of the field on an open subbox.
    z+=rng.normal(size=(4,1,1,1,1,3))*.1
    zeta=np.zeros(shape+(3,))
    for pt in product(range(n),repeat=4):
        if not any(pt):
            continue
        k=max(i for i,w in enumerate(pt) if w)
        x=list(pt)
        x[k]-=1
        zeta[pt]=zeta[tuple(x)]+z[(k,*x)]
    curlsize=np.max(abs(curl(z)))
    for j in range(4):
        Ix=tuple(slice(n-1 if k==j else n) for k in range(4))
        dz=diff(zeta,j)[Ix]
        err=dz-z[j][Ix]
        assert np.max(abs(err))<=3*n*curlsize+1e-12
        if j==3:
            assert np.max(abs(err))<2e-14
        cnt["open_path_gradients"]+=int(dz.size/3)
        # Subtract the rotated link, not its original direction, before
        # bounding the change by the product with a vertex difference.
        u=zeta[Ix]
        b=a[j][Ix]
        E=np.maximum(np.linalg.norm(dz,axis=-1),1e-14)
        for g in (.06,.03,.015):
            l=exp(g*u)
            k=exp(g*(u+dz))
            result=log(qmul(qmul(l,exp(g*b)),inv(k)))/g
            linear=np.einsum("...ij,...j->...i",rot(l),b)-dz
            coef=np.linalg.norm(b,axis=-1)+np.linalg.norm(u,axis=-1)+E
            assert np.all(np.linalg.norm(result-linear,axis=-1)<=10*g*E*coef+1e-12)
            cnt["mixed_log_moves"]+=int(dz.size/3)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(35213)
    for n in (3,4,6,8):
        check(n,rng,cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite reconstruction and mixed log checks in double precision."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

