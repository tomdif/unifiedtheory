"""Finite affinity, conditioning, signed trace and neutral projection diagnostics."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_klein_affinity_checks.json"


def MI(p):
    p=p/p.sum()
    den=p.sum(axis=1,keepdims=True)*p.sum(axis=0,keepdims=True)
    return (p*np.log(p/den)).sum()


def F(p,q):
    return np.sqrt(p*q).sum()


def experiment(rng,d,cnt):
    a=rng.random((4,d,d))**5+1e-3
    w=rng.random(4)
    w=w/w.sum()
    p=np.zeros((d*d,d*d))
    mean_c=mean_i=0
    R=np.arange(d*d).reshape(d,d).T.flatten()
    for z,x in zip(w,a):
        x=x/x.sum()
        H=np.sqrt(x)
        pp=np.kron(x,x)
        C=F(pp,pp[:,R])
        s=np.linalg.svd(H,compute_uv=False)
        assert abs((s**4).sum()-C)<1e-12
        assert abs(MI(pp)-2*MI(x))<1e-12
        assert np.exp(-2*MI(x))<=C+1e-12
        assert all(s[:k].dot(s[:k])**2<=k*C+1e-12 for k in range(1,d+1))
        p+=z*pp
        mean_c+=z*C
        mean_i+=2*z*MI(x)
        cnt["paired_square_root_kernels"]+=1
    f=F(p,p[:,R])
    assert f+1e-12>=mean_c>=np.exp(-mean_i)-1e-12
    ov=np.minimum(p,p[:,R]).sum()
    assert f*f<=ov*(2-ov)+1e-12
    cnt["forgetting_walls"]+=1


def trace(rng,d,cnt):
    m=d*d
    R=np.arange(m).reshape(d,d).T.flatten()
    S=np.arange(m).reshape(d,d)[::-1,::-1].flatten()
    A=rng.random((m,2*m))**7+1e-4
    T=A@A.T
    T+=T[R][:,R]
    T+=T[S][:,S]
    e,v=np.linalg.eigh(T)
    T/=e[-1]
    v=np.abs(v[:,-1])
    P=(np.identity(m)+np.identity(m)[S])/2
    old=old2=0
    V=np.identity(m)
    for _ in range(6):
        V=V@T
        p=V*np.outer(v,v)
        f=F(p,p[:,R])
        assert f+1e-12>=old
        old=f
        A=V@P
        q=A*np.outer(v,v)
        f2=F(q,q[:,R])
        assert f2+1e-12>=max(f,old2)
        old2=f2
        Y=V@V
        assert f*f<=np.trace(Y[R])+1e-12
        assert f2*f2<=np.trace((Y@P)[R])+1e-12
        assert abs(np.trace((Y@P)[R])-np.sum(A*A[:,R]))<1e-12
        thermal=V*V/np.trace(Y)
        assert abs(F(thermal,thermal[:,R])-np.trace(Y[R])/np.trace(Y))<1e-12
        assert MI(p)<=np.log(np.trace(Y))+1e-12
        cnt["stationary_thermal_tests"]+=1


def test(cnt):
    rng=np.random.default_rng(20261228)
    for d in (2,3,4,5):
        for _ in range(50):
            experiment(rng,d,cnt)
            trace(rng,d,cnt)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    test(cnt)
    s=json.dumps({"counts":cnt, "scope":"floating tests on finite positive kernels with reflection and one commuting bit"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

