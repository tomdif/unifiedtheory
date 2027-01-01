"""Divergence right inverse and exact dimension loss on synthetic connections."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from scipy.linalg import null_space, solve
from scipy.spatial.transform import Rotation

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_divergence_corrector_tests.json"


def divergence(cnt):
    rng=np.random.default_rng(8441)
    for n,d in ((3,3),(4,3),(3,4)):
        x=np.indices((n,)*d).reshape(d,-1).T
        a,i=np.where(x<n-1)
        b=a+n**(d-1-i)
        m=len(x)
        e=len(a)
        D=np.eye(m)[a]-np.eye(m)[b]
        # Cell divergence B^0 on full three-color pressures.
        B0=np.kron(n*D.T,np.eye(3))
        V=np.kron(null_space(np.ones((1,m))),np.eye(3))
        mu=np.kron(np.ones((1,m))/m,np.eye(3))
        T=(B0.T@V)@np.linalg.inv(V.T@B0@B0.T@V)
        one=np.eye(V.shape[1])
        assert np.linalg.norm(V.T@B0@T-one)<1.e-10
        for t in range(1,5):
            u=Rotation.from_rotvec((t*.1/n)*rng.normal(size=(e,3))).as_matrix()
            grad=np.zeros((e,3,m,3))
            grad[np.arange(e),:,a,:]=np.eye(3)
            grad[np.arange(e),:,b,:]=-u
            B=n*grad.reshape(3*e,3*m).T
            A=V.T@(B-B0)@T
            A2=A@A
            assert np.linalg.norm(A2,2)<.95
            Tp=solve((one-A2).T,(T@(one-A)).T).T
            assert np.linalg.norm(V.T@B@Tp-one)<1.e-10
            f=rng.normal(size=(3*e,12))
            corrected=f-Tp@(V.T@B@f)
            assert np.linalg.norm(V.T@B@corrected)<1.e-9
            keep=null_space(mu@B@corrected)
            y=corrected@keep
            assert 9<=keep.shape[1]<=12
            assert np.linalg.norm(B@y)<1.e-9
            assert np.linalg.svd(y,compute_uv=False)[-1]>1.e-5
            cnt["bounded_inverse_identity"]+=1
            cnt["exact_horizontal_directions"]+=y.shape[1]

def square(cnt):
    rng=np.random.default_rng(247222)
    for d in (3,4):
        for _ in range(50):
            p=rng.uniform(-np.pi,np.pi,size=d)
            g=np.exp(1j*p)-1
            P=np.kron(np.outer(g,g.conj())/np.vdot(g,g),np.eye(d))
            J=(-np.diag(np.exp(-1j*p))).ravel()[None,:]
            assert np.linalg.norm(J@P@J.conj().T-1)<1.e-13
            q=P@(rng.normal(size=d*d)+1j*rng.normal(size=d*d))
            W=rng.normal(size=d*d)+1j*rng.normal(size=d*d)
            R=rng.normal(size=1)+1j*rng.normal(size=1)
            U=P@W
            r=R-J@U
            V=P@J.conj().T@r
            assert np.linalg.norm(J@(-U-V)+R)<1.e-13
            for t in (1.,2.,11.,100.):
                a=1-1/t
                v=q+U+a*V
                norm2=lambda z:float(np.vdot(z,z).real)
                left=norm2(q)+2*np.vdot(q,W).real+(t-1)*norm2(J@q+R)
                right=norm2(v)+(t-1)*norm2(J@v)-norm2(U)+a*norm2(r)
                assert abs(left-right)<1e-9
                cnt["penalty_square_at_frequencies"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    divergence(cnt)
    square(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

