"""Right-frame Levi-Civita derivatives and both gauge identities on projected fields."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from scipy.spatial.transform import Rotation
from scipy.linalg import solve
from wilson_spin_expansion_tests import links

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_vertical_bochner_tests.json"


def checks(cnt):
    rng=np.random.default_rng(7144)
    for n,d in ((3,2),(2,4)):
        S=links(n,d)
        m=n**d
        l=m*d
        x=np.tile(np.arange(m),d)
        y=S.ravel()
        R=Rotation.random(l,random_state=rng).as_matrix()
        i=np.arange(l)
        def Dmat(R):
            D=np.zeros((l,3,m,3))
            D[i,:,x,:]=np.eye(3)
            D[i,:,y,:]=-R
            return D.reshape(3*l,3*m)
        def term(R):
            # An equivariant field, deliberately not chosen as a gradient.
            # Use the skew extraction from a commutator of return paths.
            revol=[]
            for k in range(d):
                p=np.broadcast_to(np.eye(3),(m,3,3))
                for j in range(n):
                    p=p@np.roll(R[k*m:(k+1)*m].reshape((n,)*d+(3,3)),
                                -j,axis=k).reshape(m,3,3)
                revol.append(p)
            c=np.roll(np.stack(revol),1,axis=0).reshape(l,3,3)
            a=c-c.transpose(0,2,1)
            raw=a[:,[2,0,1],[1,2,0]].ravel()
            D=Dmat(R)
            return raw-D@solve(D.T@D,D.T@raw,assume_a="pos")
        f=term(R)
        D=Dmat(R)
        B=np.zeros_like(D)
        for j in range(3*m):
            p=np.eye(3*m)[j].reshape(m,3)
            plus=p[x]+np.einsum("lij,lj->li",R,p[y])
            B[:,j]=np.cross(plus,f.reshape(l,3)).ravel()
        eps=1.e-5
        N=np.zeros((3*l,3*l))
        E=np.eye(3)
        for j in range(3*l):
            a,s=divmod(j,3)
            q=Rotation.from_rotvec(2*eps*E[s]).as_matrix()
            Rp,Rm=R.copy(),R.copy()
            Rp[a]=q@R[a]
            Rm[a]=q.T@R[a]
            N[:,j]=(term(Rp)-term(Rm))/(2*eps)
            N[3*a:3*a+3,j]-=np.cross(E[s],f.reshape(l,3)[a])
        assert np.linalg.norm(N-N.T)>1.e-3
        for C in (N,N.T):
            assert np.linalg.norm(C@D-B)<1.e-6
            cnt["gauge_derivative_columns"]+=len(B.T)
        assert np.linalg.norm(D.T@B-B.T@D)<1.e-10
        for k in (1,2,4,8,32):
            A=(np.eye(3*m)-np.linalg.matrix_power(np.eye(3*m)-D.T@D/16,k))@np.linalg.inv(D.T@D)
            W=B@A@D.T
            M=W+W.T-D@A@D.T@W
            assert np.linalg.norm(M-M.T)<1.e-10
            lhs=np.sum(M*N)
            rhs=2*np.trace(B.T@B@A)-np.trace(W@W)
            assert abs(lhs-rhs)<1.e-6
            cnt["vertical_trace_identities"]+=1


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

