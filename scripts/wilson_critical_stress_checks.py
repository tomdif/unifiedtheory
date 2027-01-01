"""Conditional Gaussian pair signs and sitewise Wilson stress tests."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_critical_stress_checks.json"


def mult(p,q):
    x=p[1:]
    y=q[1:]
    return np.r_[p[0]*q[0]-x@y,p[0]*y+q[0]*x+np.cross(x,y)]


def conj(p):
    return np.r_[p[0],-p[1:]]


def run(cnt):
    rng=np.random.default_rng(81387)
    base=np.eye(4)
    precision=np.array([[6.,-1.],[-1.,6.]])
    R=precision/np.sqrt(6.)
    assert np.allclose(R@np.linalg.inv(precision)@R.T,precision/6.)
    cnt["ordered_signs"]=0
    for n in range(164):
        a,m,k=rng.normal(size=(3,4))
        a/=np.linalg.norm(a)
        m/=np.linalg.norm(m)
        k/=np.linalg.norm(k)
        v=mult(a,conj(m))
        u=mult(conj(a),m)
        for p in (a,m):
            t=mult(mult(conj(p),v),p)
            assert np.allclose(u[1:],-t[1:])
        assert np.allclose(mult(mult(a,k),conj(mult(m,k))),v)
        cnt["link_frame_changes"]+=1
        z=rng.normal(size=(4,2,3))
        if n%2:
            z[:,1,:]=z[:,0,:]
        x=rng.normal(size=(4,4))
        J=x+x.T
        T=z.mean(axis=1)
        d=(z*z).sum(axis=2).mean(axis=1)
        G=T@T.T
        G[np.diag_indices(4)]=d
        assert np.linalg.eigvalsh(G).min()>-1.e-12
        lhs=0.
        corr=0.
        for i in range(4):
            for j in range(4):
                if i==j:
                    continue
                lhs+=d[i]*J[j,j]/3.
                for a,s in enumerate((1,-1)):
                    for b,t in enumerate((1,-1)):
                        v=(t*base[j]-s*base[i])/2
                        C=s*t*(z[i,a]@z[j,b])/6
                        lhs+=C*v@J@v
                        corr+=C*(J[i,i]+J[j,j])/4
                        cnt["ordered_signs"]+=1
        rhs=(G.trace()*J.trace()-(G@J).trace())/3
        assert abs(lhs-corr-rhs)<2.e-12
        if n%2:
            assert abs(corr)<2.e-13
            cnt["zero_longitudinal_difference"]+=1
        else:
            cnt["diagonal_row_subtraction"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    run(cnt)
    s=json.dumps({"counts":cnt, "scope":"Local orientation algebra, conditional Gaussian and quaternion checks."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

