"""Finite bracketing, heat trace, affine and kinetic splitting checks."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from scipy.spatial.transform import Rotation
from scipy.linalg import eigvalsh

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_mesoscopic_spectrum_tests.json"


def network(n,d,seed,scale,wrap):
    rng=np.random.default_rng(seed)
    x=np.indices((n,)*d).reshape(d,-1).T
    u,i=np.nonzero((x<n-1)|wrap)
    y=x[u].copy()
    y[np.arange(len(u)),i]=(y[np.arange(len(u)),i]+1)%n
    v=np.ravel_multi_index(y.T,(n,)*d)
    R=Rotation.from_rotvec(rng.normal(size=(len(u),3))*scale).as_matrix()
    D=np.zeros((len(u),3,len(x),3))
    D[np.arange(len(u)),:,u,:]=np.eye(3)
    D[np.arange(len(u)),:,v,:]-=R
    return x,u,v,i,R,D.reshape(3*len(u),3*len(x))


def brackets(cnt):
    for d,n in ((3,4),(3,5),(4,4)):
        for scale in (0.,0.2,1.5):
            x,u,v,i,R,D=network(n,d,n+10*d,scale,True)
            full=D.T@D
            tag=x//2
            if n==5:
                tag=np.minimum(tag,1)
            keep=np.all(tag[u]==tag[v],axis=1)
            mask=np.repeat(keep,3)
            denom=D[mask].T@D[mask]
            rows=np.flatnonzero(np.repeat(np.all(x%2==0,axis=1)&np.all(x<4,axis=1),3))
            dirichlet=full[np.ix_(rows,rows)]
            assert np.allclose(dirichlet,2*d*np.eye(len(rows)))
            w=eigvalsh(full)
            e=eigvalsh(denom)
            assert np.all(e<=w+1.e-10)
            assert np.all(w[:len(rows)]<=eigvalsh(dirichlet)+1.e-10)
            cnt["two_sided_eigenvalue_tests"]+=len(rows)
            cnt["neumann_eigenvalue_tests"]+=len(w)
            for t in (.1,1.,10.,100.):
                free=3*np.sum(np.exp(-4*t*np.sin(np.pi*np.arange(n)/n)**2))**d
                got=np.sum(np.exp(-t*w))
                assert got<=free+1.e-9
                if scale==0:
                    assert abs(got-free)<1.e-9
                cnt["heat_domination"]+=1


def split(cnt):
    for d,n in ((3,2),(3,3),(4,2),(4,3)):
        for t in range(4):
            s=500.+200*t
            x,u,v,i,R,D=network(n,d,307+t,1./s,False)
            G=s*D
            energy=G.T@G
            a=eigvalsh(energy)[0]
            # Direction means are an orthogonal projection.
            cols=np.kron(np.eye(d)[i],np.eye(3))
            P=cols@((cols.T@G)/np.diag(cols.T@cols)[:,None])
            small=np.kron(-x/s,np.eye(3))@((cols.T@G)/np.diag(cols.T@cols)[:,None])
            assert np.linalg.norm((np.eye(len(x))[u]-np.eye(len(x))[v])@x+np.eye(d)[i])<1.e-10
            err=G@small-P
            delta=n*np.max(np.linalg.norm(R-np.eye(3),axis=(1,2)))
            rho=np.sqrt(2*d)*n/s
            tau=np.sqrt(2)*d*delta
            assert eigvalsh(rho**2*energy-small.T@small)[0]>-1.e-8
            assert eigvalsh(tau**2*energy-err.T@err)[0]>-1.e-7
            H=(1+2*tau+tau**2+a*rho)*energy-P.T@P-a*(1-rho)*np.eye(len(energy))
            assert eigvalsh(H)[0]>-1.e-7
            cnt["affine_and_kinetic_form_checks"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    brackets(cnt)
    split(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

