"""Finite tests for a sign-equivariant comparison at the ninth transfer level."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from numpy.linalg import eigh


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_ninth_level_checks.json"


def folded(f,g,A,B):
    k=np.pi/(2*np.log(B/A))
    ratio=np.divide(np.abs(g),np.abs(f),out=np.full_like(g,np.inf),where=(f!=0))
    theta=k*np.log(np.clip(ratio,A,B)/A)
    return np.stack([np.sign(f)*g*np.cos(theta),np.abs(g)*np.sin(theta)],axis=-1)


def lipschitz(cnt,rng):
    for A,B in [(1.5,2.),(10.,20.),(100.,1e5)]:
        k=np.pi/(2*np.log(B/A))
        f,g,h=rng.standard_normal((3,4000))
        f[::5]=0.
        h[::9]=0.
        g[::13]=0.
        g*=np.exp(rng.uniform(-2,np.log(2*B),len(f)))
        X=folded(f,g,A,B)
        assert np.allclose(X,folded(-f,-g,A,B))
        assert np.allclose(np.linalg.norm(X,axis=1),np.abs(g))
        for z,cost in [(folded(f,h,A,B),np.hypot(1,k)*abs(g-h)),
                       (folded(h,g,A,B),k*B*abs(f-h))]:
            assert np.all(np.linalg.norm(X-z,axis=1)<=cost+1e-8)
            cnt["piecewise_lipschitz_tests"]+=len(f)


def transfer(cnt,rng):
    # State is (base index, three bits). Reversible transition weights
    # on the eight sign increments are symmetric in the base indices.
    signs=np.array([[(-1)**(bin(i&j).count("1")) for j in range(8)] for i in range(8)])
    for n in (2,4,9):
        for eta in [0.3,0.1,1e-3,1e-6,1e-10,1e-12]:
            for _ in range(10):
                w=rng.uniform(.01,1.,(8,n,n))
                w=(w+w.transpose(0,2,1))/2
                w[1:]*=eta
                mass=w.sum(axis=(0,2))
                pi=mass/mass.sum()
                # Half-lazy, hence spectrum contained in [0,1].
                blocks=[]
                for s in signs:
                    p=np.einsum('i,ijk->jk',s,w)/np.sqrt(np.outer(mass,mass))
                    blocks.append(eigh((np.eye(n)-p)/2))
                delta=blocks[0][0][1]
                a=max(vals[0] for vals,vecs in blocks)
                ninth=sorted(x for vals,vecs in blocks for x in vals)[8]
                assert delta/4-1e-10<=ninth<=max(delta,a)+1e-10
                cnt["ninth_levels"]+=1

                for vals,vecs in blocks[1:]:
                    r=max(vals[0]/delta,1e-14)
                    if r>=1:
                        continue
                    f,g=(vecs[:,:2]/np.sqrt(pi[:,None])).T
                    A,B=r**(-.125),r**(-.25)
                    k=np.pi/(2*np.log(B/A))
                    U=folded(f,g,A,B)
                    assert np.isclose(pi@np.sum(U**2,axis=1),1.)
                    M=4/A+5*np.sqrt(2*r)
                    assert np.linalg.norm(pi@U)<=M+1e-9
                    v=U*np.sqrt(pi[:,None])
                    d0,e0=blocks[0]
                    energy=np.sum(d0[:,None]*(e0.T@v)**2)
                    bound=np.hypot(1,k)*np.sqrt(vals[1])+k*B*np.sqrt(r*delta)
                    assert delta*(1-np.linalg.norm(pi@U)**2)<=energy+1e-10
                    assert energy<=bound**2+1e-10
                    rhs=max(0,np.sqrt(max(0,1-M*M))-k*B*np.sqrt(r))**2/(1+k*k)
                    assert vals[1]/delta+1e-10>=rhs
                    cnt["sector_fold_tests"]+=1
                    if rhs>0:
                        cnt["strict_fold_bounds"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(2812)
    lipschitz(cnt,rng)
    transfer(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"finite reversible models and inequalities only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

