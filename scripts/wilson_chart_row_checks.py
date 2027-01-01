"""Check open-cube rows, changes of frame at the walls and noisy adjoints."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations, product
from math import exp, expm1, fsum

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_chart_row_checks.json"


def grid(shape):
    d=len(shape)
    def cells(k):
        return [(x,t) for t in combinations(range(d),k)
                for x in product(*(range(n-(j in t)) for j,n in enumerate(shape)))]
    groups=[cells(k) for k in range(4)]
    def cob(cells,faces):
        index={v:i for i,v in enumerate(cells)}
        A=np.zeros((len(faces),len(cells)))
        for i,(x,t) in enumerate(faces):
            for h,j in enumerate(t):
                a=t[:h]+t[h+1:]
                y=list(x)
                y[j]+=1
                A[i,index[tuple(y),a]]=(-1)**h
                A[i,index[x,a]]=-(-1)**h
        return A
    D,d,c=[cob(a,b) for a,b in zip(groups,groups[1:])]
    J=np.linalg.solve(D.T@D+np.ones((D.shape[1],D.shape[1]))/D.shape[1],D.T)
    P=np.eye(D.shape[0])-D@J
    T=np.linalg.solve(d@d.T+c.T@c,d).T
    return groups,D,d,c,J,P,T


def verify(cnt,rng):
    for shape in [(2,2,2),(3,4,3),(3,2,2,2),(3,3,3,3)]:
        (verts,links,faces,_),D,d,c,J,P,T=grid(shape)
        assert not (d@D).any() and not (c@d).any()
        assert np.max(abs(T@d-P))<1e-12
        assert np.max(abs(J@T))<1e-12
        assert np.max(abs((d@T).T-d@T))<1e-12
        assert np.max(abs(P@P-P))<1e-12
        assert np.max(abs(J@D-np.eye(len(J))+1/len(J)))<1e-12
        cnt['open_cubes']+=1
        idx={x:i for i,(x,_) in enumerate(verts)}
        ends=np.array([idx[x] for x,_ in links])
        starts=np.array([idx[x] for x,_ in faces])
        w=rng.normal(size=(len(faces),3))
        # Arbitrary rotations changing by a small angle on each link.
        v=rng.normal(size=len(J))*.05
        r=np.array([[[np.cos(x),-np.sin(x),0],[np.sin(x),np.cos(x),0],[0,0,1]]
                    for x in v])
        rt=lambda rows,a: np.einsum('ijk,ik->ij',r[rows],a)
        h=d.T@w
        assert np.max(abs(J@h))<1e-11
        defect=d@rt(ends,h)-rt(starts,d@h)
        lip=max(abs(D@v))
        assert np.all(np.linalg.norm(defect,axis=1)<=
                      lip*(abs(d)@np.linalg.norm(h,axis=1))+1e-11)
        boundary=[i for i,(x,t) in enumerate(faces)
                  if any(x[k] in (0,n-1) for k,n in enumerate(shape) if k not in t)]
        assert np.linalg.norm(defect[boundary])>.001
        cnt['wall_faces']+=len(boundary)
        a=P@rng.normal(size=h.shape)
        assert np.max(abs(T@(d@a)-a))<1e-11
        rng.shuffle(boundary)
        i=boundary[0]
        e=np.flatnonzero(d[i])[0]
        # Deleting one boundary incidence destroys cancellation.
        broken=d[i].copy()
        broken[e]=0
        assert np.linalg.norm(J@broken)>.01
        cnt['broken_curl_controls']+=1


def adj(g,u):
    x=g/(2*u)
    return 1-4*x*x-8*x**4*expm1(-.5/x**2)


def noise(cnt):
    # Condition on Poisson K in the noncentral chi-square representation.
    # E[|Im|^2 | K] = 3/(4+2K) for the normalized quaternion.
    for g,u in product([.08,.12,.17,.25,.8,1.,2.,4.],[.75,.85,.95,1.]):
        kappa=2*(u/g)**2
        mass=exp(-kappa)
        terms=[]
        for k in range(1200):
            terms.append(mass*(1-4/(4+2*k)))
            mass*=kappa/(k+1)
        assert abs(fsum(terms)-adj(g,u))<2e-14
        cnt['poisson_rotation_checks']+=1
    for B in [4,8,16,32,64,128,256]:
        g=1/B
        n=int(B**.75)
        f=adj(g,1.-g**2/2)
        gross=abs(1-f**n)
        net=abs(1-(f/adj(g,1.))**n)
        assert gross>.6*n*g**2 and net<=2*n*g**4
        assert net<gross/8
        cnt['compensated_paths']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    verify(cnt,np.random.default_rng(92576))
    noise(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite open matrices and one-slot Gaussian checks only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

