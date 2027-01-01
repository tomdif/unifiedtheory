"""Finite geometric, response and endpoint controls for Wilson transport."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_endpoint_response_checks.json"


def ad(x):
    a,b,c=x
    return 2*np.array([[0.,-c,b],[c,0.,-a],[-b,a,0.]])


def rotation(rng):
    a,b,c,d=rng.normal(size=4)
    u=np.array([b,c,d])
    return np.eye(3)+(a*ad(u)+0.5*ad(u)@ad(u))/(a*a+u@u)


def cof(x):
    return np.column_stack([np.cross(x[:,(j+1)%3],x[:,(j+2)%3]) for j in range(3)])


def check_algebra(cnt):
    e=np.array([0.,0.,1.])
    A=ad(e)
    rng=np.random.default_rng(24221)
    for _ in range(500):
        Q,R,S=[rotation(rng) for j in range(3)]
        B=ad(rng.normal(size=3))
        M=Q@B@Q.T-A
        assert np.allclose(np.trace(A@M+Q@B@Q.T@M.T),np.sum(M*M))
        assert np.allclose(Q.T@Q,np.eye(3))
        ratio=np.sum(A*(Q@R.T@A@S@Q.T))/8
        assert abs(ratio)<=(1+abs((Q@R.T)[2,2]))/2+1e-12
        weights=rng.dirichlet(np.ones(3))
        rs=[R,S,rotation(rng)]
        T=sum(w*r for w,r in zip(weights,rs))
        L=T@Q.T
        ub=sum(w*(1+(r@Q.T)[2,2])**2/4 for w,r in zip(weights,rs))
        assert np.allclose(ad(cof(T).T@e),T.T@A@T)
        assert np.allclose(np.sum(A*(Q@T.T@A@T@Q.T))/8,np.linalg.det(L[:2,:2]))
        assert np.linalg.det(L[:2,:2])<=ub+1e-12
        cnt["response_and_trace_identities"]+=1
    for a in product([-1,1],repeat=3):
        R=np.diag(a)
        if np.linalg.det(R)<0:
            continue
        assert np.array_equal(cof(R),R)
        cnt["proper_diagonal_rotations"]+=1


def line(a,b,n):
    p=list(a)
    for j in range(1,n+1):
        for i in range(4):
            target=a[i]+j*(b[i]-a[i])//n
            while p[i]<target:
                yield tuple(p),i
                p[i]+=1
    assert tuple(p)==b


def fan(t):
    a=(0,)*4
    b=(t,2*t,t+1,2*t-1)
    w=t//8
    paths=[]
    for d in product(range(-w,w+1),repeat=4):
        c=tuple(x//2+y for x,y in zip(b,d))
        p=list(line(a,c,t))+list(line(c,b,t))
        assert len(p)==len(set(p))==sum(b)
        paths.append(p)
    return a,b,paths


def qmul(q,r):
    a,u=q[0],q[1:]
    b,v=r[0],r[1:]
    return np.r_[a*b-u@v,a*v+b*u+np.cross(u,v)]


def word(path,edges):
    a=np.array([1.,0.,0.,0.])
    for k in path:
        a=qmul(a,edges[k])
    return a


def unit(q):
    return q/np.linalg.norm(q)


def end(k):
    x,i=k
    return tuple(x[j]+int(j==i) for j in range(4))


def check_fan(cnt):
    rng=np.random.default_rng(142731)
    for t in [4,8,10,16,24]:
        a,b,paths=fan(t)
        load=Counter(k for p in paths for k in p)
        assert sum(load.values())==sum(b)*len(paths)
        for (x,i),n in load.items():
            r=1+min(max(x),max(y-z for y,z in zip(b,x)))
            assert n*r**3<=16384*len(paths)
            cnt["fan_edge_bounds"]+=1
        cnt["digital_paths"]+=len(paths)
        if t!=8:
            continue
        sites={k[0] for k in load}|{b}
        G={x:unit(rng.normal(size=4)) for x in sites}
        inv=np.array([1.,-1.,-1.,-1.])
        U={k:unit(np.r_[1.,rng.normal(size=3)*.015]) for k in load}
        V={k:qmul(qmul(G[k[0]],U[k]),G[end(k)]*inv) for k in load}
        H=np.mean([word(p,U) for p in paths],axis=0)
        K=np.mean([word(p,V) for p in paths],axis=0)
        assert np.linalg.norm(H)>.75
        assert np.allclose(unit(K),qmul(qmul(G[a],unit(H)),G[b]*inv))
        cnt["joint_noncommutative_gauge_changes"]+=1
        for k in list(load)[::41]:
            theta=1e-5
            rot=np.array([np.cos(theta),np.sin(theta),0.,0.])
            u=U[k]
            U[k]=qmul(rot,u)
            dh=sum((word(p,U) for p in paths if k in p),start=np.zeros(4))
            U[k]=u
            dh-=sum((word(p,U) for p in paths if k in p),start=np.zeros(4))
            assert np.linalg.norm(dh)<=theta*load[k]+1e-10
            cnt["individual_link_lipschitz_checks"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    check_algebra(cnt)
    check_fan(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite path and matrix tests only, no asymptotic certification"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

