"""Finite controls for the force compatibility and path transport estimates."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product, combinations


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_path_rigidity_checks.json"


def check(x,y,tol=3e-10):
    assert np.max(np.abs(x-y))<tol


def cross(e):
    x,y,z=e
    return np.array([[0.,-z,y],[z,0.,-x],[-y,x,0.]])


def random_rot(rng):
    A,_=np.linalg.qr(rng.normal(size=(3,3)))
    return A*np.linalg.det(A)


def force_tests(cnt,rng):
    # Exact integration of quadratic polynomials using symmetric sigma points.
    e=np.array([0.,0.,1.])
    for n in (3,4):
        pts=list(product(range(n),repeat=4))
        num=len(pts)
        m=4*num
        def index(x):
            return sum(y*n**(3-j) for j,y in enumerate(x))
        def plus(i,mu):
            x=list(pts[i])
            x[mu]=(x[mu]+1)%n
            return index(x)
        curl=np.zeros((6*num,m))
        lap=8*np.eye(num)
        for i in range(num):
            for mu in range(4):
                j=plus(i,mu)
                lap[i,j]-=1
                lap[j,i]-=1
            for a,(mu,nu) in enumerate(combinations(range(4),2)):
                curl[6*i+a,[4*i+mu,4*plus(i,mu)+nu,4*plus(i,nu)+mu,4*i+nu]]=[1,1,-1,-1]
        K=curl.T@curl
        G=np.linalg.inv(lap+1/num)-1/num
        check(np.diag(K),6)
        check(K@np.kron(G,np.eye(4))@K,K)
        check(K@K,np.kron(lap,np.eye(4))@K)
        cnt["free_link_slots"]+=m
        # Actual finite K B K blocks, for a constant and then a varying frame.
        for coherent in (True,False):
            R=[np.eye(3) if coherent else random_rot(rng) for _ in pts]
            A=2*cross(e)
            def block(i,j):
                Z=np.zeros((3,3))
                for x in np.flatnonzero(K[i]):
                    for y in np.flatnonzero(K[j]):
                        if x%4==y%4:
                            Z+=K[i,x]*K[j,y]*G[x//4,y//4]*(R[x//4].T@A@R[y//4])
                return Z
            errors=[]
            for i in range(8):
                B=block(i,i)
                check(B+B.T,0)
                for j in np.flatnonzero(K[i]):
                    if i==j:
                        continue
                    k=K[i,j]
                    Z=block(i,j)
                    N=6*Z-k*B
                    errors.append(np.linalg.norm(N))
                    root=np.linalg.cholesky(np.kron([[6.,k],[k,6.]],np.eye(3)))
                    sigma=np.concatenate([root.T,-root.T],axis=0)*np.sqrt(6)
                    X,Y=sigma[:,:3],sigma[:,3:]
                    test=np.mean(np.sum(X*(Y@N.T@B.T+X@N@Z.T),axis=1))
                    check(test,np.sum(N*N))
                    cnt["quadratic_force_pairings"]+=1
            assert (max(errors)<1e-9)==coherent


def geom(cnt,rng):
    for s in (4,9,16):
        # Translations of s-squares in two layers of a four-dimensional box.
        # Cache only two representative transverse layers and use reflection-free counts.
        for random in (False,True):
            for z,w in ((1,3),(2,1)):
                paths={}
                def path(x):
                    if x not in paths:
                        p=[]
                        a=[0]*4
                        steps=[k for k,t in enumerate(x) for _ in range(t)]
                        if random:
                            rng.shuffle(steps)
                        for k in steps:
                            p.append((tuple(a),k))
                            a[k]+=1
                        paths[x]=set(p)
                    return paths[x]
                def edge(x,mu):
                    a=list(x)
                    a[mu]+=1
                    return path(x)^path(tuple(a))^{(x,mu)}
                counts=Counter()
                large=set()
                for i,j in product(range(1,s+2),repeat=2):
                    square=[]
                    for t in range(s):
                        square.extend([((i+t,j,z,w),0),((i+t,j+s,z,w),0),
                                       ((i,j+t,z,w),1),((i+s,j+t,z,w),1)])
                    total=set()
                    lengths=[]
                    for l in square:
                        loop=edge(*l)
                        total^=loop
                        counts[l]+=1
                        lengths.append(len(loop))
                        if 4*len(loop)**2>=s:
                            large.add(l)
                    assert set(square)==total and 4*max(lengths)**2>=s
                    cnt["translated_squares"]+=1
                assert max(counts.values())<=2*s and 2*s*len(large)>=(s+1)**2

def tilt_and_order(cnt,rng):
    # Radial quadrature for the conditional Wilson law on S^3.
    m=160
    t=np.cos(np.pi*np.arange(1,m+1)/(m+1))
    for beta in (1,3,10,30,100):
        for strength in (0.,.2,1.,3.,6.):
            a=beta*strength
            p=(1-t*t)*np.exp(a*(t-1))
            p/=p.sum()
            h=1-4*p@(1-t*t)/3
            assert abs(h)<1-.01/beta
            check(beta*strength**2*(p@(1-t*t)),3*strength*(p@t))
            cnt["spherical_force_tilts"]+=1
    # Test a nonconstant observable and triangular coefficients on independent orbits.
    m=32
    g=np.arange(m)*2*np.pi/m
    x,y,z=np.meshgrid(g,g,g,indexing="ij")
    for beta in (.3,1.,2.):
        S=-np.cos(x)-1.5*np.cos(y)-.6*np.cos(z)
        w=np.exp(-beta*S)
        w/=w.sum()
        f=1+.3*np.sin(x+y)+.2*np.cos(2*y-z)
        D=[.3*np.cos(x+y),.3*np.cos(x+y)-.4*np.sin(2*y-z),.2*np.sin(2*y-z)]
        J=[np.sin(x),1.5*np.sin(y),.6*np.sin(z)]
        H=[np.cos(x),1.5*np.cos(y),.6*np.cos(z)]
        V=[.8,np.sin(x),np.cos(x+y)]
        P=0
        for k in range(3):
            X=P+V[k]*J[k]
            lhs=np.sum(w*beta*f*f*(X*X-P*P))
            rhs=np.sum(w*(f*f*V[k]**2*H[k]+2*f*D[k]*V[k]*(P+X)))
            check(lhs,rhs)
            P=X
            cnt["weighted_ordered_steps"]+=1
    for _ in range(100):
        R=[random_rot(rng) for _ in range(3)]
        a=rng.normal(size=3)
        b=[A@a for A in R]
        check(np.linalg.norm(np.mean(b,axis=0))**2,
              a@a-sum(np.linalg.norm(u-v)**2 for u,v in combinations(b,2))/9)
        cnt["detour_variance"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(945)
    force_tests(cnt,rng)
    geom(cnt,rng)
    tilt_and_order(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"finite algebra, geometry and quadratures only, no mass or asymptotic bound"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

