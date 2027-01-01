"""Check finite gauge extension, energy, and curl formulas."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from wilson_planar_gauge_checks import grid

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_gauge_moment_checks.json"

def quat(a, b):
    a, b = np.broadcast_arrays(a, b)
    x,y = a[..., :1], b[..., :1]
    u,v = a[..., 1:], b[..., 1:]
    return np.concatenate([x*y-(u*v).sum(axis=-1,keepdims=True),
                           x*v+y*u+np.cross(u,v)],axis=-1)


def unit(rng, m):
    x = rng.normal(size=(m,4))
    return x/np.linalg.norm(x,axis=1,keepdims=True)


def reflection(c):
    for s in range(2,41):
        # Check bond extension intertwines the two free divergences.
        for odd in (0,1):
            k=s-odd
            B=np.eye(k-1)
            def div(M):
                return np.pad(M,((1,0),(0,0)))-np.pad(M,((0,1),(0,0)))
            f=div(B)
            zero=np.zeros((1,k-1))
            if odd:
                dest=np.vstack([f,zero,-f[::-1],zero])
                edges=np.vstack([B,zero,zero,B[::-1],zero,zero])
            else:
                dest=np.vstack([f,f[::-1]])
                edges=np.vstack([B,zero,-B[::-1],zero])
            assert edges.shape[0]==2*s
            assert np.array_equal(np.roll(edges,1,axis=0)-edges,dest)
            c["free_divergence_reflections"]+=1
    for s in range(8,201):
        t=(2*s+2)//3
        assert t*5<=4*s
        width=2*t-s
        j=np.arange(t)%(2*(width-1))
        idx=np.minimum(j,2*(width-1)-j)
        assert np.all(np.abs(np.diff(idx))==1)
        assert np.bincount(np.minimum(idx[1:],idx[:-1])).max()<=4
        c["chart_reflections"]+=1


def detours(c):
    for s in range(2,22):
        D=range(s)
        for parity in (0,1):
            uses=Counter()
            for i,j,k in product(range(s-1),D,D):
                if j%2!=parity:
                    continue
                z=j+1 if j<s-1 else j-1
                assert z in D and z%2!=parity
                uses[(0,i,z,k)]+=1
                uses[(1,i,min(j,z),k)]+=1
                uses[(1,i+1,min(j,z),k)]+=1
                c["reserved_edge_detours"]+=1
            assert max(uses.values())<=4


def directions(c,rng):
    inverse=np.array([1.,-1.,-1.,-1.])
    for n in (3,7,23):
        for _ in range(60):
            X,Y,U=unit(rng,n),unit(rng,n),unit(rng,1)
            alpha,gamma=rng.uniform(size=(2,n,1))
            a,b = alpha*quat(X,U), gamma*Y
            d2=np.sum((a-b)**2)
            Z=rng.normal(size=(n,4))
            A,B=quat(Z,a).sum(axis=0),quat(Z,b).sum(axis=0)
            def mat(x):
                return np.hstack([quat(np.eye(4),row).T for row in x])
            M,N=mat(a),mat(b)
            T=M-N
            assert np.max(np.abs(T@T.T-d2*np.eye(4)))<1.e-12
            op=T@M.T/np.sum(alpha**2)
            assert np.linalg.norm(op,2)<=np.sqrt(d2/np.sum(alpha**2))+1.e-11
            assert np.linalg.norm((T-op@M)@M.T)<1.e-11
            aa,bb=np.linalg.norm(A),np.linalg.norm(B)
            lhs=aa*bb*np.linalg.norm(A/aa-B/bb)**2
            rhs=np.linalg.norm(A-B)**2-(aa-bb)**2
            assert abs(lhs-rhs)<1.e-10
            assert abs(np.linalg.norm(quat(A/aa,inverse*B/bb)-[1,0,0,0])**2-lhs/(aa*bb))<1.e-10
            c["gaussian_regression_and_normalization"]+=1


def adjoint(U):
    inv=U*np.array([1,-1,-1,-1])
    return np.stack([quat(quat(U,z),inv)[:,1:] for z in np.eye(4)[1:]],axis=-1)


def capacity(c,rng):
    for dim,size in [(3,3),(4,2),(4,3)]:
        D,edges=grid([size]*dim)
        n,m=D.shape[1],len(edges)
        base=np.array(list(product(range(size),repeat=dim)))
        x,y=np.array(edges).T
        mid=(base[x]+base[y])/2
        w=1+np.sum((mid-mid[0])**2,axis=1)
        for _ in range(5):
            U=unit(rng,m)
            R=adjoint(U)
            H=np.zeros((m,3,n,3))
            H[np.arange(m),:,x,:]=np.eye(3)
            H[np.arange(m),:,y,:]=-R
            H=H.reshape(3*m,3*n)/np.sqrt(w.repeat(3)[:,None])
            lap=H.T@H
            S=lap[:3,:3]-lap[:3,3:]@np.linalg.solve(lap[3:,3:],lap[3:,:3])
            assert np.linalg.eigvalsh(S)[0]>0
            assert np.linalg.norm(np.linalg.inv(S)-np.linalg.inv(lap)[:3,:3])<1.e-10
            b=rng.normal(size=3*n)
            v=np.r_[b[:3],-np.linalg.solve(lap[3:,3:],lap[3:,:3]@b[:3])]
            assert abs(np.linalg.norm(H@b)**2-b[:3]@S@b[:3]-np.linalg.norm(H@(b-v))**2)<1.e-9
            c["weighted_covariant_schur_checks"]+=1


def variational(c,rng):
    D,edges=grid([3]*4)
    x,y=np.array(edges).T
    for _ in range(40):
        U=unit(rng,len(edges))
        B=rng.normal(size=(D.shape[1],3))
        norm=np.linalg.norm(B,axis=1,keepdims=True)
        def moved(t):
            G=np.hstack([np.cos(t*norm),np.sin(t*norm)*B/norm])
            return quat(quat(G[x],U),G[y]*np.array([1,-1,-1,-1]))
        def action(V):
            return np.sum((2*(1-V[:,0]))**2)
        d=(action(moved(1.e-5))-action(moved(-1.e-5)))/2.e-5
        analytic=-4*np.sum((D@B)*(2*(1-U[:,:1]))*U[:,1:])
        assert abs(d-analytic)<4e-6
        c["fourth_power_first_variations"]+=1


def symbol(c,rng):
    for _ in range(256):
        p=rng.uniform(-np.pi,np.pi,4)
        g=np.exp(1j*p)-1
        omega=(g.conj()@g).real
        I=np.eye(4)
        d=np.array([g[i]*I[j]-g[j]*I[i] for i in range(4) for j in range(i+1,4)])
        P=d@d.conj().T/omega
        K=d.conj().T/omega
        A=K@P@K.conj().T
        assert np.linalg.norm(P@P-P)<1.e-11
        assert np.linalg.norm(A-(I-np.outer(g,g.conj())/omega)/omega)<1.e-11
        assert abs(3*np.trace(A)-9/omega)<1.e-11
        c["transverse_covariance_symbols"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(7149083)
    reflection(cnt)
    detours(cnt)
    directions(cnt,rng)
    variational(cnt,rng)
    capacity(cnt,rng)
    symbol(cnt,rng)
    s=json.dumps({"counts":cnt, "scope":"Finite linear, gauge and quaternion algebra. No lattice limit or spectral gap verified."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

