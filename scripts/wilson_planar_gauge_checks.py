"""Finite tests for curvature decomposition and selected gauges."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import product
from fractions import Fraction as Q
from math import log, sqrt

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_planar_gauge_checks.json"

def transfer_steps(c, rng):
    for dim in (3,6,9):
        for size in (2,3,5,8,13):
            for _ in range(10):
                left = rng.normal(size=(dim*2,dim))
                A = rng.normal(size=(dim,dim//2+1))
                basis = np.linalg.qr(A)[0]
                P = basis@basis.T
                L = left@P
                L /= np.linalg.norm(L,2)
                K = L.T@L
                original = np.trace(np.linalg.matrix_power(K,size))
                modified = np.eye(dim)
                unprojected = np.eye(dim)
                for __ in range(size):
                    U = np.linalg.qr(rng.normal(size=(2*dim,2*dim)))[0]
                    step = (left.T@U@left)/np.linalg.norm(left@P,2)**2
                    modified = modified@(P@step@P)
                    unprojected = unprojected@(step@P)
                assert abs(np.trace(unprojected)-np.trace(modified))<1.e-10
                assert abs(np.trace(modified))<=original+1.e-10
                c["cyclic_projected_contractions"] += 1


def greedy(c, rng):
    for n in (7,21,50):
        L = rng.normal(size=(2*n,n))
        L /= np.linalg.norm(L,axis=1,keepdims=True)
        L = np.concatenate([L,L[:3],L[:1]*0])
        for scale in (1.,3.,17.):
            for _ in range(25):
                X = rng.normal(size=n)
                X += scale*L[rng.integers(2*n)]
                R = X.copy()
                direction = []
                cost = 0.
                threshold = 2.5
                while np.max(np.abs(L@R))>threshold:
                    j = np.argmax(np.abs(L@R))
                    v = L[j].copy()
                    for rep in range(2):
                        for u in direction:
                            v -= (v@u)*u
                    v /= np.linalg.norm(v)
                    proj = v@R
                    assert proj**2>=threshold**2-1.e-9
                    cost += proj**2
                    R -= v*proj
                    direction.append(v)
                    assert len(direction)<=n
                    c["greedy_removals"] += 1
                assert np.max(np.abs(L@R))<=threshold
                assert abs(cost-(X-R)@(X-R))<1.e-9
                assert abs(R@(X-R))<1.e-9
                c["regular_residuals"] += 1


def grid(sizes):
    dim = len(sizes)
    vertices = list(product(*[range(s) for s in sizes]))
    I = {x:i for i,x in enumerate(vertices)}
    bonds=[]
    for x in vertices:
        for i in range(dim):
            if x[i]+1 < sizes[i]:
                y=list(x)
                y[i]+=1
                bonds.append((I[x],I[tuple(y)]))
    D=np.zeros((len(bonds),len(vertices)))
    for e,(x,y) in enumerate(bonds):
        D[e,x],D[e,y]=-1,1
    return D,bonds


def frame_commutator(c,rng):
    for s in (2,3,5,7):
        for sizes in ((s,s),(s-1,s,s)):
            D,bonds=grid(sizes)
            J0 = D@np.linalg.pinv(D.T@D,hermitian=True)
            n = D.shape[1]
            assert np.max(np.abs(D.T@J0+1/n-np.eye(n)))<1.e-10
            assert (J0**2).sum(axis=1).max()<=2*log(2*s)
            for _ in range(4):
                O=np.linalg.qr(rng.normal(size=(n,3,3)))[0]
                X=rng.normal(size=(n,3))
                J = J0@X
                H = s*X.mean(axis=0)
                src,dst=np.array(bonds).T
                JJ=np.einsum("ijk,ik->ij",O[src],J)
                dO=O[dst]-O[src]
                dot=np.einsum("ijk,ik->ij",dO,J)
                err=np.zeros_like(X)
                np.add.at(err,dst,dot)
                rotated=np.einsum("ijk,ik->ij",O,X-H/s)
                assert np.max(np.abs(rotated-D.T@JJ-err))<2.e-10
                norm4=lambda u: np.sum(np.linalg.norm(u.reshape(len(u),-1),axis=1)**4)**.25
                assert np.linalg.norm(err)<=sqrt(len(sizes))*norm4(dO)*norm4(J)+1e-9
                c["rotated_divergence_decompositions"]+=1


def count_incident(c):
    for t in range(2,46):
        count=[0]*7
        for z in product(range(t),repeat=3):
            q = 6-sum(x in (0,t-1) for x in z)
            count[q]+=t-1
        assert sum(count) == (t-1)*t**3
        assert sum(count[:4])==8*(t-1)
        assert Q(2*t*sum(count[:4]),t**4)<=Q(16,t*t)
        c["boundary_counts"] += 1
    for v in (Q(1,6),Q(1,3),Q(2,5),Q(49,100)):
        u = (v+Q(1,2))/2
        p = (2*u+1)/2
        alpha=Q(1,11)
        eta=min(alpha*(u-v),p/2-u,Q(1,2)-v)/4
        assert 2*eta+u-p/2<0 and v+eta<Q(1,2)
        assert 2*eta+alpha*(v-u)<0
        c["exponent_intervals"] += 1


def radial_energy(c):
    # Unit conductance multiplier (1+|x|^2)^{-1}, measuring from the tail.
    # Midpoint offsets used in the proof do not change the leading term.
    results=[]
    for radius in (12,24,48,96):
        slots=np.arange(-radius,radius+1)
        squares=np.bincount(slots**2)
        n=1<<(3*radius**2).bit_length()
        reps=np.rint(np.fft.irfft(np.fft.rfft(squares,n)**3,n)).astype(np.int64)
        assert reps.sum()==(2*radius+1)**3 and reps.min()>=0
        q=np.arange(radius**2)
        def phi(u):
            return np.maximum(0,log(radius)-.5*np.log(np.maximum(1,u)))
        cost=0.
        for x in range(-radius,radius):
            a = q+x*x
            b = q+(x+1)**2
            cost+=np.sum(reps[q]*(phi(a)-phi(b))**2/(1+a))
        results.append(4*cost)
    for first,second in zip(results,results[1:]):
        assert abs((second-first)/log(2)-2*np.pi**2)<1.1
        c["four_dimensional_radial_annuli"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng = np.random.default_rng(291232)
    transfer_steps(cnt,rng)
    greedy(cnt,rng)
    frame_commutator(cnt,rng)
    count_incident(cnt)
    radial_energy(cnt)
    s=json.dumps({"counts":cnt, "scope":"Finite identities, counts, projection and annulus tests. No asymptotic or mass claim."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

