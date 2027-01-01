"""Compare a 49-link tree Hessian with all 16 Fourier aliases and a local longitudinal lift."""
import argparse
import json
import numpy as np
from collections import Counter
from itertools import combinations
from pathlib import Path
from wilson_velocity_symbol_tests import BITS, DIRECTIONS, STENCILS, omega, one_step, star

if not __debug__:
    raise RuntimeError("Use assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_covariant_lift_tests.json"
IDX = {tuple(x):i for i, x in enumerate(BITS)}


def ident(x, q):
    return IDX[tuple(x % 2)], np.exp(1j * q @ (x//2))


def cell_matrices(q):
    G = np.zeros((64, 16), dtype=complex)
    C = np.zeros((96, 64), dtype=complex)
    Q = np.zeros((4, 64), dtype=complex)
    tree = set()
    for a, x in enumerate(BITS):
        for i in DIRECTIONS:
            y = x.copy()
            y[i] += 1
            b,phase = ident(y,q)
            G[4*a+i,b] += phase
            G[4*a+i,a] -= 1
            if x[i] == 0 and sum(x[i+1:]) == 0:
                tree.add(4*a+i)
        for h,(i,j) in enumerate(combinations(DIRECTIONS,2)):
            for k,l,sign in [(i,j,1), (j,i,-1)]:
                y=x.copy()
                y[k] += 1
                b,phase = ident(y,q)
                C[6*a+h,4*a+k] += sign
                C[6*a+h,4*b+l] += phase*sign
    for i,st in enumerate(STENCILS):
        for (j, loc), weight in st.items():
            a,phase=ident(np.array(loc),q)
            Q[i,4*a+j] += 4*weight*phase
    assert np.max(abs(C@G)) < 1e-13
    expected = np.zeros_like(Q@G)
    expected[:, 0] = np.expm1(1j*q)
    assert np.max(abs(Q@G-expected)) < 1e-13
    free = sorted(set(range(64))-tree)
    assert len(free) == 49
    return G,C,Q,free


def tree_velocity(q, alpha):
    G,C,Q,I = cell_matrices(q)
    Hess = star(C)@C + alpha*star(Q)@Q
    A = np.zeros((64,4), dtype=complex)
    K = Hess[np.ix_(I,I)]
    A[I] = np.linalg.solve(K,alpha*star(Q[:,I]))
    assert np.linalg.eigvalsh(K)[0] > 1e-3
    assert np.max(abs(Hess@A-alpha*star(Q))) < 3e-12
    return A,G,Q


def transverse(q,alpha):
    k=q/2+np.pi*BITS
    normalized = np.kron(np.exp(-1j*k@BITS.T)/4,np.eye(4))
    if omega(q) < 1e-24:
        L=np.zeros((64,4),complex)
        L[:4] = 2*np.eye(4)
        return star(normalized)@L,normalized
    z=np.expm1(1j*q)
    B=np.linalg.qr(z[:,None],mode="complete")[0][:,1:]
    Y=star(one_step(k))@B
    Z=Y/omega(k)[:,None,None]
    K=star(Y.reshape(-1,3))@Z.reshape(-1,3)+np.eye(3)/alpha
    L=Z.reshape(-1,3)@np.linalg.solve(K,star(B))
    return star(normalized)@L,normalized


def local_filter(A,k):
    z=omega(k)
    f=(1-z/16)**44
    for v in omega(np.pi*BITS[1:]):
        f *= ((1-z/v)*(1-z/16)**4)**2
    B=A.reshape(-1,4,4).copy()
    for j,p in enumerate(k):
        if z[j]>1e-20:
            v=np.expm1(1j*p)/np.sqrt(z[j])
            B[j] += (f[j]-1)*np.outer(v,v.conj())@B[j]
    return B.reshape(-1,4)

def inverted(A,q):
    other=np.empty_like(A)
    for a,x in enumerate(BITS):
        for i in DIRECTIONS:
            y=-x.copy()
            y[i]-=1
            b,phase=ident(y,-q)
            other[4*a+i]=phase*A[4*b+i].conj()*np.exp(-1j*q)
    return other


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args=parser.parse_args()
    rng=np.random.default_rng(272113)
    pts=[np.zeros(4)] + [m*np.array([1.]*i+[0.]*(4-i))
        for m in [.001,.17,1.4,np.pi] for i in (1,2,3,4)]
    pts.extend(rng.uniform(-np.pi,np.pi,(160,4)))
    counts=Counter()
    err=0.0
    worst=0.
    for q in pts:
        for alpha in [12.,12.015/np.sqrt(1.0025),12.1]:
            A,G,Q=tree_velocity(q,alpha)
            T,R=transverse(q,alpha)
            k=q/2+np.pi*BITS
            assert np.max(abs(Q@star(R)-np.hstack(one_step(k)))) < 2e-13
            Ainv=inverted(A,q)
            assert np.max(abs(star(G)@T)) < 2e-11
            sym=.5*(A+Ainv)
            if np.max(abs(q))>0 and np.linalg.norm(A-T)>1e-8:
                counts["distinct_tree_lifts"]+=1
            filtered=star(R)@local_filter(R@sym,k)
            for mat in [A,Ainv,filtered]:
                diff=mat-T
                correction=np.linalg.lstsq(G,diff,rcond=1e-13)[0]
                err=max(err,float(np.max(abs(G@correction-diff))))
                assert err < 1e-9
                counts["pure_gauge_differences"]+=1
            norm=np.linalg.norm(T,ord=2)
            assert norm*(1+4*omega(q/2)/300) < 2+1e-10
            n2=np.linalg.norm(filtered,ord=2)**2
            assert n2 <= 4*(1-omega(q)/1000)+1e-10
            worst=max(worst,float(np.linalg.norm(A,ord=2)))
            counts["tree_pivots"]+=1
            counts["matched_alias_blocks"]+=16
    assert worst>2.01
    result={"counts":counts,"max_unfiltered_norm":round(worst,6),"max_gauge_residual_less_than":1e-9}
    s=json.dumps(result,sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()
