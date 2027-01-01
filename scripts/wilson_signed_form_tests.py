"""Small-box deterministic checks for the spatial form estimate. No sampling of the Wilson law."""
import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import numpy as np

if not __debug__:
    raise RuntimeError("Use assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_signed_form_tests.json"


def laplace(sides, strength, rng):
    d = 3
    coords = {x:i for i,x in enumerate(product(*(range(s) for s in sides)))}
    n = len(coords)
    L = min(sides)
    H = np.eye(n*d)/L**2
    H0 = np.eye(n)/L**2
    diff = []
    for x,i in coords.items():
        for j,s in enumerate(sides):
            if x[j]+1 == s:
                continue
            y = list(x)
            y[j] += 1
            k = coords[tuple(y)]
            a,b,c = rng.normal(size=3)*strength
            S = np.array([[0,a,b],[-a,0,c],[-b,-c,0]])
            R = np.linalg.solve(np.eye(d)+S,np.eye(d)-S)
            assert np.linalg.norm(R.T@R-np.eye(d)) < 1e-13
            row = np.zeros((d,d*n))
            row[:,d*i:d*i+d] = np.eye(d)
            row[:,d*k:d*k+d] -= R
            H += row.T@row
            e = np.eye(n)[i]-np.eye(n)[k]
            H0 += np.outer(e,e)
            diff.append((i,k,R))
    return H,H0,diff


def root_inverse(H):
    e,V=np.linalg.eigh(H)
    assert e.min()>0
    return (V/e**.5)@V.T


def tests(sides, strength, rng, cnt):
    H,H0,diff=laplace(sides,strength,rng)
    G,G0=np.linalg.inv(H),np.linalg.inv(H0)
    n=len(G0)
    L=min(sides)
    d=3
    q=n*d
    assert np.max(abs(G0.sum(axis=1)-L**2))<2e-11
    blocks = G.reshape(n,d,n,d).transpose(0,2,1,3)
    assert np.max(np.linalg.norm(blocks,ord=2,axis=(-1,-2))-G0)<1e-11
    assert (G**2).sum() <= d*(G0**2).sum()+1e-9
    AAt=np.sum(blocks**2,axis=(-1,-2))
    assert np.max(AAt.sum(axis=1)-d*np.sum(G0**2,axis=1))<1e-11
    cnt['dominated_inverse_blocks'] += n*n
    U=root_inverse(H)
    if n<=18:
        tensor = np.einsum('iak,ial->ikl',U.reshape(n,d,q),U.reshape(n,d,q)).reshape(n,-1)
        assert np.max(abs(tensor@tensor.T-AAt))<1e-11
        cnt['tensor_squares']+=1
    for _ in range(12):
        v=rng.normal(size=q)
        f=(U@v).reshape(n,d)
        a=np.linalg.norm(f,axis=1)
        assert (a**4).sum() <= AAt.sum(axis=1).max()*(v@v)**2+1e-10
        assert a@H0@a <= v@v+1e-9
        assert abs((a@a)/L**2+sum(np.sum((f[i]-R@f[j])**2)
                                          for i,j,R in diff)-v@v)<1e-9
        Q=rng.exponential(size=n)
        assert Q@(a*a) <= (G0@Q).max()*(a@H0@a)+1.e-9
        cnt['scalar_transfer']+=1
    if n>18:
        return
    # Arbitrary symmetric blocks. Compute all three Wick contractions explicitly.
    k=2
    mats=[]
    for i in range(n):
        term=U[:,i*d:i*d+d]
        for _ in range(k):
            A=rng.normal(size=(d,d))
            A+=A.T
            A/=np.max(abs(np.linalg.eigvalsh(A)))
            mats.append(term@A@term.T)
    mats=np.asarray(mats)
    S=(mats@mats).sum(axis=0)
    assert np.linalg.eigvalsh(k*np.diag(G0).max()*G-S).min()>=-1.e-10
    prod=mats[:,None]@mats[None,:]
    cross=np.einsum("ijab,ijba->",prod,prod)
    nc=np.einsum("ijab,ijab->",prod,prod)
    assert abs(cross)<=nc+1e-9
    assert abs(nc-np.sum(S*S))<1e-9
    assert 0<=cross+2*nc<=3*(k*np.diag(G0).max())**2*np.sum(G*G)+1e-9
    cnt['ordered_wick_pairs']+=len(mats)**2
    if n<=2:
        # exact degree-four quadrature for the whole Gaussian polynomial
        val=0.
        for p in product(range(3),repeat=k*n):
            z = np.array(p)
            weight=np.prod(np.choose(z,[1.,4.,1.])/6)
            T=np.einsum("i,ijk->jk",(z-1)*np.sqrt(3),mats)
            val+=weight*np.sum((T@T)**2)
            cnt['quadrature_nodes']+=1
        assert abs(val-cross-2*nc)<1e-10
    for _ in range(20):
        z=rng.normal(size=n*k)
        T = np.einsum('i,ijk->jk',z,mats)
        assert np.linalg.norm(T,ord=2)**2 <= k*AAt.sum(axis=1).max()*(z@z)+1.e-10
        cnt['matrix_lipschitz']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action='store_true')
    args=p.parse_args()
    rng=np.random.default_rng(19064)
    cnt=Counter()
    for sides in [(1,1,1),(1,2,1),(2,2,2),(2,2,4),(3,4,3),(4,4,4),(2,2,2,2),(2,3,3,3)]:
        for strength in [0.,.08,.3,1.,4.]:
            tests(sides,strength,rng,cnt)
            cnt['boxes']+=1
    s=json.dumps({"counts":cnt,"type":"finite algebra tests, floating point"},
                 sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()
