"""Replay the diameter rotation, on finite rings only."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product
from flint import arb, ctx
from wilson_single_field_checks import R, entropy, tv

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_diameter_checks.json"


def ring(grid, k, u, cnt):
    mat = np.array(grid, dtype=object)
    n = len(mat)
    assert np.array_equal(mat, mat.T) and (mat>0).all()
    assert all(2*mat[i,i] > sum(mat[i]) for i in range(n))
    h = 2*k*u
    m = 2*h
    pwr = lambda v: np.linalg.matrix_power(mat,v)
    z = int(np.trace(pwr(2*m)))
    pi = np.diag(pwr(2*m))/Q(z)
    win = list(product(range(n), repeat=2))
    def rotate(v):
        e, f = pwr(v), pwr(m-v)
        return np.array([[Q(e[a,b]*f[b,c]*e[c,d]*f[d,a], z)
                          for b,d in win] for a,c in win], dtype=object)
    H, T = rotate(u),rotate(h)
    p = H.sum(axis=0)
    assert np.array_equal(H,H.T) and np.array_equal(T,T.T)
    assert np.array_equal(p,T.sum(axis=0))
    P = p.reshape(n,n)
    assert np.array_equal(P,pwr(m)**2/Q(z))
    K = H/p[:,None]
    assert np.array_equal(p@K,p)
    # Verify that each pair of new observations is independent given
    # the previous pair. Opposite order must give the same kernel.
    for row in K:
        D = row.reshape(n,n)
        assert np.array_equal(D,np.outer(D.sum(axis=1),D.sum(axis=0)))
        cnt["independent redraws"] += 1
    # Check conditional information from both lag increments and direct
    # averages. X[a,b,c,d] orders the four times in the actual ring.
    X = H.reshape(n,n,n,n).swapaxes(1,2)
    ac = X.sum(axis=(1,3))
    bc = X.sum(axis=(0,3))
    assert np.array_equal(ac,P)
    prod = X.sum(axis=1,keepdims=True)*X.sum(axis=2,keepdims=True)
    prod = prod/X.sum(axis=(1,2),keepdims=True)
    eta = sum(R(x)*R(x/y).log() for x,y in zip(X.flat,prod.flat))
    via_lags = entropy(bc,pi)-entropy(ac,pi)
    assert abs(via_lags-eta)<arb("1e-40") and (via_lags-eta).contains(0)
    beta = tv(X,prod)
    assert 2*R(beta)**2 <= eta
    J = X.sum(axis=0).swapaxes(0,1).reshape(n,n*n)
    assert np.array_equal(J.sum(axis=0),p)
    # The Hellinger cost of adjacent diameters is computed under H.
    # Test the final estimate against T, never the iterated chain.
    def dist(M,N,nu):
        return sum(R(w)*dr*dr
                   for i,row in enumerate(nu) for j,w in enumerate(row)
                   for a,b in zip(M[:,i],N[:,j])
                   for dr in [R(a).sqrt()-R(b).sqrt()])
    for t in range(6):
        J2 = J@K
        M, N = J/p[None,:], J2/p[None,:]
        cost = dist(M,N,H)
        drop = entropy(J,p)-entropy(J2,p)
        assert drop>cost>0
        assert dist(M,M,T) < (2*k)**2*cost, (grid,k,u,t,dist(M,M,T),cost)
        cnt["information steps and actual rotations"] += 1
        if t%2:
            projected = J.reshape(n,n,n).sum(axis=2)
            assert tv(projected,P) <= 8*t**2*beta
            cnt["old C versus new A"] += 1
        J = J2

    # Interchanging the two endpoints independently in either pair
    # leaves the joint law at the exact quarter turn unchanged.
    T4 = T.reshape(n,n,n,n)
    assert np.array_equal(T4,T4.swapaxes(0,1))
    assert np.array_equal(T4,T4.swapaxes(2,3))
    for sign in product([-1,1],repeat=n*n):
        S = np.array(sign,dtype=object).reshape(n,n)
        g = ((S+S.T)/Q(2)).ravel()
        f = S.ravel()
        cov = lambda a: (a@T@a)-(a@p)**2
        v = cov(f)
        assert v == cov(g)
        b = np.array([1 if t>=0 else -1 for t in g],dtype=object)
        assert cov(b) >= v-4*(1-v)
        cnt["signs checked"] += 1
    cnt["rings"] += 1


def concentrated(cnt):
    # Positive case of the sign estimate. Matrix has diagonal 10^40,
    # off-diagonal 1, eight states. Use rational counting and Arb.
    n, u, k = 8, 1, 2
    t = 4096
    a = 10**40
    m = 4*k*u
    def entries(j):
        r = (a-1)**j
        d = ((a+n-1)**j-r)//n
        return [r+d,d]
    z = n*entries(2*m)[0]
    v = [entries(i) for i in range(2*m+1)]
    def e(j,x,y):
        return v[j][int(x!=y)]
    def w(i,x,y,z1,t1):
        return Q(e(i,x,y)*e(m-i,y,z1)*e(i,z1,t1)*e(m-i,t1,x), z)
    cost, vv = arb(0), Q()
    def f(x,y):
        return 1 if (x+y)%n < n//2 else -1
    p = Q()
    for x,y,c,d in product(range(n),repeat=4):
        ratio = Q(e(m-u,y,c)*e(m+u,x,d),e(m,y,d)*e(m,x,c))
        cost += R(w(u,x,y,c,d))*R(ratio).log()
        mass = w(m//2,x,y,c,d)
        vv += mass*f(x,c)*f(y,d)
        p += mass*f(x,c)
    assert cost>0
    a0 = arb((a+n-1)**m)/arb(z).sqrt()
    bound = (1-a0-2*(16*t*t*(2*cost).sqrt()).sqrt()
             -2*k*(3*arb(n).log()/t).sqrt())
    assert R(vv-p*p)>bound>arb("0.45")
    cnt["strictly positive sign bound"] += 1


def run(cnt):
    ctx.prec = 384
    for mat in [[[6,1],[1,9]], [[7,3],[3,10]], [[32,1],[1,32]],
                [[9,1,3],[1,8,1],[3,1,8]], [[8,1,2],[1,7,2],[2,2,9]]]:
        for k,u in [(1,1),(2,1),(3,2)]:
            ring(mat,k,u,cnt)
    concentrated(cnt)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    run(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite rational checks and 384-bit Arb interval checks only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

