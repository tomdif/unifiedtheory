"""Finite angular, strip and charge checks. Excludes the analytic estimates."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import permutations, product
from fractions import Fraction as F
from scipy.special import ive, roots_jacobi, eval_chebyu, eval_gegenbauer

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_short_rotation_checks.json"


def normalized(A):
    return A/np.linalg.norm(A,axis=-1,keepdims=True)


def mixed(b,u,v,cnt):
    # KX K^{-1} X K from the two radial derivatives of the
    # spherical harmonic series, keeping the absolute factor exp(-b).
    y=float(np.clip(u@v,-1.,1.))
    l=np.arange(0,86)
    c=2*ive(l+1,b)/b
    m=l/b+ive(l+2,b)/ive(l+1,b)
    mp=1+l*(l+2)/b**2-3*m/b-m*m
    assert max(mp*b*b)<1.5+1e-8
    assert max(abs(mp)*b*b/(1+l*(l+2)/b))<5
    z=(l+1)*eval_chebyu(l,y)
    d=np.zeros_like(z)
    t=np.zeros_like(z)
    d[1:]=2*(l[1:]+1)*eval_gegenbauer(l[1:]-1,2,y)
    t[2:]=8*(l[2:]+1)*eval_gegenbauer(l[2:]-2,3,y)
    p=v-y*u
    q=u-y*v
    J=np.eye(4)-np.outer(u,u)-np.outer(v,v)+y*np.outer(u,v)
    A=(c@(m*m*z))*np.outer(u,v)
    A+=((c@(m*d))/b)*(np.outer(p,v)+np.outer(u,q))
    A+=((c@t)*np.outer(p,q)+(c@d)*J)/(b*b)
    k=np.exp(b*(y-1))
    H=c@(mp*z)
    target=(np.outer(v,u)+(np.eye(4)-y*np.outer(u,v))/b)*k-np.outer(u,v)*H
    assert abs(c@z-k)<1e-11
    assert abs(c@(m*z)-y*k)<1e-11
    assert abs(A-target).max()<2e-10
    cnt["mixed_derivative_entries"]+=16


def tilt(b,l,cnt):
    # Quadrature using two separate Jacobi weights, with and without
    # the reciprocal tilt. Avoid a singular endpoint in the integral.
    h=l+1.5
    def stats(a):
        x,w=roots_jacobi(100,h-1,h-1-a)
        w*=np.exp(b*(x-1))
        mass=w.sum()
        w/=mass
        T=1-x
        mean=w@T
        return mass,mean,w@((T-mean)**2)
    z,u,v=stats(0)
    Z,U,V=stats(1)
    L=Z/z
    rhs=1.5-(h-1)*(L*U+2*b*L**2*V)
    assert abs(b*b*v-l-rhs)<2e-8
    assert b*U<=h+1e-8 and b*b*V<=h+1e-8
    assert L<=(2*h-1)/(2*h-2)+1e-9
    cnt["tilted_variances"]+=1


def radial(b,t,cnt):
    x,w=roots_jacobi(196,0.5,0.5)
    w/=w.sum()
    l=np.arange(90)
    P=eval_chebyu(l[:,None],x[None,:])
    r=ive(l+1,b*t)/ive(l+1,b)*np.exp(b*(t-1))/t
    assert np.isfinite(r).all()
    ker=((l+1)*r)@P
    assert ker.min()>-1e-9
    mass=w@ker
    assert abs(mass-r[0])<1e-10
    for a in np.linspace(0,1,24):
        v=b*np.sqrt((1-a*a)*(1-x*x))
        M=np.ones_like(v)
        if a<1:
            M=np.sinh(v)/v
        avg=w@(ker*(np.exp(b*a*(1-x))*M-1))
        assert abs(avg-(np.exp(b*a*(1-t))-mass))<1e-8
        cnt["angular_plane_averages"]+=1


def chord(cnt):
    for k in range(1,85):
        s=F(k,42)
        # 2*(sqrt(1+2s^2)-1)<s after squaring.
        assert (4*(1+2*s*s)<(2+s)**2)==(s<F(4,7))
        for j in range(k,85):
            r=F(j,42)
            z=(r*r*(1-r*r/4))*(1-s*s/4)
            assert z>=(s-s*r*r/4)**2
            cnt["exact_chord_bounds"]+=1

def charge(cnt):
    # Two links with the same endpoints and the non-abelian finite group S3.
    items=list(permutations(range(3)))
    N=len(items)
    X=list(product(range(N),repeat=2))
    def mul(a,b):
        x,y=items[a],items[b]
        return items.index(tuple(x[k] for k in y))
    inv=[next(j for j in range(N) if mul(i,j)==0) for i in range(N)]
    def perm(g,h):
        def f(x):
            return mul(mul(g,x),inv[h])
        return np.eye(len(X))[:,[X.index((f(x),f(y))) for x,y in X]]
    # Class by number of fixed points, indexed as identity, transposition, cycle.
    types=[{3:0,1:1,0:2}[sum(i==j for i,j in enumerate(x))] for x in items]
    dims=[1,1,2]
    ch=np.array([[1,1,1],[1,-1,1],[2,0,-1]])
    Q=[sum(d*ch[j,types[g]]*perm(g,h) for g,h in X)/N**2 for j,d in enumerate(dims)]
    P=Q[0]
    for A in Q:
        assert np.max(abs(A@A-A))<1e-10
    base=np.ones((N,N))/N+0.7*np.eye(N)
    root=np.kron(base,base)
    W=np.diag([np.exp(float(mul(x,inv[y])==0)) for x,y in X])
    R=root@W@root
    for n in (4,5,7):
        tail=np.linalg.matrix_power(R,n-1)
        rho=R@tail
        Z=np.trace(rho@P)
        for h in range(N):
            U=np.eye(len(X))[:,[X.index((mul(h,x),y)) for x,y in X]]
            actual=np.trace(root@U.T@W@U@root@tail@P)/Z
            tot=prob=0
            for A,d in zip(Q,dims):
                p=np.trace(rho@P@U.T@A@U@P)/Z
                e=np.trace(U.T@A@R@A@U@tail@P)/Z
                assert np.trace(rho@A)<=Z*d*d+1e-8
                assert p>=-1e-10 and e>=-1e-10
                assert e<=d**(2/n)*max(0,p)**(1-1/n)+1e-9
                tot+=e
                prob+=p
                cnt["charge_holder_terms"]+=1
            assert abs(prob-1)+abs(tot-actual)<1e-10
            cnt["rotated_cut_identities"]+=1


def strip(rng,cnt):
    # Artificial interaction on a cycle, product clock on five bits.
    N=5
    states=np.array(list(product((-1,1),repeat=N)))
    def product_op(local):
        A=np.ones((1,1))
        for a in local:
            A=np.kron(A,a)
        return A
    eye=np.eye(2)
    flip=1-eye
    for _ in range(12):
        n=int(rng.integers(4,12))
        w=np.exp((states*np.roll(states,1,axis=1))@rng.normal(size=N)*0.2)
        W=np.diag(w)
        L=product_op([eye+rng.uniform(0.05,0.33)*flip for _ in range(N)])
        T=L@W@L
        Z=np.trace(np.linalg.matrix_power(T,n))
        theta=L@np.linalg.matrix_power(T,n-1)@L/Z
        Y=[product_op([flip if i==j else eye for i in range(N)]) for j in range(N)]
        M=np.array([[np.trace((W@a@np.diag(1/w)@b@W-a@W@b)@theta)
                     for a in Y] for b in Y])
        assert abs(M-M.T).max()<1e-9
        assert np.linalg.eigvalsh(M).min()>-1e-10
        assert abs(M[np.arange(N),(np.arange(N)+2)%N]).max()<1e-11
        for _ in range(10):
            h=rng.normal(size=N)
            X=sum(s*y for s,y in zip(h,Y))
            d=np.array([np.trace(X@np.linalg.matrix_power(T,l)@X@
                       np.linalg.matrix_power(T,n-l))/Z for l in range(n)])
            D=d[0]-d[1]
            assert 2*D<=h@M@h+1e-8
            c=np.fft.fft(d).real*np.sin(np.pi*np.arange(n)/n)**2
            assert c.max()<=D+1e-9 and c.min()>-1e-9
            cnt["strip_sparse_forms"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(291209)
    chord(cnt)
    for b in (1.,1.5,3.,6.,12.,32.,64.):
        for l in range(1,25):
            tilt(b,l,cnt)
        for u,v in normalized(rng.normal(size=(60,2,4))):
            for w in (v,u,-u):
                mixed(b,u,w,cnt)
    for b,t in product((1.,2.,5.),(.4,.62,.82)):
        radial(b,t,cnt)
    charge(cnt)
    strip(rng,cnt)
    s=json.dumps({"counts":cnt, "scope":"Checks of formulas and finite examples. No inference of infinite-volume dynamics."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

