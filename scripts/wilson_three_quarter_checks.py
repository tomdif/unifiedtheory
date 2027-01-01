"""Finite checks for score tails, near-parallel derivatives and the quadratic face."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from itertools import combinations
from fractions import Fraction as F
from wilson_paired_gauge_checks import check, conj, quat, rot


if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_three_quarter_checks.json"


def unit(q):
    return q/np.sqrt((q*q).sum(axis=-1,keepdims=True))


def turn(x):
    r=np.sqrt((x*x).sum(axis=-1,keepdims=True))
    return np.concatenate((np.cos(r),np.sin(r)/r*x),axis=-1)


def cross(v):
    return np.cross(2*v,np.eye(3)).T


def face(q):
    return quat(quat(q[0],q[1]),conj(quat(q[3],q[2])))


def get_directions(U):
    for i in range(len(U)):
        for h in np.eye(4)[1:]:
            a=0*U
            a[i]=quat(h,U[i])
            yield a


def deriv(f,U):
    return np.stack([(f(U+1j*1e-18*h).imag/1e-18).flatten()
                     for h in get_directions(U)],axis=1)


def density(cnt,rng):
    for _ in range(24):
        g=.18
        U=unit(rng.normal(size=(4,4)))
        L=rng.normal(size=(12,16))/4
        a=rng.normal(size=12)
        V=lambda q: np.sin(a+L@q.flatten()).reshape((4,3))
        S=lambda q: np.array(1-face(q)[0])
        D=deriv(V,U)
        h=V(U)
        score=deriv(S,U).flatten()/g
        div=score@h.flatten()-g*np.trace(D)
        def run(t):
            T=lambda q: quat(turn(-t*g*V(q)),q)
            W=T(U)
            local=lambda q: quat(T(q),conj(W))[:,1:]
            J=deriv(local,U)
            R=np.zeros_like(J)
            B=np.zeros_like(J)
            for i in range(4):
                z=slice(3*i,3*i+3)
                R[z,z]=rot(turn(-t*g*h[i]),np.eye(3)).T
                # Integrated adjoints via power series.
                K=t*g*cross(h[i])
                power=np.eye(3)
                for j in range(16):
                    B[z,z]+=power
                    power=power@K/(j+2)
            check(J,R@(np.eye(12)-t*g*B@D))
            sig,ld=np.linalg.slogdet(J)
            assert sig>0
            cnt["jacobians"]+=1
            return ld+(S(U)-S(W))/(g*g)
        for t in [.003,.01,.05]:
            p,m=run(t),run(-t)
            budget=(np.sum(h*h)+g*g*np.sum(D*D))
            assert max(abs(p-t*div),abs(m+t*div))<=10*budget*t*t
            assert abs((p-m)/(2*t)-div)<=10*budget*t*t
            cnt['density_pairs']+=1


def anchored(cnt,rng):
    # Two starts, two coinciding targets and two routes to each target.
    # Link j connects vertex edges[j][0] to edges[j][1].
    edges=[(0,1),(1,2),(2,3),(3,1),(1,4),(0,2),(0,4),(4,2)]
    routes=[
        [[(0,1),(1,1)],[(5,1)],[(0,1),(4,1)],[(6,1)]],
        [[(2,-1)],[(3,1),(1,1)],[(2,-1),(7,-1)],[(3,1),(4,1)]]]
    def count(row):
        z=np.zeros(len(edges))
        for path in row:
            for j,a in path:
                z[j]+=a/len(row)
        return z
    c=count(routes[0])-count(routes[1])
    def P(q):
        def word(path):
            v=np.eye(4)[0]
            for j,sign in path:
                v=quat(v,q[j] if sign>0 else conj(q[j]))
            return v
        a=np.stack([word(p) for p in routes[0]])
        b=np.stack([word(p) for p in routes[1]])
        return unit(quat(a,conj(b)).mean(axis=0))
    def diff(q):
        p=P(q)
        return deriv(lambda x:quat(P(x),conj(p))[1:],q)
    for _ in range(16):
        G=unit(rng.normal(size=(5,4)))
        U=np.stack([quat(G[x],conj(G[y])) for x,y in edges])
        O=lambda j:quat(G[0],conj(G[edges[j][0]]))
        expected=np.concatenate([c[j]*rot(O(j),np.eye(3)).T
                                 for j in range(len(edges))],axis=1)
        check(P(U),quat(G[0],conj(G[3])))
        check(diff(U),expected)
        cnt['signed_visit_matrices']+=1
        v=rng.normal(size=(len(edges),3))
        for t in [1e-3,1e-4]:
            J=diff(quat(turn(t*v),U))
            assert np.max(np.abs(J-expected))<20*t
            cnt['perturbed_path_derivatives']+=1


def wedge(cnt,rng):
    p=rng.integers(-70,71,(1500,4,3))
    z=np.roll(p,-1,axis=1)-p
    v=sum(np.cross(z[:,i],z[:,j]) for i,j in combinations(range(4),2))
    d=np.cross(p,z).sum(axis=1)
    assert np.array_equal(v,d)
    cnt["integral_face_wedges"]+=len(v)
    g=2**-13
    a=rng.normal(size=(650,4,3))
    z=a*np.array([1,1,-1,-1])[None,:,None]
    def term(x):
        return face(turn(x*a).swapaxes(0,1))[:,1:]
    check((term(g)+term(-g))/(2*g*g),
          sum(np.cross(z[:,i],z[:,j]) for i,j in combinations(range(4),2)),1e-5)
    cnt["quadratic_face_signs"]+=len(a)


def exponents(cnt):
    g=-F(1,2)
    for k in range(1,240):
        v=F(2,3)+F(k,12*240)
        d=(F(3,4)-v)/4
        s=F(1,4)-d
        t=2*s
        h=g+d-s
        assert F(1,6)<s<F(1,4)
        assert max(-2*s,g+s,2*g+2*s)-h==F(1,2)-3*d
        assert max(v+h,v+2*g+s,g+2*s,g+s,2*g+3*s)==-2*d
        assert v+2*g+2*s>0
        assert max(h-g,g+s)<0
        cnt['strict_margins']+=1
        for i in range(0,36):
            r=s*(1+F(i,35))
            assert max(-2*s,g,g+s,s-2*r,2*g+s)+r/2<=0
            assert max(r/2-2*s,r/2+s-2*r,g+r/2,2*g+r/2+s,g+s)<=s-r
            assert max(2*s-2*r, -s, s/2-r, g,2*g+2*s)<=s-r
            assert max(-r,g+s,2*g+r)<=-s
            cnt['band_exponents']+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(324152)
    density(cnt,rng)
    anchored(cnt,rng)
    wedge(cnt,rng)
    exponents(cnt)
    s=json.dumps({"counts":cnt, "scope":"algebra and finite diagnostics for a charge estimate, no continuum conclusion"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

