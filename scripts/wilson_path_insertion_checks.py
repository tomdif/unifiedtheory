"""Check local occurrence derivatives, path suffix cancellation and endpoint brackets."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from wilson_second_price_checks import exp, inv, rot, qmul, skew

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_path_insertion_checks.json"


def normalize(q):
    return q/np.linalg.norm(q)


def path(U,sgn):
    # Clock, then arithmetic mean of a link and the adjacent transported one.
    M=normalize(U[1]+qmul(qmul(U[2],U[3]),inv(U[4])))
    return qmul(U[0],M if sgn>0 else inv(M))


def endpoint(cnt,rng):
    for s in (1,-1):
        for _ in range(10):
            U=exp(rng.normal(size=(5,3))*.18)
            v=rng.normal(size=(5,3))
            a,b,c,d,e=range(5)
            ix=np.array([a,b if s>0 else c,b if s>0 else c,d,c if s>0 else b])
            iy=np.array([b,c if s>0 else b,d,e,e])
            m=rot(path(U,s))
            h=2e-6
            def f(t):
                P=exp(t*v)
                return rot(path(qmul(qmul(P[ix],U),inv(P[iy])),s))
            # Derivative telescopes to the two endpoints, including for a
            # negative occurrence of a normalized transported midpoint.
            observed=(f(h)-f(-h))/(2*h)
            expected=2*(skew(v[a])@m-m@skew(v[c]))
            assert np.max(abs(expected-observed))<3e-9
            cnt['endpoint_cancellations']+=1


def insertion(cnt,rng):
    assert np.linalg.norm(np.cross(np.eye(3),np.eye(3)))==0
    for s in (1,-1):
        signs=[1,s*.5,s*.5,s*.5,-s*.5]
        for _ in range(6):
            u=normalize(rng.normal(size=3))
            long=rot(exp(rng.normal(size=3)))
            assert np.linalg.norm(long.T@long-np.eye(3))<2e-14
            tail=rot(exp(rng.normal(size=3)))
            vel=rng.normal(size=(5,3))*.33
            end=rng.normal(size=3)*.45
            for j,coeff in enumerate(signs):
                previous=None
                ratios=[]
                for g in (1/40,1/80,1/160,1/320):
                    U=exp(g*vel)
                    suffix=rot(exp(g*end))
                    def delta(t):
                        M=U.copy()
                        M[j]=qmul(exp(t*u),M[j])
                        return long@rot(path(M,s))
                    h=4e-6
                    jac=g*(delta(h)-delta(-h))/(2*h)
                    linear=2*g*coeff*long@skew(u)
                    assert np.linalg.norm(jac-linear)<30*g**2
                    cost=np.linalg.norm(jac@suffix@u)
                    assert cost<30*g*g
                    assert np.linalg.norm(long@jac.T@jac)<20*g*g
                    if previous is not None:
                        ratios.append(previous/cost)
                    previous=cost
                    cnt['short_suffix_insertions']+=1
                assert 3.4<ratios[-1]<4.6
                assert np.linalg.norm(jac@tail@u-linear@tail@u)<30*g*g
                if np.linalg.norm(skew(u)@tail@u)>.25:
                    assert np.linalg.norm(jac@tail@u)>.1*g
                    cnt['uncontrolled_suffix_controls']+=1
                cnt['quadratic_color_ratios']+=1


def monotone(cnt):
    for n in (2,5,31,74,1240):
        clocks=[(j,0,0,0) for j in range(n)]
        pts=np.asarray(clocks+
            [(n,j,0,0) for j in range(n)]+
            [(n,n,j,0) for j in range(n)]+
            [(n,n,n,j) for j in range(n)])
        rem=np.arange(4*n,0,-1)
        dist=np.max(n-pts,axis=1)
        assert np.all(rem<=4*dist)
        assert np.sum((1.+dist)**(-2))<7
        for j in (0,1,n,2*n,3*n,4*n-1):
            r=np.max(abs(pts-pts[j]),axis=1)
            assert np.sum((1.+r)**(-3))<8
            cnt['line_products']+=1
        cnt['suffix_lengths']+=len(dist)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng=np.random.default_rng(52716)
    endpoint(cnt,rng)
    insertion(cnt,rng)
    monotone(cnt)
    s=json.dumps({"counts":cnt, "scope":"finite quaternion derivative, endpoint, suffix and geometry tests only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

