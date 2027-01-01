"""Diagnostics for WILSON_SHIFT_SWEEPS.md. These do not certify an infrared rate."""
import argparse
from collections import Counter
from itertools import product
import json
import math
import os

import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr

if not __debug__:
    raise RuntimeError("Assertions are required")
counts=Counter()


def integrate(f,l,r):
    return quad(f,l,r,epsabs=1.e-11,epsrel=1.e-11,limit=160)[0]


def gaussian_bounds():
    for sigma in (.09,.14,.22,.35,.5,.7,1.):
        for ell in (.05,.2,.5,.7,.9,1.):
            def scaled(t):
                b=ndtr((t+ell)/sigma)-ndtr((t-ell)/sigma)
                return (2*math.sqrt(2*math.pi)*b*b*
                        math.exp(((t-ell)**2-1)/(2*sigma**2))/
                        (sigma**2*(1+math.exp(-2*t*ell/sigma**2))))
            # Scaled central and tail integral to twelve Gaussian deviations.
            bound=2*(integrate(scaled,0,ell)+integrate(scaled,ell,ell+12*sigma))
            assert 0<=bound<30
            counts['mixture_bounds']+=1
    for beta in (1.,1.7,3.,14.,70.,120.):
        def scaled_cost(s):
            v=s*(1-s)/beta
            return math.exp(2*beta-.5/v)/(16*beta*v**1.5)
        value=integrate(scaled_cost,0.,1.)
        assert abs(value-math.sqrt(8*math.pi)/16)<1.e-10
        counts['clock_integrals']+=1


def differential():
    # Scalar crossing with an involution x -> -x and even combined arms.
    for beta in (.35,1.,2.2,6.):
        for s in (.23,.43,.5,.72):
            def terms(t):
                v=t*(1-t)/beta
                total=grad=0.
                for x,y in product((-1.,1.),repeat=2):
                    p=math.exp(beta*x*y)/(4*math.cosh(beta))
                    def f(u):
                        w=math.tanh(beta*((1-t)*x+t*y+math.sqrt(v)*u)/t)
                        return math.exp(-.5*u*u)/math.sqrt(2*math.pi),w
                    total+=p*integrate(lambda u:f(u)[0]*f(u)[1]**2,-12,12)
                    grad+=p*integrate(lambda u:f(u)[0]*(1-f(u)[1]**2)**2,-12,12)
                return total,grad*beta/(t*t)
            step=2.e-5
            slope=(terms(s+step)[0]-terms(s-step)[0])/(2*step)
            assert abs(slope+terms(s)[1])<4e-8
            counts['differential_checks']+=1


def masks(beta):
    # Retained sign bits on a row with two sites interchanged by H.
    states=list(product((-1,1),repeat=2))
    sites=list(product(states,repeat=2))
    sets=list(product((False,True),repeat=2))
    def a(x):
        return math.exp(.8*x[0]-.25*x[1]+.24*x[0]*x[1])
    def arm(x):
        return a(x)+a(x[::-1])
    p=math.exp(-2*beta)
    score=np.array([(a(x)-a(x[::-1]))/arm(x) for x,y in sites])
    law=np.array([arm(x)*math.exp(beta*np.dot(x,y)+.21*y[0]*y[1]) for x,y in sites])
    law/=law.sum()
    assert abs(law@score)<1.e-12
    def proj(label):
        labels=[label(x,y) for x,y in sites]
        q=np.array([[law[j] if b==a else 0. for j,b in enumerate(labels)] for a in labels])
        return q/q.sum(axis=1)[:,None]
    def markprob(x,y,S):
        return math.prod((math.exp(-beta*(1+u*v)) if flag else
                          1-math.exp(-beta*(1+u*v))) for u,v,flag in zip(x,y,S))
    def maskprob(E):
        return math.prod(p if bit else 1-p for bit in E)
    def make_mark(x,y,S,E):
        total=1.
        for u,v,b,e in zip(x,y,S,E):
            if e:
                total*=int(b)
            else:
                r=(math.exp(-beta*(1+u*v))-p)/(1-p)
                total*=r if b else 1-r
        return total
    for x,y in sites:
        for S in sets:
            sim=sum(maskprob(E)*make_mark(x,y,S,E) for E in sets)
            assert abs(sim-markprob(x,y,S))<1e-13
            counts["erasure_simulations"]+=1
    # Check the entire posterior law given a marked cut.
    xi=law@(score**2)
    nxt=law@((proj(lambda x,y:y)@score)**2)
    residual=0.
    for mask in sets:
        for visible in product((-1,1),repeat=2-sum(mask)):
            joint=np.zeros((4,4))
            for j,(x,y) in enumerate(sites):
                if tuple(u for u,b in zip(x,mask) if not b)==visible:
                    joint[states.index(x),states.index(y)]=law[j]*markprob(x,y,mask)
            z=joint.sum()
            assert z>0.
            assert np.max(np.abs(joint-np.outer(joint.sum(axis=1),joint.sum(axis=0))/z))<1.e-12
            xx=np.array([(a(x)-a(x[::-1]))/arm(x) for x in states])
            residual+=(joint.sum(axis=1)@xx)**2/z
            counts["conditional_factorizations"]+=1
    def retain(E,x,y):
        return tuple((u,v) for u,v,e in zip(x,y,E) if not e)
    kernel=sum(maskprob(E)*proj(lambda x,y:retain(E,x,y)) for E in sets)
    c1=(law*score)@kernel@score
    assert xi+1.e-11>=c1>=residual-1e-11 and residual>=nxt-1e-11 and nxt>0
    assert np.max(np.abs(law@kernel-law))<1.e-12
    for k in (1,2,4,17,101):
        ck=(law*score)@np.linalg.matrix_power(kernel,k)@score
        assert ck/xi+1e-11>=(c1/xi)**k
        counts["update_comparisons"]+=1
    return dict(beta=beta,after_move=round(nxt/xi,9),after_mask=round(c1/xi,9))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--lean",action="store_true")
    args=ap.parse_args()
    gaussian_bounds()
    differential()
    rows=[masks(b) for b in (.3,.75,1.,1.5,2.,3.,5.)]
    print(json.dumps(dict(scope="Scalar integrals and finite conditional updates only.",
                          counts=dict(counts),rows=rows),sort_keys=True,indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS=("ShiftSweeps",)
        replay.verify_lean(os.environ.copy())


if __name__=="__main__":
    main()
