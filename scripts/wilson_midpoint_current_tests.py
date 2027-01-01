"""Midpoint determinant, quaternion twists, radial correction and finite transfer checks."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product
from math import exp
from scipy.integrate import quad
from scipy.special import ive
from wilson_curvature_averages import mult, star

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_midpoint_current_tests.json"

def jacobian(cnt):
    rng=np.random.default_rng(7367)
    for n,b in product([4,8,20],[0.125,1.,12.,80.]):
        for trial in range(40):
            d=rng.normal(size=(n,n))
            if trial%4==1:
                d=d-d.T
            if trial%4==2:
                d=np.tril(d,-1)
            r=[0.01,0.3,0.95,0.998][trial//10]
            d*=r/np.linalg.norm(d,2)
            x,y,z=rng.normal(size=(3,n))
            shift=d@z+rng.normal(size=n)
            sq=lambda u:u@u
            I=np.eye(n)
            logabs=lambda a:np.linalg.slogdet(a)[1]
            assert all(np.linalg.slogdet(I+i*d)[0]==1 for i in [-1,1])
            lhs=(logabs(I+d)+logabs(I-d))/2
            lhs+=b*(sq(z-x)+sq(z-y)-sq(z-shift-x)-sq(z+shift-y))
            det=logabs(I-d@d)/2
            rhs=2*b*(shift@(y-x)-sq(shift))+det
            assert abs(lhs-rhs)<1.e-9
            assert det>=-np.sum(d*d)/(2*(1-r*r))-2.e-12
            if trial%4==1:
                assert det>0
                assert logabs(I-d@d.T)<0
                cnt["transpose_negative_controls"]+=1
            if trial%4==2:
                assert det==0.
            cnt["real_jacobians"]+=1


def quaternions():
    for a,b,c in [(0,0,0),(1,0,0),(2,-1,3),(4,2,-7),(-3,1,3)]:
        u=a*a+b*b+c*c
        yield tuple(Q(z,1+u) for z in (1-u,2*a,2*b,2*c))


def angular(cnt):
    dot=lambda a,b:sum(x*y for x,y in zip(a,b))
    add=lambda a,b:tuple(x+y for x,y in zip(a,b))
    scale=lambda z,a:tuple(z*x for x in a)
    for x,y,j,h,q in product(quaternions(),quaternions(),range(3),
                             [Q(1,40),Q(1,7),Q(3,5),Q(1)],[Q(1),Q(6,5),Q(3),Q(70)]):
        b=Q(11,2)
        z=(Q(1,9),Q(3,17),Q(-4,3),Q(1))
        c=(1-h*h)/(1+h*h)
        s=2*h/(1+h*h)
        t=1-c
        r=(c,)+tuple(s*(k==j) for k in range(3))
        u=mult(y,star(x))
        C,f=u[0],u[j+1]
        S=1-C
        xp,yp=mult(r,x),mult(star(r),y)
        M=scale(Q(1,2),add(x,y))
        Mp=scale(Q(1,2),add(xp,yp))
        d=add(Mp,scale(-1,M))
        assert dot(d,d)==t-c*t*C-s*t*f
        assert dot(xp,yp)==(1-2*s*s)*C+2*s*c*f
        Mpp=add(M,scale(-q,d))
        def sqdiff(v,w):
            return sum((i-k)**2 for i,k in zip(v,w))
        logW=b*(sqdiff(z,x)+sqdiff(z,y)-sqdiff(mult(star(r),z),x)-sqdiff(mult(r,z),y))
        logV=2*b*(sqdiff(z,M)-sqdiff(z,Mpp))
        rho=q/(1+q)
        a=2*b*rho*s*(1+q*t)
        L=rho*logW+(1-rho)*logV
        assert L==a*f-2*b*rho*t*(2+q*t)-2*b*rho*t*(q*c-1)*S
        assert L>=a*f-a*a*(1+q*S)/(2*b*rho)
        if q==1:
            assert L>=a*f-a*a/b
        cnt["rational_quaternion_twists"]+=1


def gram(cnt):
    rng=np.random.default_rng(548483)
    for n in [3,8,19]:
        for trial in range(4):
            L=rng.random((2*n,n))
            L/=np.linalg.norm(L,ord=2)
            U=L.T@L
            vals,Q0=np.linalg.eigh(U)
            if trial%2:
                Pi=Q0[:,-n//2:]@Q0[:,-n//2:].T
            else:
                Pi=np.eye(n)
            tr=lambda n:np.trace(Pi@np.linalg.matrix_power(U,n))
            assert abs(vals[-1]-1)<2.e-14
            for p in range(2,15):
                Z=tr(p)
                product=np.eye(n)
                for k in range(1,p):
                    A=L[rng.permutation(2*n)]
                    B=L[rng.permutation(2*n)]
                    T=A.T@B
                    product=product@T
                    z=np.trace(product@Pi@np.linalg.matrix_power(U,p-k))
                    assert abs(z)<=tr(p-k+1)+2.e-12
                    H=np.trace(np.linalg.matrix_power(U,p))/Z
                    assert abs(z)<=Z*H**((k-1)/p)+2.e-12
                    assert abs(Q0[:,-1]@product@Q0[:,-1])<=1+2.e-12
                    cnt["finite_step_products"]+=1


def cutoff(r):
    t=(r-.5)*8
    if t<=0:
        return 0.
    if t>=1:
        return 1.
    return exp(-1/t)/(exp(-1/t)+exp(-1/(1-t)))


def radial(cnt):
    # Haar S^3 average of exp(x cos(theta)) times the diagonal
    # harmonic (4 cos(theta)^2-1)/3 equals 2 I_3(x)/x.
    for b,m in product([8,16,32,64,128,256,512,1024],[.75,.875,1.]):
        def moment(mode):
            def integrand(r):
                x=4*b*r*m
                p=16*b*b*r**3*exp(-2*b*(r-m)**2)*ive(1 if mode==0 else 3,x)/x
                if mode in [0,1]:
                    return p
                a=1/(b*r*r)
                return p*cutoff(r)*(1+(1 if mode==2 else -1)*a+a*a/2)
            y,_=quad(integrand,0.,4.,points=[.5,.625,m],epsabs=2.e-13,epsrel=2.e-13)
            return y
        base,raw,corr,wrong=map(moment,range(4))
        assert abs(base-1)<5.e-12
        assert raw<1-0.25/b
        assert abs(corr-1)<2*exp(-b/40)+5.e-12
        if b>=64:
            assert abs(corr-1)<abs(raw-1)/3
            assert abs(corr-1)<abs(wrong-1)/4
            cnt["deconvolution_sign_controls"]+=1
        cnt["radial_integrals"]+=4


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    jacobian(cnt)
    angular(cnt)
    gram(cnt)
    radial(cnt)
    s=json.dumps({"counts":cnt, "scope":"rational algebra and numerical finite checks only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

