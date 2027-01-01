"""Boundary law controls, scalar variational estimate and Maxwell layer diagnostics."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from math import prod, sqrt

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_shell_resampling_checks.json"


def arithmetic(cnt):
    def sphere(a):
        return Q(prod(prod(range(1,z,2)) for z in a),prod(range(4,4+sum(a),2)))
    d=1-4*sphere([4])
    c=1-8*sphere([4])+4*sphere([8])+12*sphere([4,4])
    assert d==Q(1,2) and c==Q(11,40)
    assert 1-sphere([2])==Q(3,4)
    l=Q(1,64)
    eta=8*l*l
    b=Q(1,88)
    assert eta==Q(1,512)
    assert (sum(Q(1,prod(range(1,j+1))) for j in range(6)))**8 > 1+1/eta
    # Integrate f=(1-u)^2 on the normalized outer shell.
    f=lambda n: 2*l/(2*n+1)
    df2=2*l/(3*l*l)
    cross=2*Q(1,4)
    H=Q(1,2)+1+4*c+(1+2*l)**3*((c*df2+8*d*cross+16*f(2))/8+c*f(2)/eta)
    assert H==Q(71584969,13107200)
    gain=24*(b/8-H*b*b)
    norm=Q(1,8)+b+3*(1+2*l)**4*b*b
    assert gain==Q(217782693,12687769600) and gain>Q(1716,100000)
    assert norm<Q(14,100)
    assert 2*(gain-Q(17,1000))/(4*norm)>Q(1,2000)
    cnt["exact_floor_witnesses"]+=1
    # Relative to area one, test w=r^k in the bulk and on the boundary.
    for k in range(0,101,2):
        assert -Q(2*k,8*(k+4)) == Q(1,k+4)-Q(1,4)
        cnt["radial_distribution_identities"]+=1
    for i in range(1,65):
        u=Q(i,128)
        # M(w)/I for the two-sided unit tent of half-width u.
        assert 24*u*(Q(1,3)+3*u*u*Q(1,30)) == 8*u+Q(12,5)*u**3
        cnt["shell_weight_integrals"]+=1


def projections(cnt,rng):
    for n in range(3,16):
        for _ in range(8):
            def proj():
                z=np.linalg.qr(rng.normal(size=(n,n)))[0][:,:int(rng.integers(1,n))]
                return z@z.T
            Qs=np.stack([proj() for _ in range(7)])
            h=rng.normal(size=n)
            def op(w):
                return np.einsum("i,ijk->jk",w,Qs)
            p=rng.uniform(0,1,size=7)
            C=p+0.002
            v=rng.normal(size=7)
            A=op(p)
            H=op(C)
            F=op(v)
            one=np.eye(n)
            y=2*A@np.linalg.solve(one+A,h)
            u=np.linalg.solve(one+H,h)
            def norm(x):
                return np.sum(x*x)
            def check(a,b):
                np.testing.assert_allclose(a,b,atol=1e-10,rtol=1e-10)
            check(norm(A@h)-3*h@A@h+2*h@y,norm(A@h-y)+(h-y)@A@(h-y))
            qi=Qs@h
            E=np.sum(qi*qi,axis=1)
            lhs=h@(h-u)-2*h@F@h+norm(F@h)+(v*v/C)@E
            rhs=norm(h-u-F@h)+C@np.sum((Qs@u-(v/C)[:,None]*qi)**2,axis=1)
            check(lhs,rhs)
            weights=rng.integers(0,2,size=7)
            w=v*weights
            T=op(weights)
            s=rng.uniform(0.0001,2.0)
            g=np.linalg.solve(one+s*T,y)
            b=op(w)@h
            bound=2*y@b-norm(b)-(w*w)@E/s
            check(y@(y-g)-bound,norm(y-g-b)+s*weights@np.sum(
                (Qs@g-(w/s)[:,None]*qi)**2,axis=1))
            assert -1e-9<=y@(y-g)<=h@A@h+1e-9
            cnt["noncommuting_projection_systems"]+=1


def quadrature(a,b,m=96):
    x,w=np.polynomial.legendre.leggauss(m)
    return (a+b+(b-a)*x)*0.5,w*((b-a)*0.5)

def layers(cnt):
    # Per unit sphere area. On a concentric outer ball r<2, compute
    # the exterior primal integral directly. No Wilson limit is simulated.
    for k in range(7,19):
        l=2.**(-k)
        y,w=quadrature(0,35)
        r=1+l*y
        exp=np.exp(-y)
        v=-exp
        vv=exp/l
        radial=-3*v/r
        tangential=-vv-2*v/r
        eta=6*l*l
        curl=0.75*v**2/6
        potential=eta*(0.25*(1-radial/6)**2+0.75*(1-tangential/6)**2)
        primal=np.dot(w,r**3*(curl+potential-eta))
        assert abs(primal-1/8)<2*l
        # Direct scalar layer and tangential correction costs.
        scalar=np.dot(w,r**3*(v*v/8+exp**2/8))
        vector=np.dot(w,r**3*0.75*((v+l*exp/r)**2/6+exp**2/6))
        assert abs(scalar-1/8)<l and abs(vector-1/8)<l
        # Angular mean of the jump after excluding normal derivatives.
        assert abs(0.75/3-vector-1/8)<l
        shell=sum(np.dot(w,(1+sign*l*y)**3*(v*v/8+exp**2/8))
                  for sign in [-1,1])
        assert abs(shell-1/4)<l*l
        assert 3*sqrt(eta/6)>3*sqrt(eta/8)
        cnt["small_floor_radial_layer_quadratures"]+=1


def mixed_pairs(cnt,rng):
    # Integrate the translated quartics independently in the centered coordinate.
    for b in [Q(1,4),Q(1,2),Q(3,4),Q(1)]:
        for i in range(81):
            s=Q(i,32)
            h=max(b-s/2,0)
            a=b**2-s**2/4
            integral=2*(a*a*h-(2*a+s*s)*h**3/3+h**5/5)
            assert integral==max(2*b-s,0)**3*(4*b*b+6*b*s+s*s)/30
            loss=16*b**5/15-integral
            assert loss>=4*b**3*s**2/3-2*b*b*s**3/3
            cnt["exact_overlap_slices"]+=1
    # Conditional product law on a separated pair. Sum over all four draws.
    for m in range(2,8):
        for n in range(2,8):
            a=rng.dirichlet(np.ones(m))
            b=rng.dirichlet(np.ones(n))
            H=rng.normal(size=(m,n))
            Z=H-(H@b)[:,None]-(a@H)[None,:]+a@H@b
            diff=(H[:,:,None,None]-H[:,None,None,:]-
                  H.T[None,:,:,None]+H[None,None,:,:])
            raw=np.einsum("i,j,k,l,ijkl",a,b,a,b,diff**2)
            np.testing.assert_allclose(raw,4*a@(Z**2)@b,atol=1e-12,rtol=1e-12)
            cnt["conditional_joint_draw_identities"]+=1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    arithmetic(cnt)
    projections(cnt,np.random.default_rng(91871))
    layers(cnt)
    mixed_pairs(cnt,np.random.default_rng(80408))
    s=json.dumps({"counts":cnt, "scope":"exact scalar checks and finite matrix and radial diagnostics only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

