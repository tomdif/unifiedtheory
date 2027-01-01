"""Finite checks for the ball response, weighted Maxwell spectrum and localization constants."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, prod

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_ball_response_checks.json"


# Polynomials in four variables with alternating covector indices.
def derivative(f, adjoint=False):
    out = Counter()
    for (a, idx), c in f.items():
        for j in range(4):
            if (j in idx) != adjoint or not a[j]:
                continue
            b = list(a)
            b[j] -= 1
            s = (-1)**(sum(i < j for i in idx) + int(adjoint))
            face = tuple(sorted(set(idx) ^ {j}))
            out[tuple(b),face] += c*s*a[j]
    return {k:v for k,v in out.items() if v}


def multiply_ball(f):
    out = Counter(f)
    for (a, idx), c in f.items():
        for j in range(4):
            b = list(a)
            b[j] += 2
            out[tuple(b),idx] -= c
    return {k:v for k,v in out.items() if v}


def laplace(f):
    out = Counter()
    for (a, idx), c in f.items():
        for j in range(4):
            if a[j] >= 2:
                b = list(a)
                b[j] -= 2
                out[tuple(b),idx] += a[j]*(a[j]-1)*c
    return out


def fischer(f,g):
    return sum(c*g.get((a,idx),0)*prod(factorial(t) for t in a)
               for (a,idx),c in f.items())


def ball_mean(a):
    if any(z%2 for z in a):
        return Q(0)
    return Q(prod(prod(range(1,z,2)) for z in a), prod(range(6,5+sum(a),2)))


def integrate(f,g,weight=False):
    ans = Q(0)
    for (a,idx),c in f.items():
        for (b,id2),d in g.items():
            if idx == id2:
                abc = tuple(x+y for x,y in zip(a,b))
                val = ball_mean(abc)
                if weight:
                    val *= Q(2,6+sum(abc))
                ans += c*d*val
    return ans


def form_checks(cnt,rng):
    for k in range(1,5):
        for j in range(6):
            basis = []
            for a in product(range(j+2),repeat=4):
                if sum(a) != j+1:
                    continue
                for idx in combinations(range(4),k-1):
                    x = derivative({(a,idx):1})
                    if x:
                        basis.append(x)
            for f in basis:
                assert not derivative(f)
                t = derivative(multiply_ball(f),True)
                L = derivative(t)
                assert not derivative(L)
                assert max(sum(a) for a,_ in L)==j
                assert integrate(t,t)==integrate(f,L,True)
                assert integrate(t,t)>=2*k*integrate(f,f,True)
                if not j:
                    assert L=={i:2*k*v for i,v in f.items()}
                cnt["exact_closed_form_tests"] += 1
            for _ in range(10):
                def draw():
                    a = Counter()
                    for f in basis:
                        scale = int(rng.integers(-3,4))
                        for key,v in f.items():
                            a[key] += scale*v
                    return {key:v for key,v in a.items() if v}
                f,g = draw(),draw()
                L = derivative(derivative(multiply_ball(f),True))
                rhs = (2*(k+j)*fischer(f,g)+fischer(laplace(f),laplace(g))
                       +2*fischer(derivative(f,True),derivative(g,True)))
                assert fischer(L,g)==rhs
                cnt["polarized_top_identities"] += 1
    # Linear closed three-form from the harmonic potential x_1 x_2.
    f = {((0,1,0,0),(1,2,3)):1, ((1,0,0,0),(0,2,3)):-1}
    assert not derivative(f) and not derivative(f,True)
    assert derivative(derivative(multiply_ball(f),True)) == {i:8*v for i,v in f.items()}
    cnt["rate_four_thirds_witness"] += 1


def constants(cnt):
    z = {(tuple([0]*4),()):1}
    p = multiply_ball(z)
    I = integrate(p,z)
    M = integrate(p,p)
    J = integrate(derivative(p),derivative(p))
    assert I==Q(1,3) and M==Q(1,6) and J==8*I
    for den in [2,5,11,31,101,1001]:
        gain = Q(1,den)
        K = 2*I*(1-gain)
        assert (3*I-K-J/8)/M == 4*gain
        cnt["exact_localization_constants"] += 1
    for degree in range(1,7):
        rates = [Q(n,6) for n in (0,6,8,9)]
        for values in product(rates,repeat=degree):
            x = sum(values)
            assert x*x-3*x+4*x/(1+x)==x*(x-1)**2/(1+x)
            assert x/2-x/(1+x) >= (x/14 if x>1 else 0)
            assert (x==1)==(values.count(1)==1 and values.count(0)==degree-1)
            cnt["exact_tensor_rates"] += 1


def matrix_checks(cnt,rng):
    for n in [3,5,9,15]:
        eye = np.eye(n)
        for _ in range(40):
            x = rng.normal(size=(n,2*n))
            x /= np.linalg.norm(x,axis=0)
            T = x@x.T
            A = (x*rng.random(2*n))@x.T
            C = A+0.17*T
            assert np.linalg.norm(A@C-C@A)>1e-8
            d0 = eye-np.linalg.inv(eye+A)
            d = eye-np.linalg.inv(eye+C)
            assert np.linalg.eigvalsh(d-d0)[0]>-1e-11
            assert np.linalg.eigvalsh(A@A-3*A+4*d)[0]>-1e-11
            h = rng.normal(size=n)
            u = np.linalg.solve(eye+C,h)
            assert abs(h@d@h-(h-u)@(h-u)-u@C@u)<1e-10
            cnt["noncommuting_response_checks"] += 1


def profiles(cnt):
    previous = 1
    for R in [4,6,8,12,16,20]:
        axis = np.arange(-R-1,R+2,dtype=np.int64)**2
        x = axis[:,None,None,None]+axis[None,:,None,None]
        p = np.maximum(R**2-x-x.reshape(1,1,len(axis),len(axis)),0)
        def shift(a,i):
            return np.roll(a,1,axis=i)
        w = p+shift(p,0)
        v = p+shift(p,1)
        D = int((w*w).sum())
        O = int((w*shift(w,1)).sum())
        A = int((w*v).sum())
        assert D>O>0 and 2*A==D+O
        assert sum(int((p+shift(p,i)).sum()) for i in range(4))==8*int(p.sum())
        assert 4*int(np.count_nonzero(w))<=4*(2*R)*(2*R-1)**3
        # The two end averages have denominator 2*R^2. Normalize lengths by R.
        vals = [int(p.sum())/R**6,D/(4*R**8),(D-O)/(4*R**6)]
        targets = [np.pi**2/6,np.pi**2/12,np.pi**2/6]
        err = max(abs(q/r-1) for q,r in zip(vals,targets))
        assert err < 1.5/R
        previous = err
        cnt["endpoint_overlap_meshes"] += 1
    assert previous<0.05


def pair_checks(cnt):
    # Partial arctangent series in Machin's formula.
    def partial(n,k):
        return sum(Q((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(k))
    lo = 16*partial(5,8)-4*partial(239,5)
    hi = 16*partial(5,9)-4*partial(239,4)
    assert Q(333,106)<lo<hi<Q(355,113)
    for pi in [lo,hi]:
        # Integrals of even sine powers from zero to pi/4.
        integ = pi/4
        for n in [2,4,6]:
            integ = (n-1)*integ/n-Q(1,n*2**(n//2))
            if n==4:
                fourth = integ
        ratio = 8*(fourth-Q(2,5)*integ-Q(1,20))/pi
        assert ratio == Q(1,2)-5/(3*pi)
        assert Q(-3052,100000)<ratio<Q(-305,10000)
        tau = Q(3,200)
        lower = -ratio-tau-2*Q(1,10000)/tau
        assert lower>Q(216,100000)
        assert 2*lower/(1+tau/2+1/tau)>Q(6,100000)
        cnt["rational_lens_endpoints"] += 1
    q,k = Q(1,10000),Q(1,100000)
    assert 1+q/2 < Q(10001,10000)**2
    assert q/2+2*k < Q(837,100000)**2
    assert q+2*k+(1+Q(10001,10000))*Q(837,100000)<Q(17,1000)
    # Signed correlations on the nonperiodic lattice, shifted by (R,R,0,0).
    for R in [5,8,11,14,18]:
        a = np.arange(-R,R+1,dtype=np.int64)**2
        x = a[:,None]+a[None,:]
        p = np.maximum(R**2-x[:,:,None,None]-x[None,None,:,:],0)
        den = num = 0
        for j in range(4):
            u = np.diff(p,axis=j)
            den += int((u*u).sum())
            num += int((u[R:,R:]*u[:-R,:-R]).sum())
        assert num<0
        assert abs(Q(num,den)-ratio)<Q(1,4*R)
        cnt["lattice_lens_gradients"] += 1


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    rng = np.random.default_rng(894)
    constants(cnt)
    matrix_checks(cnt,rng)
    form_checks(cnt,rng)
    profiles(cnt)
    pair_checks(cnt)
    s=json.dumps({"counts":cnt, "scope":"Exact polynomial, spectral and geometric controls plus finite matrix checks. No physical gap certified."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

