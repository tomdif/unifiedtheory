#!/usr/bin/env python3
"""Local Morse curvature and round-slab controls. See MORSE_NULL_ENERGY.md.

Run with python3 -B scripts/morse_null_energy.py. The symbolic calculation
uses the full curvature tensor, before specializing the Hessian. The numerical
calculation uses a separate connection implementation and a sphere cubature.
No data from a triangulated exotic manifold are used.
"""
from functools import lru_cache
import itertools
import json
import math
import os
from pathlib import Path
for name in ("VECLIB_MAXIMUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

import numpy as np
import sympy as s
from scipy.integrate import quad
from scipy.special import roots_jacobi
from scipy.stats import binom

I = range(4)
DATA = Path(__file__).resolve().parents[1]/"data"/"morse_null_energy.json"


def full_symbolic_tensor():
    # At |A x|=1, rotate the first axis to A x and diagonalize the
    # tangential block. The three time-space entries are arbitrary.
    C = s.Symbol("C", positive=True)
    a,b,d,e,p,q,h = s.symbols("a b d e p q h", real=True)
    H = s.diag(a,b,d,e)
    for j, z in enumerate((p,q,h),1):
        H[0,j] = H[j,0] = z
    X = s.symbols("x0:4", real=True)
    assert not (H.free_symbols & set(X))
    v = s.Matrix([1,0,0,0]) + H*s.Matrix(X)
    g = v.dot(v)*s.eye(4)-(1+C)*v*v.T
    zero = dict.fromkeys(X,0)
    m = g.subs(zero)
    mi = m.inv()
    assert m == s.diag(-C,1,1,1)

    @lru_cache(None)
    def dg(i,j,k):
        return g[i,j].diff(X[k]).subs(zero)

    @lru_cache(None)
    def dd(i,j,k,l):
        return g[i,j].diff(X[k],X[l]).subs(zero)

    @lru_cache(None)
    def low(i,j,k):
        return (dg(i,j,k)+dg(i,k,j)-dg(j,k,i))/2

    @lru_cache(None)
    def R(i,j,k,l):
        if i == j or k == l:
            return s.S.Zero
        second = (dd(i,l,j,k)+dd(j,k,i,l)-dd(i,k,j,l)-dd(j,l,i,k))/2
        return second+sum(mi[z,z]*(low(z,i,l)*low(z,j,k)-low(z,i,k)*low(z,j,l)) for z in I)

    ric = s.Matrix(4,4,lambda i,j:s.factor(sum(mi[z,z]*R(z,i,z,j) for z in I)))
    scalar = s.factor((mi*ric).trace())
    sch = ric/2-m*scalar/12

    def weyl(i,j,k,l):
        return R(i,j,k,l) - (m[i,k]*sch[j,l]+m[j,l]*sch[i,k]-m[i,l]*sch[j,k]-m[j,k]*sch[i,l])

    # Count all antisymmetric pair slots. m is diagonal at this point.
    pairs = list(itertools.combinations(I,2))
    W = {(i,j,k,l):s.factor(weyl(i,j,k,l)) for i,j in pairs for k,l in pairs}
    for (i,j,k,l), z in W.items():
        assert s.cancel(z-W[k,l,i,j]) == 0
        if sum(t == 0 for t in (i,j,k,l)) % 2:
            assert z == 0
    square = sum(4*z**2*math.prod(mi[i,i] for i in slot) for slot,z in W.items())
    t = s.Matrix([p,q,h])
    B = s.diag(b,d,e)
    L = 2*B**2-H.trace()*B-2*t*t.T
    L0 = L-s.eye(3)*L.trace()/3
    target = 2*((C+1)/C)**2*(L0**2).trace()
    assert s.cancel(square-target) == 0
    for i,j in itertools.product(range(3), repeat=2):
        assert s.cancel(W[0,i+1,0,j+1]+(C+1)*L0[i,j]/2) == 0

    axis = {a:1,p:0,q:0,h:0}
    assert ric[0,1].subs(axis) == 0
    ricKK = (ric[0,0]/C+ric[1,1]).subs(axis)
    def term(D):
        Q = b*D+b-D**2+D
        return -b*b+Q+(Q+2)/C
    assert s.cancel(ricKK-term(d)-term(e)) == 0
    for j,z in ((2,d),(3,e)):
        assert s.cancel((R(0,j,0,j)/C + R(1,j,1,j)).subs(axis)-term(z)) == 0
    return dict(curvature_slots=len(W), electric_tensor_identity=True, weyl_square_identity=True,
                odd_time_slots_zero=True, axis_section_identity=True,
                isotropic_Rkk=str(s.factor(ricKK.subs({b:-1,d:1,e:1}))))


def sphere_polynomial():
    # n is uniform in S^3 after the linear substitution y=A x.
    # Its squared coordinates have Dirichlet parameters (1/2,...,1/2).
    v = s.symbols("v0:4")
    x = s.symbols("z0:4")
    T,U,V,W = [sum(t**r for t in v) for r in range(1,5)]
    a,b,d,e = [sum(t**r*y for t,y in zip(v,x)) for r in range(1,5)]
    B1 = T-a
    B2 = U-2*b+a*a
    B3 = V-3*d+3*a*b-a**3
    B4 = W-4*e+4*a*d+2*b*b-4*a*a*b+a**4
    p = b-a**2
    q = d-2*a*b+a**3
    r = e-2*a*d+a*a*b-p*p
    expr = 2*(4*B4-4*T*B3+T*T*B2-8*r+4*T*q+4*p*p-(2*B2-T*B1-2*p)**2/3)
    terms = s.Poly(expr,*x).terms()
    result = sum(f*s.prod(s.rf(s.S.Half,k) for k in degs)/s.rf(2,sum(degs))
                 for degs,f in terms)
    z = [t-T/4 for t in v]
    target = s.Rational(26,45)*sum(t**2 for t in z)**2+s.Rational(8,15)*sum(t**4 for t in z)
    assert s.expand(result-target) == 0
    def value(spec):
        return s.factor(result.subs(dict(zip(v,spec))))
    x,y = s.symbols("x y", positive=True)
    assert value((-x,y,y,y)) == (x+y)**4/2
    assert value((-x,-x,y,y)) == s.Rational(32,45)*(x+y)**4
    return dict(dirichlet_monomials=len(terms), centered_quartic=True,
                one_three=str(value((-x,y,y,y))), two_two=str(value((-x,-x,y,y))),
                equal_absolute_eigenvalues=[str(value([-1]*i+[1]*(4-i))) for i in (1,2,3)])


def spectra():
    from fractions import Fraction as F
    ns = picks = eq = 0
    worst = None
    for spec in itertools.product((-4,-3,-2,-1,1,2,3,4),repeat=4):
        if min(spec) > 0 or max(spec) < 0:
            continue
        ns += 1
        for i in I:
            if abs(spec[i]) != min(map(abs,spec)):
                continue
            z = [F(t,spec[i]) for t in spec]
            b = max(t for t in z if t<0)
            for j in I:
                if z[j] != b:
                    continue
                assert b <= -1 and all(t>=1 or t<=b for t in z)
                for C in (F(1,100),F(1),F(3),F(100)):
                    R = 0
                    for k in I:
                        if k in (i,j):
                            continue
                        Q = b*z[k]+b-z[k]**2+z[k]
                        R += -b*b+Q+(Q+2)/C
                    assert R<=-6
                    assert (R == -6) == (len(set(map(abs,spec))) == 1)
                    worst = R if worst is None else max(worst,R)
                    picks += 1
                    eq += int(R == -6)
    return dict(ordered_spectra=ns, axis_width_checks=picks, equalities=eq, maximum=str(worst))


def coefficient(eigs,c):
    z = np.asarray(eigs,dtype=float)
    w = z-z.mean()
    angular = 26/45*np.sum(w**2)**2+8/15*np.sum(w**4)
    return float(2*math.pi**2*(1+c*c)**2/c**3*angular/abs(np.prod(z)))


def christoffel(metric,x):
    # Complex step first derivatives of independent metric routines.
    g = metric(x)
    dg = np.stack([metric(x+1j*1.e-25*e).imag/1.e-25 for e in np.eye(4)])
    low = (dg.transpose(1,0,2)+dg.transpose(1,2,0)-dg)/2
    return np.einsum("ia,ajk->ijk",np.linalg.inv(g),low)


def curvature(metric,x):
    # Fourth order symmetric derivative of the connection.
    g = metric(x)
    gi = np.linalg.inv(g)
    G = christoffel(metric,x)
    h = .0003
    def diff(e):
        return (christoffel(metric,x-2*h*e)-8*christoffel(metric,x-h*e)
                +8*christoffel(metric,x+h*e)-christoffel(metric,x+2*h*e))/(12*h)
    dg = np.stack([diff(e) for e in np.eye(4)])
    rk = dg.transpose(1,2,0,3)+np.einsum("ikm,mjl->ijkl",G,G)
    R = rk-rk.swapaxes(2,3)
    ric = np.einsum("ijil->jl",R)
    assert np.allclose(ric,ric.T,atol=1e-7,rtol=1e-7)
    sch = ric/2-g*np.trace(gi@ric)/12
    term = np.einsum("ik,jl->ijkl",g,sch)+np.einsum("ik,jl->ijkl",sch,g)
    W = np.einsum("ai,ijkl->ajkl",g,R)-term+term.swapaxes(2,3)
    raised = np.einsum("ia,jb,kc,ld,abcd->ijkl",gi,gi,gi,gi,W,optimize=True)
    return ric,float((raised*W).sum())


def sphere_points():
    # z_i = n_i² via three independent beta variables. Five-point
    # Gauss-Jacobi per variable integrates the polynomial test exactly
    # in exact arithmetic. Reflection symmetry permits one orthant.
    rules = []
    for k in (3,2,1):
        x,w = roots_jacobi(5,k/2-1,-.5)
        rules.append(list(zip((x+1)/2,w/w.sum())))
    for (a,p),(b,q),(d,r) in itertools.product(*rules):
        yield np.sqrt([a,(1-a)*b,(1-a)*(1-b)*d,(1-a)*(1-b)*(1-d)]),float(p*q*r)


def numerical_shells():
    out = []
    for spec,c in [((-1,1,1,1),1.),((-1,3,3,3),math.sqrt(3)),((-1,-1,1,1),1.2),
                   ((-2,.4,-1.3,3),2.3),((1,-1.2,-.5,-.75),.7),((1,1,1,1),1.1)]:
        A = np.array(spec)
        def metric(x):
            y = A*x
            return (y@y)*np.eye(4)-(1+c*c)*np.outer(y,y)
        accum = 0.
        for n,p in sphere_points():
            x = n/A
            _,W2 = curvature(metric,x)
            accum += p*math.sqrt(-np.linalg.det(metric(x)))*W2
        value = float(2*math.pi**2*accum/abs(np.prod(A)))
        ref = coefficient(A,c)
        err = abs(value-ref)/max(1.,abs(ref))
        assert err < 1.e-7,(spec,value,ref,err)
        out.append(dict(spec=spec,c=c,weyl_per_log=ref,independent=value,error_scaled=err))
    return out


def smooth_chart():
    # f = x.A.x/2 + .12 x0² x1 + .08 x1 x2² + .03 x0³,
    # a curved h with h(0)=I, a variable width and conformal factor.
    A = np.array([1.,-1.5,2.,-2.5])
    c0 = 1.3
    O0 = 1.4
    def L(b,d):
        Q = b*d+b-d*d+d
        return -b*b+Q+(Q+2)/c0**2
    limit = L(A[1],A[2])+L(A[1],A[3])
    rows = []
    for r in (.1,.02,.004,.0008,.00016,.000032,.0000064):
        def grad(x):
            a,b,d,e = x
            return A*x+r*np.array([.24*a*b+.09*a*a,.12*a*a+.08*d*d,.16*b*d,0])
        def metric(x):
            a,b,d,e = r*x
            z = np.array([b,d,a,e])
            h = np.eye(4)+.3*np.outer(z,z)+np.diag([d*d,a*a,e*e,b*b])
            v = grad(x)
            c = c0*np.exp(.2*a+.1*b-.05*e)
            omega = O0*np.exp(.1*a-.13*d+.05*b*b)
            return (omega/O0)**2*((v@np.linalg.solve(h,v))*h-(1+c*c)*np.outer(v,v))
        x = np.array([1.,0.,0.,0.])
        ric,W2 = curvature(metric,x)
        g = metric(x)
        df = grad(x)
        n = -np.linalg.solve(g,df)
        n /= math.sqrt(-n@g@n)
        t = np.eye(4)[1]
        t = t+(t@g@n)*n
        t /= math.sqrt(t@g@t)
        vals = []
        for k in (n+t,n-t):
            assert abs(k@g@k)<1e-12 and abs(n@g@k+1)<1e-12
            vals.append(float(k@ric@k))
        # Report fewer digits than the observed finite-difference roundoff.
        rows.append(dict(radius=r,scaled_Rkk=[round(z,8) for z in vals],scaled_W2=round(W2,8)))
    assert max(abs(u-limit) for u in vals)<.0003
    return dict(eigenvalues=A.tolist(),c0=c0,omega0=O0,expected=limit,rows=rows)


def static_chart(x):
    # S3 stereographic coordinates at unit radius.
    b = 4/(1+x[1:]@x[1:])**2
    return np.diag([-1,b,b,b])


def round_pairs():
    # Cross-check the scalar field equations in two round geometries.
    errs = []
    for t in (-.49,-.1,0.,.37,.49):
        x = np.array([t,.1,-.4,.7])
        r,W = curvature(static_chart,x)
        dchi = np.array([2.,0.,0.,0.])
        errs.extend([abs(W), np.max(abs(r-2*static_chart(x)-.5*np.outer(dchi,dchi)))])
        def evolving(y):
            return np.cos(2*y[0])/np.cos(1.)*static_chart(y)
        r,W = curvature(evolving,x)
        dchi[0] = math.sqrt(12)/math.cos(2*t)
        errs.extend([abs(W), np.max(abs(r-.5*np.outer(dchi,dchi)))])
    assert max(errs)<1.e-7

    def cap(x):
        return (x-math.sin(2*x)/2)/math.pi

    def comparable(p):
        V = quad(p,0.,1.,epsabs=1.e-13)[0]
        def inner(t):
            return p(t)*quad(lambda u:p(u)*cap(t-u),0.,t,epsabs=1.e-13)[0]
        return 2*quad(inner,0.,1.,epsabs=1.e-13)[0]/V**2

    static = (1/3-1/2+math.sin(2)/4)/math.pi
    assert abs(comparable(lambda t:1.)-static)<1.e-13
    evolving = comparable(lambda t:math.cos(2*t-1)**2)
    rng = np.random.default_rng(180912)
    successes = 0
    trials = 1000000
    for _ in range(20):
        x = rng.standard_normal((2,trials//20,4))
        x /= np.linalg.norm(x,axis=2,keepdims=True)
        dt = np.diff(rng.random((2,trials//20)),axis=0)[0]
        successes += int(np.sum((x[0]*x[1]).sum(axis=1)>np.cos(dt)))
    assert abs(successes-trials*static)<6*math.sqrt(trials*static*(1-static))
    Dmin = math.cos(.5)**4
    Dmax = 1/Dmin
    qlo,qhi = static*Dmin**2, static*Dmax**2
    # Earlier controls have a flat bump plateau on [0.002,0.998].
    # Both draws on the same site and time gap > 2R suffice.
    control_lo = .5*(.999*(.996-2*.005))**2
    assert qhi < .056 and control_lo > .48
    # Independent pairs only. Use conservative rounded probabilities.
    n,threshold = 64,14
    return dict(component_check_max=float(max(errs)),static=static,recollapsing=evolving,
                simulation=dict(seed=180912,pairs=trials,comparable=successes,frequency=successes/trials),
                density_interval=[Dmin,Dmax],conformal_NCC_interval=[qlo,qhi],
                previous_AB_pair_lower=control_lo, independent_pairs=n,reject_at=threshold,
                worst_false_rejection=float(binom.sf(threshold-1,n,.056)),
                worst_missed_AB=float(binom.cdf(threshold-1,n,.48)))


def bounds():
    odd = 2*math.pi**2*(128/27)*16/(3*math.sqrt(3))
    middle = 2*math.pi**2*(512/45)*16/(3*math.sqrt(3))
    assert math.isclose(coefficient([-1,3,3,3],math.sqrt(3)),odd)
    assert math.isclose(coefficient([-1,-1,1,1],math.sqrt(3)),middle)
    for v in itertools.product((-3,-2,-1,1,2,3),repeat=4):
        j = sum(t<0 for t in v)
        if 0 < j < 4:
            assert coefficient(v,math.sqrt(3))+1.e-10 >= (middle if j==2 else odd)
    return dict(odd=odd,middle=middle,forced_total=2*(odd+middle),
                per_radius_halving=2*(odd+middle)*math.log(2))


def run():
    obj = dict(tensor=full_symbolic_tensor(),angular=sphere_polynomial(),
               axes=spectra(),smooth_chart=smooth_chart(),shells=numerical_shells(),
               lower_bounds=bounds(),round=round_pairs())
    DATA.parent.mkdir(exist_ok=True,parents=True)
    DATA.write_text(json.dumps(obj,indent=2,sort_keys=True,allow_nan=False)+"\n")
    for k in ("axes","lower_bounds","round"):
        print(k,obj[k])


if __name__ == "__main__":
    run()
