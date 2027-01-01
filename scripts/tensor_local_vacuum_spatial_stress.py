"""Finite transfer, torque, and exact Laurent stress tests for a scalar lattice."""
from math import comb

import numpy as np
import sympy as sp
from scipy.special import bdtr
from scipy.stats import binom


def dispersion(k, degree):
    """Return f_R, its one-coordinate derivative, and s_R in each direction."""
    j = np.arange(1, degree + 1)
    ratios = np.array([comb(2*degree, degree-int(n))/comb(2*degree, degree) for n in j])
    cosine_coeff = 2*(-1.)**(j+1)*ratios
    phase = np.asarray(k)[..., None]*j
    f = np.sin(phase) @ (cosine_coeff/j)
    df = np.cos(phase) @ cosine_coeff
    s = (1-np.cos(phase)) @ (2*cosine_coeff/j**2)
    return f, df, s


def window(k, degree, radial):
    f, _, s = dispersion(k, degree)
    if radial:
        p = np.clip(np.sum(s)/(3*np.pi**2), 0, 1)
        cutoff = degree//64
        dx = -degree*binom.pmf(cutoff, degree-1, p)*2*f/(3*np.pi**2)
        return bdtr(cutoff, degree, p), dx
    p = np.sin(np.asarray(k)/2)**2
    cutoff = degree//8
    factors = bdtr(cutoff, degree, p)
    df = -degree*binom.pmf(cutoff, degree-1, p)*np.sin(k)/2
    grad = [df[j]*np.prod(np.delete(factors, j)) for j in range(len(k))]
    return np.prod(factors), np.array(grad)


def vertex(legs, transfer, degree, radial):
    k = np.vstack([legs, transfer - np.sum(legs, axis=0)])
    windows = np.array([window(t, degree, radial)[0] for t in k])
    return sum(dispersion(t, degree)[0]*window(transfer-t, degree, radial)[0]
               *np.prod(np.delete(windows, i)) for i,t in enumerate(k))


def force_jet(legs, degree, radial):
    k = np.vstack([legs, -np.sum(legs, axis=0)])
    f, df, _ = dispersion(k, degree)
    windows, grads = zip(*(window(t, degree, radial) for t in k))
    grad_products = np.array([v*np.prod(np.delete(windows,i)) for i,v in enumerate(grads)])
    return (np.diag(df[-1])*np.prod(windows) + np.outer(np.sum(f,axis=0),grad_products[-1])
            - f.T @ grad_products)


def exact_flux():
    """Extract the complete symmetric stress of a two-direction R=L=1 vertex."""
    z = sp.symbols("z:2", nonzero=True)
    u = sp.Matrix(sp.symbols("u:2"))
    legs = [(2,3),(sp.Rational(2,3),sp.Rational(4,3)),(sp.Rational(3,2),sp.Rational(1,2))]
    legs.append(tuple(z[j]/sp.prod(t[j] for t in legs) for j in range(2)))
    # Omit the overall Fourier i. A rational radial coefficient permits exact arithmetic.
    def window1(t):
        return 1-sum(2-x-1/sp.sympify(x) for x in t)/32
    def f1(x):
        return (x-1/sp.sympify(x))/2
    b = sp.Matrix([sum(f1(t[i])*window1([z[j]/t[j] for j in range(2)])
                        *sp.prod(window1(s) for l,s in enumerate(legs) if l!=r)
                        for r,t in enumerate(legs)) for i in range(2)]).applyfunc(sp.expand)
    ones = {q:1 for q in z}
    jac = b.jacobian(z).subs(ones)
    small = b.subs(ones)+(jac-jac.T)/2*(sp.Matrix(z)-sp.ones(2,1))
    d = (b-small).applyfunc(sp.expand)
    # Clearing Laurent denominators preserves the first jet because d(1)=0.
    denom = sp.prod(x**max(0,-min(t.as_powers_dict().get(x,0) for v in d
                                  for t in sp.Add.make_args(v))) for x in z)
    replacements = {x:1+y for x,y in zip(z,u)}
    poly = (denom*d).applyfunc(sp.expand).subs(replacements)
    stress = poly.jacobian(u).subs({y:0 for y in u})
    assert stress == stress.T
    nonlinear = poly-stress*u
    eye = sp.eye(2)
    for i in range(2):
        for powers, coeff in sp.Poly(nonlinear[i],*u).terms():
            indices = [j for j,n in enumerate(powers) for _ in range(n)]
            assert len(indices)>=2
            j,k = indices[:2]
            def sym(s,t):
                return eye[:,s]*eye[:,t].T+eye[:,t]*eye[:,s].T
            stress += (coeff*sp.prod(u[v] for v in indices[2:])/2
                       *(u[k]*sym(i,j)+u[j]*sym(i,k)-u[i]*sym(j,k)))
    assert stress == stress.T
    assert all(sp.expand(value)==0 for value in poly-stress*u)
    assert any(jac[i,j] != jac[j,i] for i,j in [(0,1)])
    return max(sp.Poly(entry,*u).total_degree() for entry in stress)


if __name__ == "__main__":
    print("Exact symmetric Laurent flux, polynomial numerator degree",exact_flux())
    tau = 2*np.arcsin(1/np.sqrt(8))
    k = np.array([tau,tau*.47,0.])
    legs = np.stack((k,-k/3,-k/3))
    previous = 0.
    for deg in (16,64,256,1024):
        product = force_jet(legs,deg,False)
        radial = force_jet(legs,deg,True)
        product_curl = abs(product[0,1]-product[1,0])
        radial_curl = abs(radial[0,1]-radial[1,0])
        assert product_curl > previous and product_curl > .07*np.sqrt(deg)
        assert radial_curl < 1e-10
        print(f"Range {deg:4d}, product torque {product_curl:.7f}, radial {radial_curl:.2g}")
        previous = product_curl
    rng = np.random.default_rng(489)
    eps = 2e-5
    for radial in (False,True):
        for _ in range(5):
            legs = rng.normal(0,.28,size=(3,3))
            fd = np.column_stack([(vertex(legs,eps*axis,16,radial)
                                   -vertex(legs,-eps*axis,16,radial))/(2*eps)
                                  for axis in np.eye(3)])
            np.testing.assert_allclose(fd,force_jet(legs,16,radial),atol=1e-8)
    print("Transfer derivatives checked on both three-dimensional Hamiltonians.")
