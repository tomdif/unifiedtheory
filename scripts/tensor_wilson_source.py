"""Normalization and same-state timelike metric response for Wilson matter."""

from itertools import combinations_with_replacement

import sympy as sp


def check_spectral_weights():
    dim,G = sp.symbols('dim G',positive=True)
    r = sp.Symbol('r',positive=True)
    C = 3*dim/sp.pi**4
    spatial = 4*sp.pi*sp.integrate(r**2/(1+r**2)**4,(r,0,sp.oo))
    assert spatial==sp.pi**2/8
    poisson = sp.integrate(r**6*sp.besselk(1,r),(r,0,sp.oo))
    assert poisson==384
    spatial_cumulative = C*spatial/sp.factorial(5)
    invariant_cumulative = C*16*sp.pi**2/(sp.factorial(3)*4**3*sp.factorial(3))
    # Independent direct Bessel normalization for a density proportional to
    # s^2/log^2(s). Its cumulative coefficient is one third as large.
    assert sp.simplify(3*invariant_cumulative*poisson/(8*sp.pi**2)-C)==0
    assert sp.simplify((8*sp.pi*G)**2*spatial_cumulative)==dim*G**2/5
    assert sp.simplify((8*sp.pi*G)**2*invariant_cumulative)==4*dim*G**2/3
    print('Matter invariant-mass cumulative coefficient:',invariant_cumulative)
    print('Curvature coefficients: spatial energy',dim*G**2/5,'; invariant mass squared',4*dim*G**2/3)


def check_timelike_reconstruction():
    eta = sp.diag(-1,1,1,1)
    kappa = sp.Symbol('kappa')
    for p in (sp.Matrix([2,0,0,0]),sp.Matrix([7,2,3,-1])):
        lower = eta*p
        p2 = lower.dot(p)
        assert p2<0
        basis = p.T.nullspace()
        for i,j in combinations_with_replacement(range(3),2):
            T = basis[i]*basis[j].T+basis[j]*basis[i].T
            bar = 2*kappa*T/p2
            h = bar-eta*sp.trace(eta*bar)/2
            trace = sp.trace(eta*h)
            divergence = h*p
            ricci = (p2*h+lower*lower.T*trace-lower*divergence.T-divergence*lower.T)/2
            scalar = sp.trace(eta*ricci)
            assert p.T*bar==sp.zeros(1,4)
            assert sp.simplify(ricci-eta*scalar/2-kappa*T)==sp.zeros(4)
            assert sp.simplify(scalar+kappa*sp.trace(eta*T))==0
    print('All six independent conserved source polarizations give the full linearized Einstein response in two timelike frames.')


if __name__=='__main__':
    check_spectral_weights()
    check_timelike_reconstruction()
