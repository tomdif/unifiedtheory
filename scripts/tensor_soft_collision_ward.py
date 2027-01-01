"""Soft spin-two charges on exactly resonant low-momentum lattice collisions."""
from itertools import combinations_with_replacement
from math import comb

import numpy as np
import sympy as sp
from scipy.integrate import quad


def stencil(radius):
    """f(x) = sum b_j sin(jx), normalized to x+O(x^(2R+1))."""
    central = comb(2*radius, radius)
    return [sp.Rational(2*(-1)**(j+1)*comb(2*radius, radius-j), j*central)
            for j in range(1, radius+1)]


def certify(radius):
    coeff = stencil(radius)
    u = sp.symbols('u')
    derivative = sum(j*b*sp.chebyshevt(j,u) for j,b in enumerate(coeff,1))
    loss = sp.Rational(4**radius,comb(2*radius,radius))*((1-u)/2)**radius
    assert sp.expand(derivative+loss-1) == 0
    leading = sum(b*(-1)**radius*j**(2*radius+1) for j,b in enumerate(coeff,1))
    assert leading/sp.factorial(2*radius+1) == -sp.Rational(1,(2*radius+1)*comb(2*radius,radius))
    return np.asarray(coeff, dtype=float)


def symbols(p, a, coeff, mass=1.):
    p = np.asarray(p)
    j = np.arange(1,len(coeff)+1)
    xp = (a*p)[...,None]*j
    # Integral of 2f, evaluated from 1-cos(jx)=2sin²(jx/2).
    s = np.sum((4*coeff/j)*np.sin(xp/2)**2,axis=-1)/a**2
    current = np.sum(coeff*np.sin(xp),axis=-1)/a
    energy = np.sqrt(mass**2+np.sum(s,axis=-1))
    return energy,current


def exact_box(radius, side=20, spacing=.55):
    indices = np.array([[2,1,0],[0,1,2],[1,2,0],[1,0,2]])
    p = indices*2*np.pi/(side*spacing)
    coeff = certify(radius)
    energy, current = symbols(p,spacing,coeff)
    np.testing.assert_allclose(energy,energy[0],atol=2e-15)
    np.testing.assert_array_equal(np.sum(indices[:2],axis=0), np.sum(indices[2:],axis=0))
    pairs = list(combinations_with_replacement(range(4),2))
    site = np.indices((side,)*3).reshape(3,-1).T
    volume = (side*spacing)**3
    plane = np.exp(2j*np.pi*(site @ indices.T)/side)/np.sqrt(2*volume*energy)
    # Matrix of two annihilations into the vacuum. Its Gram matrix is the
    # actual normalized two-to-two block of sum_x a³ :phi_x^4:/4!.
    overlap = np.column_stack([(2 if i!=j else np.sqrt(2))*plane[:,i]*plane[:,j] for i,j in pairs])
    interaction = spacing**3/4*(overlap.conj().T @ overlap)
    incoming,outgoing = pairs.index((0,1)),pairs.index((2,3))
    q = np.array([current[i,0]+current[j,0] for i,j in pairs])
    h0 = np.array([energy[i]+energy[j] for i,j in pairs])
    amplitude = interaction[outgoing,incoming]
    np.testing.assert_allclose(amplitude,1/(4*volume*energy[0]**2),rtol=2e-13)
    anomaly = (interaction @ np.diag(q)-np.diag(q) @ interaction)[outgoing,incoming]
    np.testing.assert_allclose(anomaly,amplitude*(q[incoming]-q[outgoing]),atol=2e-18)
    assert abs(h0[outgoing]-h0[incoming]) < 3e-15 and anomaly.real < 0
    # Independent integral, free of cancellation even at high stencil order.
    x = 2*np.pi/side
    gamma = 4**radius/comb(2*radius,radius)
    delta = gamma*quad(lambda z: np.sin((z+x)/2)**(2*radius)-np.sin(z/2)**(2*radius),
                       0,x,epsabs=1e-19)[0]/spacing
    np.testing.assert_allclose(-(q[incoming]-q[outgoing]),delta,rtol=2e-7,atol=5e-15)
    print(f"R={radius}, no reciprocal momentum, common E={energy[0]:.8f}, "
          f"|Ward charge defect| in x={delta:.9g}, |[V,Px]_fi|={abs(anomaly):.9g}")


def speed_and_rate():
    rng = np.random.default_rng(3540)
    for r in (1,2,4,8):
        coeff = certify(r)
        p = rng.uniform(-np.pi,np.pi,(15000,3))
        e, current = symbols(p,1.,coeff,mass=.01)
        assert np.max(np.linalg.norm(current,axis=1)/e)<1.00000000001
        # Leading coefficient of delta/k for this particular collision.
        x = .002
        gamma = 4**r/comb(2*r,r)
        scaled = gamma*quad(lambda u: (np.sin((u+1)*x/2)/x)**(2*r)
                             -(np.sin(u*x/2)/x)**(2*r),0,1)[0]
        exact = (2**(2*r+1)-2)/((2*r+1)*comb(2*r,r))
        np.testing.assert_allclose(scaled,exact,rtol=2e-5)
    print("Exact trigonometric improvement identities, speed bounds and leading powers checked.")


if __name__ == "__main__":
    for r in (1,2,4,6):
        exact_box(r)
    speed_and_rate()
