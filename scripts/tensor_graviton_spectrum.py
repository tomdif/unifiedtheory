"""Thermal graviton count and a curvature-response test of the spatial stencil."""

from math import comb

import numpy as np
import sympy as sp
from numpy.polynomial.legendre import leggauss


def centered(x):
    return (45*np.sin(x)-9*np.sin(2*x)+np.sin(3*x))/30


def check_symbols():
    q = sp.symbols('q')
    d = (45*sp.sin(q)-9*sp.sin(2*q)+sp.sin(3*q))/30
    edge = 2*sp.sin(q/2)
    assert sp.diff(d,q).subs(q,sp.pi)==-sp.Rational(11,5)
    assert sp.series(d**2+edge**8/70,q,0,12).removeO()==q**2-q**10/504
    # Divide by the ordinary nearest-neighbor Laplace symbol, expressing
    # the quotient as a polynomial in y=sin^2(q/2).
    y = sp.symbols('y')
    ratio = (1-y)*(1+2*y/3+8*y**2/15)**2+sp.Rational(32,35)*y**3
    assert sp.expand(ratio.subs(y,1))==sp.Rational(32,35)
    print('Squared frequency one-axis expansion: q^2-q^10/504; corner speed of centered derivative: 11/5.')


def thermal_and_shear(h,repair):
    nodes,weights = leggauss(56)
    q = (1+nodes)*np.pi/4
    weights *= np.pi/(4*h)
    pieces = []
    for angles in (q,np.pi-q):
        d2 = (centered(angles)/h)**2
        high = (2*np.sin(angles/2))**8/(70*h*h) if repair else 0.
        pieces.append((d2,d2+high))
    thermal = shear = 0.
    for mask in range(8):
        axes = [pieces[(mask>>i)&1] for i in range(3)]
        x,y,z = np.ix_(*(item[1] for item in axes))
        omega = np.sqrt(x+y+z)
        dx,dy,_ = np.ix_(*(item[0] for item in axes))
        def integrate(values):
            return np.einsum('i,j,k,ijk->',weights,weights,weights,values,optimize=True)/np.pi**3
        cold = np.exp(-omega)
        thermal += 2*integrate(omega*cold/(-np.expm1(-omega)))
        # One real minimally coupled scalar; constant time Hessian in this
        # volume-preserving shear leaves the new spatial row independent of u.
        shear += integrate((dx-dy)**2*cold**2/(2*omega**2))
    return np.array([thermal/(np.pi**2/15),shear/(1/(20*np.pi**2))])


if __name__=='__main__':
    check_symbols()
    expected = sum(comb(3,j)*(5/11)**j for j in range(4))
    for repair,target in ((False,expected),(True,1.)):
        for h in (1/4,1/8,1/16,1/32,1/64):
            result = thermal_and_shear(h,repair)
            print(f'Repaired={repair}, h={h:.5f}, graviton heat density ratio {result[0]:.8f}, scalar shear ratio {result[1]:.8f}.')
        assert max(abs(result-target))<0.004
