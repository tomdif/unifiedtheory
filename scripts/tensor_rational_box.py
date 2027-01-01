"""The evanescent four-graviton box and a four-dimensional lattice regulator test."""

import numpy as np
import sympy as sp
from numpy.polynomial.legendre import leggauss

from tensor_graviton_spectrum import centered


def simplex_integral(f,x):
    return sum(c*sp.prod(sp.factorial(p) for p in powers)/sp.factorial(3+sum(powers))
               for powers,c in sp.Poly(f,*x).terms())


def exact_box():
    s,t,u,epsilon = sp.symbols('s t u epsilon')
    x = sp.symbols('x0:4')
    delta = s*x[0]*x[2]+t*x[1]*x[3]
    prefactor = -epsilon*(1-epsilon)*(2-epsilon)*(3-epsilon)*sp.gamma(epsilon-2)
    pole = sp.limit(prefactor,epsilon,0)
    assert pole==-3
    block = sp.factor(pole*simplex_integral(delta**2,x))
    assert sp.simplify(block+(2*s*s+s*t+2*t*t)/840)==0
    total = 2*(block+block.xreplace({s:t,t:u})+block.xreplace({s:u,t:s}))
    assert sp.simplify((total+(s*s+t*t+u*u)/120).subs(u,-s-t))==0
    print('One box after evanescent cancellation:',block,'; pure-gravity sum coefficient: -1/120.')
    print('Right-angle |M_++++|/(g^4 s^2):',1/(1280*np.pi**2))


def temporal_box_moment(h,repair):
    # Mass units M=1. For Euclidean external momenta along time, shifting the
    # continuous loop frequency is exact even at finite spatial spacing.
    nodes,weights = leggauss(70)
    angles = (nodes+1)*np.pi/4
    weights *= np.pi/(4*h)
    axis = []
    for q in (angles,np.pi-angles):
        squared = centered(q)**2
        if repair:
            squared += (2*np.sin(q/2))**8/70
        axis.append(squared/h**2)
    value = 0.
    for mask in range(8):
        x,y,z = np.ix_(*(axis[(mask>>i)&1] for i in range(3)))
        value += np.einsum('i,j,k,ijk->',weights,weights,weights,(1+x+y+z)**(-5.5),optimize=True)
    # 320*pi^2 times int d^4p/(2*pi)^4 (p^2+1)^(-6). The frequency
    # integral yields 63/512*(1+Omega^2)^(-11/2).
    return value/np.pi**3*(63/512)*320*np.pi**2


if __name__=='__main__':
    exact_box()
    for repair,target in ((False,(16/11)**3),(True,1.)):
        for h in (1/4,1/8,1/16,1/32):
            value = temporal_box_moment(h,repair)
            print(f'Repaired={repair}, hM={h:.5f}, massive-box fourth-order moment {value:.9f}.')
        assert abs(value-target)<0.005
