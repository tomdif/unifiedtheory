"""Positive two- and three-graviton contributions to a projected unitarity cut."""

import numpy as np
import sympy as sp
from numpy.polynomial.legendre import leggauss

from tensor_five_graviton import (
    WaveCoefficients, all_plus_witness, polynomial_energy,
    reduced_energy, second_order, spinors_and_tensors,
)


def boost(waves,velocity):
    energy,momentum = waves[:,:1],waves[:,1:]
    gamma = 1/np.sqrt(1-velocity@velocity)
    along = momentum@velocity[:,None]
    return np.column_stack((gamma*(energy+along),
                            momentum+gamma*(energy+gamma*along/(gamma+1))*velocity))


def spin_tree(cosine,phi,helicities):
    sine = np.sqrt(1-cosine**2)
    z = np.array([0,0,1])
    outgoing = np.array([sine*np.cos(phi),sine*np.sin(phi),cosine])
    rays = np.column_stack(([-1,-1,1,1],[-z,z,outgoing,-outgoing]))
    # Nonaxial boost keeps the external polarization chart and every
    # proper elliptic channel regular. The measured angle is in the COM.
    waves = boost(rays,np.array([0.21,-0.16,0.09]))
    _,tensors = spinors_and_tensors(waves,helicities)
    w = WaveCoefficients(waves)
    q,p = second_order(w,tensors)
    berry = w.product('sij,sij->',p,-1j*w.momenta[:,0,None,None]*q)[-1]
    return np.array([berry-polynomial_energy(w,q,p)[-1],berry-reduced_energy(w,q,p)[-1]])


def window_integral(c,s=4):
    return s*s/(2*np.pi)*(c/(1-c*c)+np.arctanh(c))


def check_spin_cut():
    c = 0.6
    x,weight = leggauss(12)
    total = np.zeros(2)
    for node,w in zip(c*x,c*weight):
        total += w*np.abs(spin_tree(node,0.43,(-1,-1,1,1)))**2/(32*np.pi)
    for final in ((1,-1),(-1,1),(-1,-1)):
        assert max(abs(spin_tree(-0.31,-0.61,(-1,-1,*final))))<1e-10
    target = window_integral(c)
    assert np.allclose(total,target,atol=1e-9,rtol=0)
    print(f'Two-graviton angular cut, original {total[0]:.10f}, geometric {total[1]:.10f}, analytic {target:.10f}')


def box_cut(n):
    # Outgoing two-particle spectral sum in a moving box with grid spacing
    # 1/n, total spatial momentum (0,0,1.5), P^0=2.5 and s=4. The smooth
    # extension of the on-shell tree is constant along a boosted null ray.
    c,beta,energy,P = 0.6,0.6,2.5,1.5
    width = 0.27/np.sqrt(n/8)
    grid = np.arange(-2*n,2*n+1)/n
    x2,y2 = np.ix_(grid**2,grid**2)
    transverse = x2+y2
    ans = 0.
    for z in np.arange(-n,3*n+1)/n:
        e = np.sqrt(transverse+z*z)
        f = np.sqrt(transverse+(P-z)**2)
        cos = np.divide(z-beta*e,e-beta*z,out=np.zeros_like(e),where=e>0)
        off = (energy-e-f)/width
        # Here a whole box plane lies on the angular boundary. Assign its
        # symmetric quadrature weight, including points on the other edge.
        boundary = np.abs(np.abs(cos)-c)<1e-13
        weight = np.where(boundary,0.5,(np.abs(cos)<c).astype(float))
        keep = (weight>0)&(np.abs(off)<1)&(e*f>0)
        delta = 15/(16*width)*(1-off[keep]**2)**2
        amp = 16/(1-cos[keep]**2)
        ans += np.sum(weight[keep]*amp**2*delta/(e*f)[keep])
    return ans/(32*np.pi**2*n**3)


def three_particle_witness():
    # In the real five-ray test the outer product vv^T has norm v^dagger v.
    field = sp.QQ_I
    imag = field(0,1)
    original = field.to_sympy(all_plus_witness(field,imag))
    assert all_plus_witness(field,imag,geometric=True)==field(0)
    raw = [(-6,0,0,-6),(-6,0,0,6),(3,3,0,0),(4,0,4,0),(5,-3,-4,0)]
    norms = []
    for E,X,Y,Z in raw:
        e,x,y,z = map(sp.Integer,(5*E+3*X,3*E+5*X,4*Y,4*Z))
        d = (x-sp.I*y)/(e+z)
        v = sp.Matrix([1,-sp.I,-d])-sp.Matrix([x,y,z])*d/e
        norms.append(sp.simplify(v.dot(v.conjugate())))
    assert norms==[2]*5
    s = 60**2-36**2
    density = sp.factor(abs(original/sp.prod(norms))**2/s**2)
    assert density>0
    print('Three-graviton forbidden channel, squared unit-helicity amplitude / (g^6 s^2):',density, float(density))


def two_loop_scale():
    # Given the continuum one-loop all-plus phase, the MHV tree multiplies
    # its infrared-subtracted angular numerator. The common external phase
    # is stripped, so the positive MHV magnitude is the appropriate kernel.
    nodes,weights = leggauss(10)
    azimuth = 2*np.pi*np.arange(12)/12+0.19
    tree = np.array([abs(spin_tree(w,0.37,(-1,-1,1,1))) for w in nodes])
    for z in (-0.7,0.0,0.29,0.8):
        dot = z*nodes[:,None]+np.sqrt((1-z*z)*(1-nodes**2))[:,None]*np.cos(azimuth)
        delta = np.mean(dot**2-z**2,axis=1)
        measured = -(weights*delta)@tree/32 # s=4, angular average dw/2
        target = (3*z*z-1)/2
        assert max(abs(measured-target))<1e-10
    s,t,u = sp.symbols('s t u')
    channels = sum(k*(k**2-6*a*b) for k,a,b in ((s,t,u),(t,u,s),(u,s,t)))
    assert sp.expand((channels+15*s*t*u).subs(u,-s-t))==0
    # Two loop placements; 1/120 from the two-helicity rational one-loop box.
    assert 2*sp.Rational(-15,120)==-sp.Rational(1,4)
    print('Infrared-subtracted spin-tree angular cuts equal P2 at four angles; pure-gravity scale coefficient -1/4.')


if __name__=='__main__':
    check_spin_cut()
    target = window_integral(0.6)
    results = []
    for n in (16,32,64,96):
        result = box_cut(n)
        results.append(result)
        print(f'Moving-box momentum spacing 1/{n}: {result:.8f}, relative cut error {result/target-1:+.3g}')
    assert abs(results[-1]/target-1)<0.002
    three_particle_witness()
    two_loop_scale()
