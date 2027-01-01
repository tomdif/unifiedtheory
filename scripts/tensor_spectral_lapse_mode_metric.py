"""Flat massive filled-band metric per spatial volume in DeWitt kinetic units."""

from math import pi, sqrt

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad
from scipy.optimize import brentq


def particle_hole_integral(wave_number, mass, order=120):
    """Return m² times (signed DeWitt trace, unit trace metric) for b=1."""
    nodes, weights = leggauss(order)
    radial = ((1+nodes)/(1-nodes))[:,None]
    # q=p+k with p,q in units of mass. The integrand is symmetric in the
    # two ends; integrate the p²≤q² half to keep its soft end resolved.
    # At r=k/2 the angular range changes, so split the radial quadrature.
    k = wave_number/mass
    tail_radius = k/2+radial
    tail_weight = (2*weights/(1-nodes)**2)[:,None]
    r = np.concatenate((k*(nodes[:,None]+1)/4, tail_radius))
    dr = np.concatenate((k*weights[:,None]/4, tail_weight))
    lower = np.maximum(-1., -k/(2*r)) if k else np.zeros_like(r)
    mu = lower+(1-lower)*(nodes+1)/2
    measure = 2*dr*r*r*(1-lower)*weights[None,:]/(8*pi**2)
    longitudinal = r*mu+k/2
    transverse2 = r*r*(1-mu*mu)
    t2 = longitudinal**2+transverse2
    b = 1+r*r
    bq = b+2*r*k*mu+k*k
    g = sqrt(96*pi)/mass**2.5
    theta = np.arctan2(2*g,b*b)/2
    theta_q = np.arctan2(2*g,bq*bq)/2
    divided = (b+bq)/(np.hypot(b*b,2*g)*np.hypot(bq*bq,2*g)*np.cos(theta-theta_q))
    norm = 96*pi*measure*divided**2
    dw = (t2*t2-k*k*longitudinal**2)/2
    trace = (t2+k*k/2)**2/3
    return np.array([np.sum(norm*dw),np.sum(norm*trace)])


NODES, WEIGHTS = leggauss(80)


def scaling_metric(k):
    """Exact large-mass scaling integrals after the momentum integration."""
    # Feynman parameter x combines Gp^4 Gq^2 + 2 Gp^3 Gq^3 + Gp^2 Gq^4.
    x = (1+NODES)/2
    u = x*(1-x)
    d = 1+u*k*k
    s2 = (x-.5)**2
    factor = 96/1024*(WEIGHTS/2)*20*u*(1+u)
    i0,i1,i2 = 7*d**-4.5, 3*d**-3.5, 3*d**-2.5
    dw = (i2+(10*s2-1)*k*k*i1/3+(s2*s2-s2)*k**4*i0)/2
    trace = (i2+(1+10*s2/3)*k*k*i1+(s2+.5)**2*k**4*i0)/3
    return np.array([np.dot(factor,dw),np.dot(factor,trace)])


def rational_metric(k):
    z = k*k
    signed = (288-52*z-9*z*z)/(32*(z+4)**2)
    trace = (27*z**4+532*z**3+5232*z*z+7616*z+4608)/(48*(z+4)**4)
    return np.array([signed,trace])


def check_filled_projector():
    """Direct finite differences of the occupied-space projector."""
    levels = np.array([.1,.7,1.9,3.2])
    direction = np.array([[.3,-.2,.4,.1],[-.2,-.5,.2,.3],[.4,.2,.7,.4],[.1,.3,.4,.1]])
    mass, coupling = 1.4,.7
    identity = np.eye(len(levels))
    def projector(step):
        b = np.diag(levels+mass*mass)+step*direction
        d = b@b
        h = np.block([[d/2,coupling*identity],[coupling*identity,-d/2]])
        _, vectors = np.linalg.eigh(h)
        occupied = vectors[:,:len(levels)]
        return occupied@occupied.T
    eps = 1e-5
    derivative = (projector(eps)-projector(-eps))/(2*eps)
    b = levels+mass*mass
    rho = np.hypot(b*b,2*coupling)
    theta = np.arctan2(2*coupling,b*b)/2
    div = coupling*(b[:,None]+b)/(np.outer(rho,rho)*np.cos(theta[:,None]-theta))
    np.testing.assert_allclose(np.linalg.norm(derivative)**2/2,np.sum((div*direction)**2),
                               rtol=2e-9,atol=2e-13)


def lattice_integral(side, mass, shifts):
    # Periodic cube of physical length 2π; momentum density is 1/(2π)^3.
    spacing = 2*pi/side
    axis = np.fft.fftfreq(side)*2*pi
    d = np.expm1(1j*axis)/spacing
    mesh = np.meshgrid(d,d,d,indexing='ij',sparse=True)
    p2 = sum(abs(p)**2 for p in mesh)
    b = mass*mass+p2
    coupling = sqrt(96*pi*mass**3)
    rho = np.hypot(b*b,2*coupling)
    theta = np.arctan2(2*coupling,b*b)/2
    results = []
    for shift in shifts:
        def moved(f):
            return np.roll(f,tuple(-s for s in shift),axis=(0,1,2))
        q2 = moved(p2)
        q = [moved(p) for p in mesh]
        overlap = sum(np.conj(v)*w for v,w in zip(mesh,q))
        contact = (p2+q2)/4-overlap/2
        tensor_trace = overlap+3*contact
        squared = np.zeros_like(p2)
        for i in range(3):
            for j in range(3):
                entry = (np.conj(mesh[i])*q[j]+np.conj(mesh[j])*q[i])/2
                if i==j:
                    entry = entry+contact
                squared += abs(entry)**2
        div = coupling*(b+moved(b))/(rho*moved(rho)*np.cos(theta-moved(theta)))
        factor = (mass*div)**2/(2*pi)**3
        results.append(np.array([np.sum(factor*(squared-abs(tensor_trace)**2/2)),
                                 np.sum(factor*abs(tensor_trace)**2/3)]))
    return np.array(results)


def main():
    check_filled_projector()
    np.testing.assert_allclose(scaling_metric(0),[9/16,3/8],atol=1e-13)
    for k in (0.,.5,1.,2.,4.,8.):
        scaled = scaling_metric(k)
        np.testing.assert_allclose(rational_metric(k),scaled,atol=3e-13)
        direct = particle_hole_integral(100*k,100.)
        np.testing.assert_allclose(direct,scaled,rtol=5e-7,atol=5e-8)
        print(f'k/m={k:4.1f}, signed trace {scaled[0]: .9f}, trace channel {scaled[1]:.9f}')
    shell_root = brentq(lambda k:scaling_metric(k)[0],1,8)
    def ball(k):
        return quad(lambda u:u*u*scaling_metric(u)[0],0,k)[0]
    ball_root = brentq(ball,1,8)
    def closed_ball(k):
        return -3*k**3/32+5*k/8-11*k/(2*k*k+8)+1.5*np.arctan(k/2)
    for k in (1.,3.,7.):
        np.testing.assert_allclose(ball(k),closed_ball(k),atol=1e-12)
    print(f'Signed shell and ball zeros near {shell_root:.8f}, {ball_root:.8f}')
    high = particle_hole_integral(100000.,100.,order=160)
    np.testing.assert_allclose(high,[-9/32,9/16],atol=1e-4)
    print(f'k/m=1000, full finite-mass trace pair {high}')
    # Soft subtraction and hard norm survive a genuine finite Brillouin zone.
    lat = lattice_integral(64,2.,[(0,0,0),(20,5,0),(32,32,32)])
    for shift,vals in zip(('zero','mixed','zone corner'),lat):
        print(f'64³ forward lattice, m=2, {shift}: {vals}')
    assert lat[0,0]>0 and np.all(lat[1:,0]<0)


if __name__=='__main__':
    main()
