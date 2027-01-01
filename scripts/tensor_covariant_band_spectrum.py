"""Conserved-source response of the finite-range spatial band and its covariant extension."""

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh
from scipy.optimize import brentq
from scipy.special import roots_legendre


def kernels(x, mass=1.):
    z = complex(x)/(4*mass**2)
    if abs(z)<1.e-6:
        a = 1-z/3+z*z/5-z**3/7
    else:
        root = np.sqrt(z)
        a = np.arctan(root)/root
    tt = 12*mass**2*(1-a)
    scalar = 6*mass**2*((5+7*z-4*z*z)/(1+z)**2-5*a)
    return tt, scalar


def direct_spatial_hessian(k,mass):
    angles,weights = roots_legendre(48)
    def bubble_second(p,k):
        a = p**2+mass**2
        b = a+2*p*k*angles+k**2
        t = p**2+p*k*angles+3*mass**2
        return (18-12*t*(1/a+1/b)+2*t*t*(1/a**2+1/(a*b)+1/b**2))/(a*b)
    def radial(p):
        return p*p*np.dot(weights,bubble_second(p,k)-bubble_second(p,0))/(4*np.pi**2)
    value = -48*np.pi*mass**3*quad(radial,0,np.inf,epsabs=2.e-13)[0]
    spin2,spin0 = kernels(k*k,mass)
    expected = (2*spin2+4*spin0).real/3
    np.testing.assert_allclose(value,expected,rtol=5e-10)
    return value


def spectral_measure(mass):
    tt,scalar = 0,1
    loc = brentq(lambda s:kernels(-s,mass)[scalar].real,.05*mass**2,3.95*mass**2)
    z = -loc/(4*mass**2)
    slope = 4+5*quad(lambda u:((1-u*u)/(1+z*u*u))**2,0,1)[0]
    residue = 1/(-1.5*z*slope/(1+z)**2)
    def continuum(s,i):
        # Upper rim of x=−s. Use the explicit real logarithm to avoid a branch ambiguity.
        y = np.sqrt(s)/(2*mass)
        angle = (np.log1p(2/(y-1))-1j*np.pi)/(2*y)
        if i==tt:
            inv = 12*mass**2*(1-angle)
        else:
            v = -y*y
            inv = 6*mass**2*((5+7*v-4*v*v)/(1+v)**2-5*angle)
        return -np.imag(1/inv)/np.pi
    errors = []
    for x in (.1,1.,5.,40.):
        for i in (tt,scalar):
            jump = quad(lambda s:continuum(s,i)/(s+x),4*mass**2,np.inf,epsabs=1e-11)[0]
            if i==tt:
                reconstructed = 1/x+1/(12*mass**2)+jump
            else:
                reconstructed = -.5/x-1/(24*mass**2)+residue/(x+loc)+jump
            errors.append(abs(reconstructed-1/kernels(x,mass)[i].real))
    assert max(errors)<2e-8
    assert min(continuum(s,i) for i in (0,1) for s in (4.01*mass**2,7*mass**2,31*mass**2))>0
    wrong_scalar = -continuum(7*mass**2,tt)/2
    print(f"Scalar pole m0²/M²={loc/mass**2:.9f}, residue {residue:.9f}; "
          f"largest spectral reconstruction error {max(errors):.3g}; "
          f"unchanged lapse spectral weight at 7M²: {wrong_scalar:.8f}")
    print("Near zero: required clock response / predicted −3 k⁴/(5M²) =",
          [((2*kernels(x,mass)[0]+kernels(x,mass)[1]).real/3)/(-3*x*x/(5*mass**2))
           for x in (.2,.06,.02)])


def local_tensor_completion():
    mass,k = 1.4,.93
    nodes,w = roots_legendre(28)
    u, w = (nodes+1)/2,w/2
    weights = 3*u**2*w
    heavy = (2*mass/u)**2
    spring = weights*heavy
    unit = np.sqrt(weights)
    h = spring/np.sqrt(weights)
    kinetic_mass = np.diag(heavy)-np.outer(h,h)/sum(spring)
    levels, states = eigh(kinetic_mass)
    np.testing.assert_allclose(kinetic_mass@unit,0,atol=2e-10)
    assert abs(levels[0])<1e-8 and levels[1] > 4*mass**2
    for x in (k*k, 1.71,6.2):
        fixed_shape = np.dot(spring,x/(x+heavy))
        np.testing.assert_allclose(fixed_shape,kernels(x,mass)[0],rtol=2e-13)
        dynamic = np.sum((states.T@(h/sum(spring)))**2/(x+levels))
        np.testing.assert_allclose(dynamic+1/sum(spring),1/fixed_shape,rtol=2e-9)
    print(f"Local temporal completion: massless-mode speed 1, first massive "
          f"m²={levels[1]:.6f} above {4*mass**2:.6f}")


def lapse_detector():
    mass,a = 1.3,.75
    n = 19
    x = 2*np.pi*np.arange(n)/n
    grad = np.roll(np.eye(n),-1,axis=0)-np.eye(n)
    grad /= 2*mass*.53
    zmat = grad.T@grad
    first = np.eye(n)+zmat
    label, weights = roots_legendre(24)
    label,weights = (label+1)/2,weights/2
    sin_lapse = np.cos(3*x)
    z = sin_lapse@zmat@sin_lapse/(sin_lapse@sin_lapse)
    tt,scalar = kernels(4*mass**2*z,mass)
    target = (2*tt+scalar).real/3
    def ground(amplitude):
        N = 1+amplitude*sin_lapse
        response = 0.
        for u,w in zip(label,weights):
            matrix = first@(np.diag(N)+u**2*((grad.T*N)@grad))@first
            drive = np.sqrt(18*a)*mass*(1-u*u)*(zmat@(amplitude*sin_lapse))
            response -= w*drive@np.linalg.solve(matrix,drive)
        return response/(a*(sin_lapse@sin_lapse))
    amp = .0002
    measured = (ground(amp)+ground(-amp))/(2*amp**2)
    np.testing.assert_allclose(measured,target,rtol=6e-8)
    angle = np.arctan(np.sqrt(z))/np.sqrt(z)
    old = -24*mass**2*(angle-1/(1+z))
    readout = 1+2*(z/(1+z))**2/(angle-1/(1+z))
    np.testing.assert_allclose(readout*old,(4*(scalar-tt)/3).real,rtol=2e-13)
    print(f"Passive detector: required flat lapse response {target:.8f}, exact displaced "
          f"ground {measured:.8f}; mixed-response sampling gain {readout:.7f}")

    # Shift the source of the original detector and compensate its shape
    # energy with two positive, finite-range displaced oscillator Hamiltonians.
    labels_gain = np.sqrt(18*a)*mass*(1-label**2)
    d = 24*a*mass**2/(weights@labels_gain)
    companion_rows = (np.vstack([np.sqrt(2)*grad,zmat]),grad)
    def compensated_ground(lapse, shape):
        curvature = zmat@shape
        energy = 0.
        for u, w, gain in zip(label,weights,labels_gain):
            mid = np.diag(lapse)+u**2*((grad.T*lapse)@grad)
            force = gain*(zmat@lapse)+d*(mid@curvature)
            energy -= w*(force@np.linalg.solve(first@mid@first,force))
            for row,share in zip(companion_rows,(1-u*u,u*u)):
                mode_lapses = np.tile(lapse,row.shape[0]//n)
                stiffness = (row*lapse)@row.T+np.diag(mode_lapses)
                drive = d*(row@(lapse*curvature))
                energy += w*share*(d*d*(curvature@(lapse*curvature))
                                   - drive@np.linalg.solve(stiffness,drive))
        return energy/(a*(sin_lapse@sin_lapse))
    def joint(na, sa):
        return compensated_ground(1+na*sin_lapse,sa*sin_lapse)
    mixed = (joint(amp,amp)-joint(amp,-amp)-joint(-amp,amp)+joint(-amp,-amp))/(4*amp**2)
    expected_mixed = -48*mass**2*(z/(1+z))**2
    np.testing.assert_allclose(mixed,expected_mixed,rtol=2e-8)
    np.testing.assert_allclose(compensated_ground(np.ones(n),np.sin(x)+.7*sin_lapse),
                               0,atol=5e-12)
    np.testing.assert_allclose(joint(.46,0),ground(.46),rtol=2e-13)
    print(f"Finite-range compensated detector: mixed correction {mixed:.8f}, "
          f"target {expected_mixed:.8f}; original flat response at finite lapse preserved")


if __name__=="__main__":
    for k in (.35,1.4,3.8):
        print(f"k={k}: directly integrated spatial trace-channel Hessian {direct_spatial_hessian(k,1.2):.8f}")
    spectral_measure(1.)
    local_tensor_completion()
    lapse_detector()
