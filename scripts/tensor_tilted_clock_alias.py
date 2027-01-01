"""Skew Weyl triads, tilted-momentum aliasing and a positive temporal CAR filter.

frame @ sin(p) is the Bloch spin vector, in the convention of
tensor_weyl_tilted_clock.py. The temporal profile is applied to the fermion
field amplitudes, so the addition plus removal CAR gets |response| squared.
"""

from itertools import product

import numpy as np

from tensor_weyl_tilted_clock import PAULI, spin_projector


def lattice_slope_bound(frame, slope):
    """Uniform sufficient speed bound, per slope, allowing independent axis signs."""
    signs = np.array(list(product((-1.,1.), repeat=3)))
    flipped = np.asarray(slope)[..., None, :]*signs
    return np.linalg.norm(flipped@np.asarray(frame).T, axis=-1).max(axis=-1)


def temporal_response(xi):
    """Fourier transform of the density 3/(2π) (sin(t)/t)^4."""
    x = np.abs(np.asarray(xi))/2
    inner = np.minimum(x,1.)
    return np.where(x<1, 1-1.5*inner**2+.75*inner**3, np.maximum(2-x,0)**3/4)


def past_response(xi):
    """Fourier magnitude of the positive four-fold U[-1/4,0] temporal window."""
    return np.sinc(np.asarray(xi)/(8*np.pi))**4


def skew_alias_example():
    """Return a continuum-spacelike tilt sending a regular nonzero Bloch root to 0."""
    frame = np.array([[8.,-4.,0.],[0.,.4,0.],[0.,0.,1.]])
    p = np.pi*np.array([1.,2.,0.])/3
    spin = frame@np.sin(p)
    omega = np.linalg.norm(spin)
    slope = p/omega
    velocity = np.cos(p)*(frame.T@(spin/omega))
    jacobian = 1-slope@velocity
    assert np.linalg.norm(frame@slope)<1 and np.linalg.norm(slope)<1
    assert lattice_slope_bound(frame,slope)>1 and jacobian < -1
    np.testing.assert_allclose(p-slope*omega,0,atol=2e-15)
    return frame,slope,p,omega,jacobian


def graph_car(n,frame,slope,width,profile=temporal_response):
    """Full periodic lattice sum for a smooth height and detector depending on x+2y."""
    x = np.arange(n)/n
    time = 1.15*slope[0]*np.sin(2*np.pi*x)/(2*np.pi)
    detector = 1+.27*np.cos(2*np.pi*x)
    labels = np.rint(np.fft.fftfreq(n)*n).astype(int)
    car = np.zeros((2,2),complex)
    for band in np.array_split(labels,max(1,n//48)):
        q = 2*np.pi*band/n
        momentum = np.stack((q,2*q,np.zeros_like(q)),axis=-1)
        spin = np.sin(momentum)@frame.T
        frequency = n*np.linalg.norm(spin,axis=-1)
        polar = np.zeros_like(spin)
        active = frequency>1e-10
        polar[active] = n*spin[active]/frequency[active,None]
        polar[~active,0] = 1.
        frequency[~active] = 0.
        response = profile(width*frequency)
        for sign in (1,-1):
            phase = 2*np.pi*band[:,None]*x-sign*frequency[:,None]*time
            amplitude = np.mean(detector*np.exp(1j*phase),axis=1)*response
            car += np.einsum('i,ijk->jk',abs(amplitude)**2,spin_projector(polar,sign))
    return car


def target_car(frame,slope):
    x = np.arange(4096)/4096
    detector = 1+.27*np.cos(2*np.pi*x)
    spin = (frame@slope)*1.15*np.cos(2*np.pi*x)[:,None]
    current = np.einsum('xi,ijk->xjk',spin,PAULI)
    return np.mean(detector[:,None,None]**2*np.linalg.inv(np.eye(2)-current),axis=0)


if __name__=='__main__':
    frame,slope,p,omega,jacobian = skew_alias_example()
    print('Alias: dimensionless energy, continuum slope, lattice bound, signed Jacobian',
          omega,np.linalg.norm(frame@slope),lattice_slope_bound(frame,slope),jacobian)
    # For aligned physical axes the lattice bound equals the ordinary spacelike slope.
    np.testing.assert_allclose(lattice_slope_bound(np.diag([.6,1.4,2]),slope),
                               np.linalg.norm(np.diag([.6,1.4,2])@slope))
    goal = target_car(frame,slope)
    for n in (64,128,256,512,1024):
        width = 1/np.sqrt(n)
        assert temporal_response(width*n*omega)==0
        bare = np.linalg.norm(graph_car(n,frame,slope,0)-goal,ord=2)
        filtered = np.linalg.norm(graph_car(n,frame,slope,width)-goal,ord=2)
        past_only = np.linalg.norm(graph_car(n,frame,slope,width,past_response)-goal,ord=2)
        print(f'n={n}: unfiltered graph CAR error {bare:.7f}, '
              f'band-limited {filtered:.7f}, past-only {past_only:.7f}')
    assert bare>.08 and filtered<.004 and past_only<.002
