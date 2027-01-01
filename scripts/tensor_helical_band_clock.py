"""Helical metric: exact transverse Gaussian integral and independent probe-band spectrum."""

import numpy as np
from scipy.linalg import eigh
from scipy.special import ndtri, roots_legendre
from scipy.stats import qmc


def stiffness(ratio):
    # The integral is stable also when the probe range is very short.
    x,w = roots_legendre(96)
    x = (x+1)/2
    return 1.5*np.dot(w,x*x/(1+ratio**2*x*x))


def floquet_response(mass, twist, strain, count):
    """Subtracted trace density / flat density on the periodic infinite cover."""
    l = np.arange(-count,count+1)
    bloch, weights = roots_legendre(8)
    profile = np.eye(len(l))*np.cosh(strain)
    off = np.diag(np.full(len(l)-1,-.5*np.sinh(strain)),1)
    profile += off+off.T
    vals, axes = eigh(profile)
    inverse_root = (axes/np.sqrt(vals))@axes.T
    inverse = inverse_root@inverse_root
    total = 0.
    for alpha,weight in zip(bloch,weights):
        kinetic = mass**2+twist**2*(2*l+alpha)**2
        spectrum,states = eigh((inverse_root*kinetic)@inverse_root)
        gram = states.T@inverse@states
        first,second = np.broadcast_arrays(spectrum[:,None],spectrum[None,:])
        relative = (first-second)/second
        close = abs(relative)<1.e-6
        integral = np.empty_like(relative)
        integral[close] = (1-relative[close]/2+relative[close]**2/3)/second[close]
        integral[~close] = np.log1p(relative[~close])/(first-second)[~close]
        total += weight*(sum(1/kinetic)-np.sum(gram**2*integral))
    # ∫dq/(2π) ∫d²p/(2π)², with the substitution s=|p|².
    density = twist*total/(8*np.pi**2)
    return density*(8*np.pi*mass)


def bridge_response(mass, twist, amplitudes, steps=64):
    # Joint integral over t distributed as Gamma(1/2,M²) and a standard Brownian
    # bridge. Sobol sampling is an independent numerical check of the exact formula.
    points = qmc.Sobol(steps+1,scramble=True,seed=18342).random_base2(14)
    normals = ndtri(points)
    root_time = abs(normals[:,0])/(np.sqrt(2)*mass)
    path = np.cumsum(normals[:,1:],axis=1)/np.sqrt(steps)
    path -= path[:,-1,None]*np.arange(1,steps+1)[None,:]/steps
    mean_phase = np.mean(np.exp(2j*np.sqrt(2)*twist*root_time[:,None]*path),axis=1)
    defect = np.maximum(0.,1-abs(mean_phase)**2)
    return np.array([np.mean(1-1/np.sqrt(1+(np.sinh(r)**2)*defect)) for r in amplitudes])


def ground_and_dispersion():
    mass, twist = 1.35,.84
    amplitudes = np.array([.1,.55,1.15])
    bridge = bridge_response(mass,twist,amplitudes)
    small = np.array([floquet_response(mass,twist,r,12) for r in amplitudes])
    spectral = np.array([floquet_response(mass,twist,r,30) for r in amplitudes])
    assert np.all(bridge>0) and np.all(np.diff(bridge)>0) and np.all(bridge<1)
    # Finite truncation in longitudinal Fourier modes leaves a small boundary error.
    assert np.max(abs(spectral-bridge))<.0016
    assert np.max(abs(spectral-bridge))<np.max(abs(small-bridge))+.0003
    coefficient = .5*(1-np.arctan(twist/mass)/(twist/mass))
    forward = floquet_response(mass,twist,.015,30)/np.sinh(.015)**2
    assert abs(forward-coefficient)<2e-4
    print("Helical band energy / flat subtraction scale:")
    print("  independent Floquet bands",spectral," Brownian bridges",bridge)
    print(f"Curvature coefficient, spectral {forward:.8f}, analytic {coefficient:.8f}")
    for z in (.2,1.,3.):
        measured = stiffness(z)
        np.testing.assert_allclose(measured,3*(1-np.arctan(z)/z)/z**2,atol=3e-13)
        print(f"Twist/probe mass {z:g}, relative squared tensor speed {measured:.8f}")


def clock_observables():
    # Compressed log-length measurement on the expanding momentum half-line.
    # Exponential momentum data give a Cauchy density for the measured log length.
    length = 1.3
    threshold = 2.1
    cumulative = .5+np.arctan(np.log(threshold)/length)/np.pi
    assert .5<cumulative<1
    estimates = []
    for bound in (6,9,12):
        x,w = roots_legendre(96)
        coord = bound*x
        estimates.append(bound*np.dot(w,np.exp(coord)*length/(np.pi*(coord**2+length**2))))
    assert estimates[2]>5*estimates[1]>10*estimates[0]
    print(f"Bounded length measurement Pr[B<{threshold:g}]={cumulative:.7f}; "
          f"truncated means {np.array(estimates)}")


if __name__=="__main__":
    ground_and_dispersion()
    clock_observables()
