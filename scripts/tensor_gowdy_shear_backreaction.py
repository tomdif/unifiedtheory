"""Native bond Hessian, angular shear vacuum, and finite backreaction tests."""

import numpy as np
from scipy.integrate import quad
from scipy.special import digamma, h2vp, hankel2, roots_laguerre, zeta


def width(p, k, time):
    h = hankel2(abs(p), k*time)
    sigma = np.pi*time*abs(h)**2/4
    d = 1/(2*time)+k*(h2vp(abs(p), k*time)/h).real
    return sigma, d


def native_hessian():
    sites, harmonic, time, p = 20, 2, 0.85, 1.1
    a = 2*np.pi/sites
    mode = np.sqrt(2)*np.cos(2*np.pi*harmonic*np.arange(sites)/sites)
    k = 2*np.sin(harmonic*a/2)/a
    # For common axial position the exact hyperbolic bond is cosh(y_i-y_j).
    def native_excess(eps):
        y = eps*mode
        kinetic = -p*p*np.tanh(y)**2/(2*time)
        bond = 2*time*np.sinh((y-np.roll(y, 1))/2)**2/a**2
        return (kinetic+bond).mean()
    measured = 2*native_excess(1e-4)/1e-8
    predicted = time*k**2-p*p/time
    assert abs(measured-predicted) < 8e-8
    print(f"native transverse Hessian {measured:.9f}, predicted {predicted:.9f}")


def angular_depth():
    nodes, weights = roots_laguerre(100)
    theta = 2*np.pi*np.arange(8192)/8192
    c, s = np.cos(theta), np.sin(theta)
    for p, k, time in ((0, 2, 1.1), (-0.3, 2, 0.85), (0.75, 3, 0.4),
                       (1.5, 1, 0.5), (2.1, 2, 0.45)):
        def angular(x):
            return np.mean(((c+2*x*s)**2+s**2)**(p-0.5))
        # No Hankel or Legendre function enters this preparation.
        raw_norm = sum(w*angular(x/(2*k*time)) for x,w in zip(nodes, weights))/(2*k)
        expected, _ = width(p, k, time)
        assert abs(raw_norm/expected-1) < 2e-7
        if p == 1.5:
            assert abs(raw_norm-(1+1/(k*time)**2)/(2*k)) < 2e-13
        print(f"angular preparation p={p:g} variance {raw_norm:.9g}  relative error {abs(raw_norm/expected-1):.2g}")


def force_check():
    dp, dt = 3e-5, 1e-4
    for p, k, t in ((0.3, 1, 0.85), (1.1, 2, 0.7), (1.5, 1, 0.5)):
        def phase_energy(v):
            return 1/(4*width(v,k,t)[0])
        def connection(u):
            left, dl = width(p-dp,k,u)
            right, dr = width(p+dp,k,u)
            overlap = (left*right)**(-0.25)/np.sqrt(0.5/left+0.5/right-1j*(dr-dl))
            return -np.angle(overlap)/(2*dp)
        dynamic = (phase_energy(p+dp)-phase_energy(p-dp))/(2*dp)
        geometric = (connection(t+dt)-connection(t-dt))/(2*dt)
        target = -p*width(p,k,t)[0]/t**2
        assert abs(dynamic+geometric-target) < 2e-5*abs(target)
        print(f"p={p:g} phase {dynamic:.8f}  connection {geometric:.8f}  native {target:.8f}")


def mode_difference(p, x):
    # Two real oscillators. Avoid subtracting nearly equal moduli at high k.
    x = np.atleast_1d(x).astype(float)
    result = np.empty_like(x)
    use_exact = x < 45
    xx = x[use_exact]
    result[use_exact] = np.pi/2*(abs(hankel2(p, xx))**2-abs(hankel2(0, xx))**2)
    xx = x[~use_exact]
    coeff_p, coeff_0 = 1.0, 1.0
    result[~use_exact] = 0
    for j in range(1, 7):
        odd = 2*j-1
        coeff_p *= odd*(4*p*p-odd**2)/(8*j)
        coeff_0 *= -odd**3/(8*j)
        result[~use_exact] += (coeff_p-coeff_0)/xx**(2*j+1)
    return result


def continuum(p, time, cutoff=16000):
    modes = np.arange(1, cutoff+1, dtype=float)
    tail = p*p/(2*time**3)*zeta(3, cutoff+1)
    return sum(mode_difference(p, time*modes))+tail


def mesh(p, t, sites):
    modes = np.arange(1, sites//2+1)
    a = 2*np.pi/sites
    result = mode_difference(p, t*(2/a)*np.sin(a*modes/2))
    if sites % 2 == 0:
        result[-1] /= 2
    return result.sum()


def cutoff_check():
    p, time = 1.1, 0.9
    limit = continuum(p, time)
    expected_slope = p*p/(16*time**3)
    scaled = []
    for sites in (128, 256, 512, 1024, 2048):
        a = 2*np.pi/sites
        result = mesh(p, time, sites)
        scaled.append((result-limit)/a**2)
    slope = (scaled[-1]-scaled[-2])/np.log(2)
    assert abs(slope/expected_slope-1) < 3e-4
    print(f"continuum variance difference {limit:.9f}, lattice log slope {slope:.8f} vs {expected_slope:.8f}")
    assert abs(continuum(1.5, time)-continuum(0.5, time)-zeta(3)/time**3) < 3e-10
    late_t = 30
    assert abs(continuum(p,late_t)*2*late_t**3/(p*p*zeta(3))-1) < 0.003
    v = 0.25
    def integrand(u):
        if u > 45:
            return (np.exp(-(1-2*v)*u)+np.exp(-(1+2*v)*u)-2*np.exp(-u))/(1-np.exp(-2*u))
        return 2*np.sinh(v*u)**2/np.sinh(u)
    coeff = quad(integrand,0,np.inf)[0]
    exact = digamma(0.5)-(digamma(0.5+v)+digamma(0.5-v))/2
    assert abs(coeff-exact) < 2e-12 and abs(coeff-np.log(2)) < 2e-12


if __name__ == "__main__":
    native_hessian()
    angular_depth()
    force_check()
    cutoff_check()
