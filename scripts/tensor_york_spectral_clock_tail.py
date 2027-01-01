"""Vacuum occupation response to separated normal-clock pulses in flat three-space."""
import math
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.integrate import quad
from scipy.special import exp1


def form(k, mass):
    t = k/(2*mass)
    if abs(t)<1.e-3:
        return 1-6*t*t/5+9*t**4/7
    return 1.5*(np.arctan(t)/t-1/(1+t*t))/(t*t)


def continuum_response(k, mass, order=140, longitudinal=False):
    """Differentiate the two resolvents in the plane-wave basis without a heat expansion."""
    u, w = leggauss(order)
    x = (u+1)/2
    p = (x/(1-x))[:,None]
    radial = (w/(2*(1-x)**2))[:,None]
    angle = u[None,:]
    energy = p*p+mass**2
    neighbor = energy+2*k*p*angle+k*k
    if longitudinal:
        insertion = (p*angle+k/2)**2
        at_zero = (p*angle)**2
    else:
        at_zero = p*p*(1-angle**2)/2
        insertion = at_zero+k*k/4
    integral = np.sum(radial*w[None,:]*p*p*(insertion/neighbor-at_zero/energy)/energy**2)
    return (48*np.pi*mass**3)*(2/(4*np.pi**2))*integral/(k*k/2)


def radial_response(r, mass, radius=.6, order=75):
    """Point source data for a smooth nonnegative clock compactly supported in a ball."""
    angle, w = leggauss(order)
    a = radius*(angle[:,None]+1)/2
    bump = np.exp(1-1/(1-(a/radius)**2))
    distance = np.sqrt(r*r+a*a-2*r*a*angle[None,:])
    weights = 2*np.pi*a*a*bump*(radius/2)*w[:,None]*w[None,:]
    prefactor = 3*mass**3/np.pi
    value = weights*(prefactor*exp1(2*mass*distance))
    derivative = weights*(-prefactor*np.exp(-2*mass*distance)
                          *(r-a*angle[None,:])/distance**2)
    return value.sum(),derivative.sum()


def spectral_kernel(t):
    if t > 1:
        return spectral_kernel(1/t)
    if t < 1.e-3:
        return 2*t*t/3 + 4*t**4/15
    return ((t+1/t)*np.arctanh(t) - 1)/2


def check_positive_spectral_sum_rule():
    # Reflection t -> 1/t maps the second half of the log-scale integral to (0,1).
    total = 2*quad(lambda t: spectral_kernel(t)/t, 0., 1., epsabs=1e-12)[0]
    np.testing.assert_allclose(total, 1., atol=4e-13)
    for k in (.5, 1., 2., 5.):
        def integrand(p):
            return (p/(1+p*p))**2*spectral_kernel(2*p/k)
        integral = quad(integrand, 0., k/2)[0] + quad(integrand, k/2, np.inf)[0]
        coefficient = integral / (4*np.pi**2*k*k)
        np.testing.assert_allclose(96*np.pi*coefficient, form(k, 1.), rtol=2e-9)
    print(f"Positive spectral kernel log-scale integral {total:.12f}")


def main():
    check_positive_spectral_sum_rule()
    for k in (.5,1.,2.,5.):
        spectral = continuum_response(k,1.)
        pure_coordinate = continuum_response(k,1.,longitudinal=True)
        np.testing.assert_allclose(spectral, form(k,1.), atol=1e-11)
        assert abs(pure_coordinate)<2e-11
        print(f"clock wave {k:g}, direct occupation gain {spectral:.9f}, "
              f"longitudinal response {pure_coordinate:.2e}")
    k_sq, l_sq = 1., 4.
    for mass in (1.,2.,4.,8.,16.):
        diff = form(math.sqrt(k_sq),mass)-form(math.sqrt(l_sq),mass)
        tt = np.sqrt(2)*.8*diff
        ricci = 8*diff
        print(f"mass {mass:4.0f}, TT metric commutator {tt:.9f}, "
              f"scalar curvature commutator {ricci:.9f}")
    r, dr = 1.5,1.e-4
    _, slope = radial_response(r,1.)
    direct = (radial_response(r+dr,1.)[0]-radial_response(r-dr,1.)[0])/(2*dr)
    np.testing.assert_allclose(direct,slope,rtol=2e-8)
    ricci = 4*slope/r
    assert ricci<-.001
    print(f"disjoint compact pulses, curvature commutator at r={r:g} equals {ricci:.9f}")
    # The compensating two-mass reading cancels the whole order m^-2 error.
    def improved(m):
        return 2*(form(1.,np.sqrt(2)*m)-form(2.,np.sqrt(2)*m))-(form(1.,m)-form(2.,m))
    ratio = abs(improved(8.)/improved(16.))
    print(f"two-mass improvement ratio at masses 8 and 16: {ratio:.5f}")
    assert 15 < ratio < 16


if __name__=="__main__":
    main()
