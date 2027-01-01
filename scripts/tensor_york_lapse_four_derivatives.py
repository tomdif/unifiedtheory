"""Static lapse susceptibility of the filled band versus a local 4D completion.

The rate multiplying the positive fast row is fixed at m^2. The signed bias
48 pi m^3 (n0 + n) acts on the first orbital only. Coefficients multiply
sum_k |n_hat(k)|^2 in the energy per volume (half the Hessian). The spatial
continuum calculation has infinite flat volume. The finite ring is a separate
direct occupied-eigenspace test of the particle-hole formula.
"""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import eigh
from scipy.special import roots_laguerre


def levels(a, bias):
    trace = a*a + 1 + bias
    gap = np.sqrt(trace**2 - 4*bias)
    upper = (trace + gap) / 2
    lower = bias / upper
    top_minus = 2*a*a/(gap*(gap + a*a + bias - 1))
    return lower, upper, top_minus, 1-top_minus


def finite_ring():
    size, mass = 7, 5.4
    sigma = 48*np.pi*mass
    eye = np.eye(size)
    grad = np.roll(eye, 1, axis=1) - eye
    a = mass**2*eye + grad.T @ grad
    fast_rows = np.column_stack((a,eye))
    momenta = 2*np.pi*np.arange(size)/size
    profile = np.sqrt(2)*np.cos(2*momenta)
    for base in (0.,1.):
        def actual(amplitude):
            bias = sigma*(base + amplitude*profile)
            h = fast_rows.T @ fast_rows + np.diag(np.r_[bias, np.zeros(size)])
            occupied = eigh(h, driver="evd")[1][:,:size]
            return mass**2 * (np.sum((fast_rows @ occupied)**2)
                              + bias @ np.sum(occupied[:size]**2,axis=1)) / size

        step = .001
        e = np.array([actual(j*step) for j in (-2,-1,0,1,2)])
        curvature = (-e[0]+16*e[1]-30*e[2]+16*e[3]-e[4])/(24*step**2)
        lower,upper,wm,wp = levels(mass**2+4*np.sin(momenta/2)**2, sigma*base)
        spec = 0.
        for move in (2,-2):
            spec -= .5*mass**2*sigma**2*np.mean(wm*np.roll(wp,move)
                                                /(np.roll(upper,move)-lower))
        print(f"Ring bias {base:g}, occupied energy {curvature:.10f}, "
              f"particle-hole coefficient {spec:.10f}")
        assert abs(spec-curvature) < 8e-8


def continuum_coefficients(mass, base):
    # Independent physical momentum integral, extracting derivatives by Cauchy's
    # formula in q/m. This is valid in a small complex neighborhood of q=0.
    sigma = 48*np.pi*mass
    x, wr = leggauss(76)
    mu, wu = leggauss(42)
    radial = ((1+x)/(1-x))[:,None]
    wr = wr * 2/(1-x)**2 * radial[:,0]**2
    a = mass**2*(1+radial**2)
    lower, _, wm, _ = levels(a, sigma*base)

    def coefficient(k):
        a_q = mass**2*(1+radial**2+2*radial*k*mu+k*k)
        _, upper, _, wp = levels(a_q, sigma*base)
        integral = wr @ ((wm*wp/(upper-lower)) @ wu)
        return -mass**5*sigma**2*integral/(4*np.pi**2)

    angles = 2*np.pi*np.arange(32)/32
    radius = .23
    values = np.array([coefficient(radius*np.exp(1j*t)) for t in angles])
    return np.array([(np.mean(values*np.exp(-1j*j*angles))/(radius*mass)**j).real
                     for j in (0,2,4)])


def zero_bias_position_space(mass):
    # Fourier transforms of 1/(a^2+1) and a^2/(a^2+1)^2 follow from the
    # Yukawa kernels at squared masses m^2 +/- i. The product supplies the
    # spatial moments for the exact k=0, k^2 and k^4 coefficients.
    mu = np.sqrt(mass**2 + 1j)
    u, v = mu.real, mu.imag
    x, weights = roots_laguerre(40)
    r = x/(2*u)
    sin, cos = np.sin(v*r), np.cos(v*r)
    f = sin/(4*np.pi*r)
    g = (sin/r + (u*cos-v*sin)/(2*abs(mu)**2))/(8*np.pi)
    factors = -4*np.pi*mass**2*(48*np.pi*mass)**2*weights*r*r*f*g/(2*u)
    return np.array([sum(factors), -(factors @ r**2)/6, (factors @ r**4)/120])


def main():
    finite_ring()
    for base in (0.,1.):
        for m in (8.,16.,32.,64.):
            actual = continuum_coefficients(m,base)
            if base == 0:
                separate = zero_bias_position_space(m)
                np.testing.assert_allclose(actual,separate,rtol=2e-10,atol=0)
            leading = np.array([-36*np.pi/m,18*np.pi/m**3,-27*np.pi/(4*m**5)])
            covariant_quartic = 3/(10*m*m)
            print(f"Continuum bias {base:g}, m={m:2.0f}: scaled contact/gradient/quartic "
                  f"{actual/leading}, quartic/covariant {actual[2]/covariant_quartic:.8f}")
        assert np.max(abs(actual/leading - 1)) < (.00001 if base == 0 else .005)
        assert -.0004 < actual[2]/covariant_quartic < 0


if __name__ == "__main__":
    main()
