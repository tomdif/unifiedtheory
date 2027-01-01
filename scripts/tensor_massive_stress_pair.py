"""Test null many-body transfers, a subthreshold pole and the true-vacuum energy."""

from fractions import Fraction

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import brentq


def check_many_body():
    f = Fraction
    final = [(f(1), f(0), f(1, 2)), (f(-1), f(0), f(1, 2))]
    assert all(sum(v*v for v in p) + 1 == f(3, 2)**2 for p in final)
    transfer = [sum(p[i] for p in final) for i in range(3)]
    assert (2*f(3, 2) - 2)**2 == sum(v*v for v in transfer)
    assert final[0][0]*final[1][0] - final[0][1]*final[1][1] == -1
    print("Two-to-two transition: exact nonzero null transfer and transverse quadrupole")


def check_collective():
    points, weights = leggauss(100)
    p = (points+1)[:, None]  # radial cutoff 2, m=1
    w = np.sqrt(1+p*p)
    measure = weights[:, None]*p*p/(2*np.pi**2) * (weights[None, :]/2)
    y = p*p*(1-3*points[None, :]**2)/np.sqrt(6)
    def susceptibility(omega):
        return np.sum(measure*y*y/(2*w*(4*w*w - omega*omega)))

    threshold = susceptibility(2)
    static = susceptibility(0)
    inverse_coupling = (static + threshold)/2
    pole = brentq(lambda omega: susceptibility(omega) - inverse_coupling, 0, 2)
    dynamic = np.sum(measure*y*y/(32*w**5))
    np.testing.assert_allclose((susceptibility(.004)-static)/.004**2, dynamic, rtol=3e-6)

    def integral(n):
        return np.sum(measure*p**(2*n)/w**(2*n-1))
    np.testing.assert_allclose(static, integral(2)/60)
    cubic = -integral(3)/(420*np.sqrt(6))
    quartic = -integral(4)/1344

    def critical_energy(t, form=1):
        yf = y*form
        inverse = np.sum(measure*yf*yf/(8*w**3))
        x = t*yf/w**2
        # Rationalization avoids subtracting nearly equal square roots.
        return inverse*t*t/2 + np.sum(measure*w*x/(1+np.sqrt(1+x)))/2
    t = .015
    plus, minus = critical_energy(t), critical_energy(-t)
    np.testing.assert_allclose((plus-minus)/(2*t**3), cubic, rtol=.0001)
    np.testing.assert_allclose((plus+minus)/(2*t**4), quartic, rtol=.0001)
    assert plus < 0

    # Choose a signed radial source with an exactly cancelling sampled cubic.
    inner = p < 1.5
    radial3 = measure*p**6/w**5
    balance = (np.sum(radial3*inner)/np.sum(radial3*~inner))**(1/3)
    form = np.where(inner, 1., -balance)
    assert abs(np.sum(radial3*form**3)) < 1e-14
    even = (critical_energy(.15, form)+critical_energy(-.15, form))/2
    assert even < 0
    print(f"Pair pole {pole:.9f} at threshold 2; positive kinetic response {dynamic:.9e}")
    print(f"Critical cubic {cubic:.8e}, quartic {quartic:.8e}, signed-source even energy {even:.8e}")


if __name__ == "__main__":
    check_many_body()
    check_collective()
