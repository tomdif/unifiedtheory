"""Quantum proper-time domain and exact high-boost packet levels at small rod volume."""

from math import exp, log, pi, sqrt

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.integrate import quad

from tensor_lorentz_packet_transport import IDENTITY, PAULI, port_energy
from tensor_lorentz_plane_clock import group, inv


def unitary_radial_transform():
    x, slope, c, energy = sp.symbols("x slope c energy", positive=True)
    u = sp.Function("u")(x)
    # x=2 exp(slope*tau/2)/slope; multiplication by exp(-slope*tau/2)=2/(slope*x).
    w = 2/(slope*x)
    d_tau = lambda value: slope*x*sp.diff(value,x)/2
    transformed = sp.sqrt(w)*w*(energy*(sp.sqrt(w)*u) + c*d_tau(d_tau(sp.sqrt(w)*u)))
    target = c*sp.diff(u,x,2)+(c/4+4*energy/slope**2)*u/x**2
    assert sp.simplify(transformed-target) == 0


def spectrum_and_wall():
    mp.mp.dps = 48
    sigma, phase = mp.mpf("1.6"),mp.mpf("0.37")
    gamma_arg = mp.arg(mp.gamma(1j*sigma))
    momenta = [2*mp.exp((2*gamma_arg-phase+2*pi*n)/(2*sigma)) for n in [-1,0,1]]
    for momentum in momenta:
        coefficients = mp.gamma(1j*sigma)/mp.gamma(-1j*sigma)*(momentum/2)**(-2j*sigma)
        assert abs(coefficients-mp.exp(1j*phase)) < 2e-14
        x = mp.mpf("1.1")
        vec = lambda y: mp.sqrt(y)*mp.besselk(1j*sigma,momentum*y)
        residual = mp.diff(vec,x,2)+(mp.mpf("0.25")+sigma**2)*vec(x)/x**2-momentum**2*vec(x)
        assert abs(residual) < mp.mpf("1e-40")
    ratio = float((momenta[2]/momenta[1])**2)
    print(f"proper-lapse bound eigenvalue ratio={ratio:.7f}; "
          f"analytic e^(2pi/sigma)={exp(2*pi/float(sigma)):.7f}")
    ds = -3*log(2)/4
    empirical = abs(quad(lambda s: np.cos(2*s*ds),1,3)[0]
                    + 1j*quad(lambda s: np.sin(2*s*ds),1,3)[0])/2
    np.testing.assert_allclose(empirical,abs(np.sinc(2*ds/pi)),atol=1e-14)
    print(f"adjacent hard-wall reflection overlap, equal sigma band [1,3]: {empirical:.8f}")


def packet_limit():
    mp.mp.dps = 85
    i = mp.j
    one = mp.eye(2)
    sigma1 = mp.matrix([[0,1],[1,0]])
    sigma2 = mp.matrix([[0,-i],[i,0]])
    sigma3 = mp.matrix([[1,0],[0,-1]])
    inner = lambda a,b: mp.re(mp.fsum(mp.conj(a[r,c])*b[r,c] for r in range(2) for c in range(2)))

    def gaussian_level(a,b,lapse):
        t = a/(2*b*b)
        ch,sh = mp.cosh(t),mp.sinh(t)
        first,second = ch*one+sh*sigma1, ch*one-sh*sigma2
        first_i,second_i = ch*one-sh*sigma1,ch*one+sh*sigma2
        inverse = second@first@second_i@first_i
        # Complex two-column expression for the same eight-real-coordinate Gaussian.
        precision = one + inverse.H@inverse
        determinant = 2 + inner(inverse,inverse)
        covariance = mp.matrix([[precision[1,1],-precision[0,1]],
                                [-precision[1,0],precision[0,0]]])/determinant
        rod, dual = lapse*one,-b*sigma3
        center = covariance @ (rod+inverse.H@rod)
        wave = (inverse.H-one)@(i*dual)
        log_mod = (4*mp.log(2)-2*mp.log(determinant)
                   -(inner(center-rod,center-rod)+inner(inverse@center-rod,inverse@center-rod)
                     +inner(wave,covariance@wave))/2)
        inc = mp.expm1(log_mod+1j*inner(wave,center))
        diag,off = a*mp.im(inc),(-2*mp.re(inc)-a*a*abs(inc)**2)/4
        gap = a**-4 - diag
        return (diag-2*off/(gap+mp.sqrt(gap**2+4*off)))/a**3, 16/determinant**2

    for a,b in [(0.12,0.72),(0.19,0.43)]:
        t = a/(2*b*b)
        g1,g2 = group(t*PAULI[0]),group(-t*PAULI[1])
        loop = g1@g2@inv(g1)@inv(g2)
        direct = port_energy(np.array([1.,0.,0.,0.]),np.array([0.,0.,0.,b]),loop,a)/a**3
        recovered,_ = gaussian_level(mp.mpf(a),mp.mpf(b),mp.mpf(1))
        np.testing.assert_allclose(float(recovered), direct, rtol=2e-8)
    for power in [4,5,6,7,8]:
        a = mp.mpf(2)**-power
        b = a**mp.mpf("0.75")
        e,bound = gaussian_level(a,b,mp.mpf(1))
        other,_ = gaussian_level(a,b,mp.mpf("1.4"))
        quiet = -(2-a*a)/(2*a**3*(a**-4+mp.sqrt(a**-8+2-a*a)))
        print(f"a=2^-{power}  signed density={float(e):+.8g}  "
              f"quiet/a={float(quiet/a):+.8f}  target={-float(b**-3):+.6g}  "
              f"active-overlap bound={float(bound):.2g}  two-lapse difference={float(other-e):.3g}")
        if power >= 6:
            assert abs(e-quiet) < a**2/100
            assert abs(other-e) < a**2/100
            assert abs(e) < a


if __name__ == "__main__":
    unitary_radial_transform()
    spectrum_and_wall()
    packet_limit()
