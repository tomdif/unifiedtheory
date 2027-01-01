"""Closed FRW radius in a homogeneous scalar clock (ħ=16πG=1).

For spatial unit S³ volume V0=2π², the proper-lapse constraint is
−p_alpha²/(24 V0 R³)+p_chi²/(2 V0 R³)−6 V0 R=0. The chosen logarithmic
coordinate and flat d(alpha) ordering give Theta=−∂_alpha²/12+48π⁴R⁴.
Positive frequency here means exp(−i omega chi), with p_chi=−omega.
The kinetic term and this clock choice are inputs to the test.
"""
import math
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import erf, roots_legendre

from tensor_york_joint_curvature_phase import reference_energy


def quadrature(a, b, order):
    nodes, weights = roots_legendre(order)
    return (a+b)/2 + (b-a)/2*nodes, (b-a)/2*weights


def spectral_modes(alpha, nu):
    """delta(nu−nu') eigenmodes from the Kontorovich–Lebedev transform.

    z=12π²exp(2alpha), omega=nu/sqrt(3).
    Evaluate K_iν(z) on the contour t+iπ/3 to control cancellation.
    See https://dlmf.nist.gov/10.43.v for the transform normalization.
    """
    z = (12*np.pi**2*np.exp(2*alpha))[:, None]
    t, weights = quadrature(0, 25, 650)
    angle = np.pi/3
    integrand = np.exp(-z*(np.cosh(t)*np.cos(angle) +
                          1j*np.sinh(t)*np.sin(angle)))
    transform = ((integrand*weights) @ np.exp(1j*t[:, None]*nu)).real
    return transform*(2/np.pi)*np.sqrt(nu*np.sinh(np.pi*nu))*np.exp(-angle*nu)


def packet_and_projector():
    left, right, dx = -25., 0., .0125
    alpha = np.arange(left+dx, right, dx)
    inside = alpha > -9.
    grid = alpha[inside]
    nu, weights = quadrature(.2, 11.8, 200)
    modes = spectral_modes(grid, nu)
    envelope = np.exp(-(nu-6)**2/4)
    envelope /= np.sqrt(weights @ envelope**2)
    def packet(time):
        return modes @ (weights*envelope*np.exp(-1j*time*nu/np.sqrt(3)))
    # Independently compute the bounded-frequency part of the Dirichlet
    # tridiagonal operator, on a box much larger than the occupied packet.
    diagonal = 2/(12*dx**2) + 48*np.pi**4*np.exp(4*alpha)
    off = np.full(len(alpha)-1, -1/(12*dx**2))
    energies, eigenvectors = eigh_tridiagonal(
        diagonal, off, select='v', select_range=(0, 13**2/3))
    coefficients = eigenvectors[inside].T @ (np.sqrt(dx)*packet(0).real)
    below = np.count_nonzero(energies < 6**2/3)
    boundary = (np.sqrt(3*energies[below-1])+np.sqrt(3*energies[below]))/2
    # Choose the boundary halfway between two finite-volume samples.
    # Compare the probability for precisely this same interval in the
    # exact continuous spectral measure |a(nu)|² dnu.
    def cdf(x):
        return (erf((x-6)/np.sqrt(2))-erf((.2-6)/np.sqrt(2))) / (
            erf((11.8-6)/np.sqrt(2))-erf((.2-6)/np.sqrt(2)))
    discrete = np.sum(coefficients[:below]**2)
    print(f"spectral projector nu<{boundary:.6f}: continuum {cdf(boundary):.8f}, "
          f"finite difference {discrete:.8f}")
    assert abs(discrete-cdf(boundary)) < .007
    history = []
    for time in (-10., -5., 0., 5., 10.):
        psi = packet(time)
        density = np.abs(psi)**2
        norm = dx*np.sum(density)
        radius = dx*np.dot(density, np.exp(grid))
        momentum = dx*np.vdot(psi, np.gradient(psi, dx)).imag
        fd = eigenvectors @ (coefficients*np.exp(-1j*time*np.sqrt(energies)))
        fd_radius = np.dot(abs(fd)**2, np.exp(alpha))
        print(f"chi={time:5.1f}  norm={norm:.8f}  <R>={radius:.7f}  "
              f"<p_alpha>={momentum:.5f}  FD <R>={fd_radius:.7f}")
        assert abs(norm-1) < 4e-5
        assert abs(radius-fd_radius) < .002
        history.append((radius,momentum))
    assert history[0][1] > 10 and history[-1][1] < -10
    assert history[0][0] < history[1][0] < history[2][0]
    assert history[2][0] > history[3][0] > history[4][0]
    np.testing.assert_allclose(history[0][0],history[-1][0],atol=1.e-10)


def detector_potential(mass, radius):
    """Exact saturated low eigenvalues with the clock inside the detector.

    Volume subtraction is 6m²Vol * N. Only a compact radius test is valid:
    e_n <= min(m²,sN/A_n²), so at fixed m the positive sum is O(R^(21/4))
    while this subtraction grows like R^6. The finite-m potential on the
    full radius line is therefore unbounded below.
    """
    multiplier = 8*np.pi**2*radius**3
    gain = 48*np.pi*mass**3*multiplier
    gap = mass**2
    cap = math.ceil(64*mass*max(radius,1))
    n = np.arange(1,cap+1,dtype=float)
    a = mass**2+(n*n-1)/radius**2
    z = gain/gap
    trace = a*a+1+z
    e = 2*gain/(trace+np.hypot(a*a+z-1,2*a))
    bare = gain/(a*a+1)
    dressing = bare*(gain-bare)/(gap*trace-bare-e)
    source = multiplier*reference_energy(radius,mass)
    value = source-np.sum(n*n*(gain/(a*a*(a*a+1))+dressing))
    cutoff = mass**5
    value -= gain*radius**4/cutoff
    error = ((gain+gain**2/gap)*radius**8/(5*cap**5) +
             gain*radius**4*(1/cutoff**2+2*((mass*radius)**2-1)/(3*cutoff**3)) +
             (gain+gain**2/gap)*radius**8/(5*cutoff**5))
    return value,error


def check_detector():
    # At fixed radius a sufficiently large mass gives a positive compact
    # potential. The same statement at all radii for one mass would be false.
    negative, tail = detector_potential(64, 1.)
    assert negative + tail < -2.e5
    print(f"finite-m check m=64 R=1: dressed potential {negative:.4f}, "
          f"sum tail <{tail:.2g}")
    for radius in (.15,.24,.40):
        target = 48*np.pi**4*radius**4
        deviations = []
        for mass in (512,2048,8192):
            observed, tail = detector_potential(mass,radius)
            deviations.append(target-observed)
            print(f"m={mass:5d} R={radius:g} detector {observed:.8f}, "
                  f"Theta potential {target:.8f}, sum tail <{tail:.2g}")
        # At fixed R the leading dressing loss is proportional to N², since
        # the normal Hamiltonian itself keeps the same gap multiplier.
        multiplier = 8*np.pi**2*radius**3
        leading = 72*np.pi**3*radius**3*multiplier**2
        np.testing.assert_allclose(8192*deviations[-1],leading,rtol=.06)
        assert abs(deviations[-1]) < abs(deviations[0])/10


if __name__ == "__main__":
    packet_and_projector()
    check_detector()
