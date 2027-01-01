"""Finite-time spectral test for the outgoing one-rotation, two-shear channel.

Uses canonical oscillator normalization on a circle of circumference 2 pi,
hbar=1. A single shear and the outgoing orientation are retained.
"""
import numpy as np
from scipy.optimize import brentq

from tensor_packet_rotation_force import density
from tensor_packet_radiative_clock import port_coefficients


def compact_coefficient():
    def signed(theta, a):
        q = np.array([np.cos(theta/2),0.,np.sin(theta/2),0.])
        return a*a*density(q, np.array([0.,1.,0.]),1.,a)
    def cubic(a, h):
        return (signed(2*h,a)-2*signed(h,a)+2*signed(-h,a)-signed(-2*h,a))/(4*h**3)
    for a in (.16,.08,.04):
        fine = (4*cubic(a,.005)-cubic(a,.01))/3
        print(f"Compact-ring third derivative / 2 at a={a:.2f}: {fine:.9f}")
        # The upper port shifts the odd cubic through the signed denominator.
        predicted = -11/8-3*a**8*(1.5-a*a)/4
        np.testing.assert_allclose(fine, predicted, atol=1e-8, rtol=0.)


def fluctuations(n, gap, sigma, times=(.14,1.3)):
    a = 2*np.pi/n
    theta = 2*np.pi*np.fft.fftfreq(n)
    h = np.abs(np.sin(theta/2))
    gain = port_coefficients(a)[0]
    d = 2*h/a
    omega = d*np.sqrt(1+gain*d*d)
    # Equal-time momentum weights of the undivided second difference in s.
    u2 = 2*h**3/np.sqrt(1+gain*d*d)
    coefficient = (-11/8)*sigma
    total = np.zeros(3+len(times))
    # Iterate over one incoming momentum to keep the refinement linear in memory.
    for angle, current, weight in zip(theta,omega,u2):
        norm2 = (8*coefficient**2/n)*weight*u2*np.sin((angle+theta)/2)**2
        energy = gap+current+omega
        total[:3] += [np.sum(norm2),np.sum(norm2/energy),np.sum(norm2/energy**2)]
        total[3:] += [np.sum(4*norm2*np.sin(t*energy/2)**2/energy**2) for t in times]
    c0, c1 = np.mean(u2), np.mean(u2*np.cos(theta))
    np.testing.assert_allclose(total[0]/n,
                               coefficient**2*4*(c0*c0-c1*c1), rtol=2e-14)
    assert np.all(total[3:] <= 4*total[2])
    return np.r_[np.sqrt(total[0]), total[1], 2*np.sqrt(total[2]), np.sqrt(total[3:])]


def check_repeated_returns(n, gap, sigma, coupling):
    """Keep the vacuum and the full single-rotation/two-wave subspace."""
    a = 2*np.pi/n
    angles = 2*np.pi*np.fft.fftfreq(n)
    h = abs(np.sin(angles/2))
    gain = port_coefficients(a)[0]
    scale = np.sqrt(1+gain*(2*h/a)**2)
    u2 = 2*h**3/scale
    omega = 2*h*scale/a
    # Use one state per unordered pair; diagonal pairs already have their
    # correct normalized identical-boson weight in the ordered double sum.
    i,j = np.triu_indices(n)
    weight = ((8*(11*sigma/8)**2/n)*u2[i]*u2[j]*np.sin((angles[i]+angles[j])/2)**2
              *np.where(i==j,1.,2.))
    energy = gap+omega[i]+omega[j]
    g2 = coupling**2
    upper = g2*(weight/energy).sum()
    moment = g2*(weight/energy**2).sum()
    shift = brentq(lambda x:x-g2*np.sum(weight/(energy+x)),0.,upper)
    overlap = 1/(1+g2*np.sum(weight/(energy+shift)**2))
    assert upper/(1+moment)-1e-11 <= shift <= upper
    assert 1-overlap <= moment
    if n==13:
        hamiltonian = np.diag(np.r_[0.,energy])
        hamiltonian[0,1:] = hamiltonian[1:,0] = coupling*np.sqrt(weight)
        ev,basis = np.linalg.eigh(hamiltonian)
        np.testing.assert_allclose([ev[0],abs(basis[0,0])**2],[-shift,overlap],atol=1e-13)
        for t in (.1,1.,3.):
            evolved = basis @ (np.exp(-1j*t*ev)*basis[0,:])
            reference = np.eye(len(ev))[0]*np.exp(1j*t*shift)
            assert np.linalg.norm(evolved-reference)<=2*np.sqrt(1-overlap)+1e-13
    print(f"Exact compressed repeated returns n={n}, coupling={coupling}, "
          f"ground energy {-shift:.8f}, squared vacuum overlap {overlap:.8f}")


if __name__ == '__main__':
    from scipy.integrate import quad

    compact_coefficient()
    gap = 1.2
    sigma = 1/np.sqrt(2*gap)
    limit = abs(11*sigma/8)*2*np.sqrt((8/(3*np.pi))**2-(8/(5*np.pi))**2)
    last = []
    for n in (33,65,129,257,513,1025):
        v = fluctuations(n,gap,sigma)
        print(f"n={n:4d}, bare norm {v[0]:.6f}, second-order energy magnitude {v[1]:.6f}, "
              f"uniform first-order evolution bound {v[2]:.6f}, "
              f"actual norms t=.14,1.3: {v[3]:.6f}, {v[4]:.6f}")
        last.append(v)
    np.testing.assert_allclose(last[-1][0]/np.sqrt(n), limit,rtol=1e-5)
    np.testing.assert_allclose(last[-1][1]/last[-2][1],1.,atol=.005)
    np.testing.assert_allclose(last[-1][2]/last[-2][2],1/np.sqrt(2),atol=.003)
    # Sum/difference angle variables separate the limiting spectral integral.
    one = quad(lambda t:t*t*(1-t*t)**3,0,1)[0]
    two = quad(lambda v:np.cos(v)**8,0,np.pi/2)[0]
    j1 = 16*one*two/np.pi**2
    np.testing.assert_allclose(j1,1/(9*np.pi),rtol=2e-14)
    energy_shift = -(32/9)*(11*sigma/8)**2
    extrapolated = 2*last[-1][1]-last[-2][1]
    np.testing.assert_allclose(extrapolated,-energy_shift,rtol=2e-5)
    print(f"Exact second-order virtual energy from this channel: {energy_shift:.9f}")
    for n in (13,65,257,1025):
        check_repeated_returns(n,gap,sigma,1.)
