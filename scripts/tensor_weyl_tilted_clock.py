"""Tilted-slice addition/removal sum rule and its normal clock commutator."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.optimize import brentq
from tensor_weyl_ball_modular import PAULI


def spin_projector(direction, sign):
    return (np.eye(2)+sign*np.einsum('...i,ijk->...jk', direction, PAULI))/2


def tilted_symbol(a, k, slope, frame):
    """The Jacobian and Bloch eigenspinors of the native infinite lattice."""
    slope = np.asarray(slope)
    branches = []
    for sign in (1, -1):
        p = np.broadcast_to(a*k, slope.shape).copy()
        for _ in range(256):
            frequency = np.linalg.norm(np.sin(p)@frame.T, axis=-1, keepdims=True)
            next_p = a*k+sign*slope*frequency
            if np.max(abs(next_p-p))<1e-15:
                p = next_p
                break
            p = next_p
        else:
            raise ArithmeticError("Tilted momentum iteration did not converge")
        spin = np.sin(p)@frame.T
        polar = spin/np.linalg.norm(spin, axis=-1, keepdims=True)
        velocity = (polar@frame)*np.cos(p)
        jac = 1-sign*np.sum(slope*velocity, axis=-1)
        branches.append(spin_projector(polar, sign)/jac[..., None, None])
    return sum(branches), branches


def current_normal(symbol, frame):
    traces = np.einsum('...jk,ikj->...i', symbol, PAULI).real
    current = np.concatenate((np.trace(symbol, axis1=-2, axis2=-1).real[..., None],
                              traces@frame), axis=-1)
    det = (symbol[..., 0, 0]*symbol[..., 1, 1]-symbol[..., 0, 1]*symbol[..., 1, 0]).real
    assert np.all(det > 0)
    return current/(2*np.sqrt(det)[..., None])


def affine_check():
    frame = np.array([[1., .12, 0.], [.03, .83, .09], [.04, 0., 1.07]])
    b = np.array([.24, -.18, .35])
    k = np.array([.71, .33, -.50])
    B = np.eye(2)-np.einsum('i,ijk->jk', frame@b, PAULI)
    target = np.linalg.inv(B)
    for a in (.22, .11, .055, .0275, .01375):
        symbol, branches = tilted_symbol(a, k, b, frame)
        err = np.linalg.norm(symbol-target, 2)
        print(f"Affine tilted CAR at a={a}: matrix error {err:.8g}")
        for part in branches:
            low, high = np.linalg.eigvalsh(part)
            assert abs(low) < 2e-15 and high > 0.
    expected = np.r_[1., frame.T@frame@b]/np.sqrt(1-np.linalg.norm(frame@b)**2)
    np.testing.assert_allclose(current_normal(symbol, frame), expected, atol=.00022)


def smooth_graph_check():
    def profile(x):
        return (.55*np.sin(2*np.pi*x)/(2*np.pi)+.11*np.cos(4*np.pi*x)/(4*np.pi),
                .55*np.cos(2*np.pi*x)-.11*np.sin(4*np.pi*x))
    def detector(x):
        return (1+.23*np.cos(2*np.pi*x))*np.exp(4j*np.pi*x)
    z, weights = leggauss(110)
    z = (1+z)/2
    b = profile(z)[1]
    target = np.einsum('i,ijk->jk', weights*abs(detector(z))**2/2,
                       np.linalg.inv(np.eye(2)-b[:, None, None]*PAULI[2]))
    for n in (32, 64, 128, 256, 512):
        x = np.arange(n)/n
        p = np.empty((n, 3))
        p[:, :2] = 2*np.pi*np.array([1., 2.])/n
        p[:, 2] = 2*np.pi*np.fft.fftfreq(n)
        h = n*np.sin(p)
        omega = np.linalg.norm(h, axis=1)
        polar = h/omega[:, None]
        symbol = np.zeros((2, 2), complex)
        for sign in (1, -1):
            phase = (n*p[:, 2, None]*x-sign*omega[:, None]*profile(x)[0])
            amp = np.mean(np.exp(1j*phase)*detector(x).conj(), axis=1)
            symbol += np.einsum('i,ijk->jk', abs(amp)**2, spin_projector(polar, sign))
        err = np.linalg.norm(symbol-target, 2)
        print(f"Full tilted graph, L={n}: measured CAR error {err:.8g}")
    assert err<.002


def null_limit():
    """Follow one positive axial momentum directly to the characteristic slice."""
    for physical_phase in (.001, .000125, .000015625, .000001953125):
        ratios = []
        for lam in (0., .7, 2.3):
            b = 1-lam*physical_phase**(2/3)
            # Sine half-angle avoids loss of significance in the small Jacobian.
            right = brentq(lambda p: p-b*np.sin(p)-physical_phase, 0., np.pi)
            left = brentq(lambda p: p+b*np.sin(p)-physical_phase, 0., np.pi)
            plus = 1/((1-b)+2*b*np.sin(right/2)**2)
            minus = 1/(1+b*np.cos(left))
            u = brentq(lambda s: lam*s+s**3/6-1, 0., 2.)
            scaled = physical_phase**(2/3)*plus
            ratios.append(scaled*(lam+u*u/2))
            if lam == 0:
                normal_time = .5*(np.sqrt(plus/minus)+np.sqrt(minus/plus))
                null_ratio = normal_time*(6*physical_phase)**(1/3)
        print(f"Axial characteristic at ak={physical_phase:g}: "
              f"boost ratio {null_ratio:.8f}, crossover errors "
              f"{max(abs(np.asarray(ratios)-1)):.6g}")
    assert abs(null_ratio-1) < .00015 and max(abs(np.asarray(ratios)-1)) < .00025


def normal_bracket():
    size = 96
    s = 2*np.pi*np.arange(size)/size
    modes = 2*np.pi*np.fft.fftfreq(size, d=2*np.pi/size)
    def derivative(x):
        return np.fft.ifft(1j*modes*np.fft.fft(x)).real
    height = .28*np.sin(s)+.04*np.cos(2*s)
    N = 1+.23*np.cos(s)
    M = .75+.31*np.sin(2*s)
    b = derivative(height)
    tangent = np.stack((b, 0*b, 0*b, np.ones_like(b)), axis=1)
    target = ((M*derivative(N)-N*derivative(M))/(1-b*b))[:, None]*tangent
    k = np.array([.60, -.31, .63])
    for a in (.16, .08, .04, .02):
        def normal(height, z_offset):
            tilt = derivative(height)/(1+derivative(z_offset))
            slopes = np.stack((0*tilt, 0*tilt, tilt), axis=-1)
            return current_normal(tilted_symbol(a, k, slopes, np.eye(3))[0], np.eye(3))
        n0 = normal(height, 0*b)
        def deform(lapse):
            h = 2e-5
            dt, dz = lapse*n0[:, 0], lapse*n0[:, 3]
            return (normal(height+h*dt, h*dz)-normal(height-h*dt, -h*dz))/(2*h)
        measured = M[:, None]*deform(N)-N[:, None]*deform(M)
        err = np.max(np.abs(measured-target))
        print(f"Tilted clock bracket at a={a}: largest component error {err:.8g}")
    assert err<.0004


if __name__ == '__main__':
    affine_check()
    smooth_graph_check()
    normal_bracket()
    null_limit()
