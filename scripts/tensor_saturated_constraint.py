"""Saturated spin constraints, a periodic Einstein comparison, and trace packets."""

import numpy as np
import sympy as sy
from scipy.special import logsumexp

from holomorphic_tensor_phase_audit import symbol_functions
from tensor_trace_vacuum import TRACE_PROJECTOR, trace_stencils


def check_normal_cost():
    x, eta = sy.symbols("x eta", real=True)
    a = (4*x+4*x**2)/3
    b = sy.sqrt(2)*(4*x-2*x**2)/3
    c = (8*x+2*x**2)/3
    normal = sy.Matrix([[a, eta*b], [eta*b, c]])
    transverse_trace = sy.Matrix([2/sy.sqrt(3), -sy.sqrt(sy.Rational(2, 3))])
    det = normal.det()
    assert sy.expand(det-8*x**3-(1-eta**2)*b**2) == 0
    trace_cost = sy.factor(det/c)
    observed_cost = sy.factor(1/(transverse_trace.T*normal.inv()*transverse_trace)[0])
    assert sy.factor(trace_cost.subs(eta, 1)-12*x**2/(4+x)) == 0
    assert sy.factor(observed_cost.subs(eta, 1)-x**2) == 0
    assert sy.limit(observed_cost.subs(eta, -1)/x**2, x, 0) == 9
    assert sy.simplify(sy.limit(observed_cost/x, x, 0)-4*(1-eta**2)/(5+4*eta)) == 0
    native = symbol_functions(trace_stencils()[0])
    reflect = 2*np.asarray(TRACE_PROJECTOR, dtype=float)-np.eye(6)
    t = np.r_[np.ones(3)/np.sqrt(3), np.zeros(3)]
    for k in ([0.31, 0., 0.], [0.6, -0.24, 0.51], [1.1, 0.3, -1.4]):
        s = np.sin(k)
        nz = s/np.linalg.norm(s)
        longitudinal = np.sqrt(1.5)*(np.outer(nz, nz)-np.eye(3)/3)
        v = np.r_[longitudinal.diagonal(), np.sqrt(2)*longitudinal[[0, 1, 2], [1, 2, 0]]]
        basis = np.column_stack((t, v))
        matrix = native(k)[3]
        for mix in (-1., -0.4, 0., 0.53, 1.):
            test = ((1+mix)*matrix+(1-mix)*reflect @ matrix @ reflect)/2
            exact = np.asarray(normal.subs({eta: mix, x: s @ s}), dtype=float)
            assert np.max(np.abs(basis.T @ test @ basis-exact)) < 9e-14
    print("centered normal block: exact trace and transverse-scalar costs, all mixing strengths")


def periodic_cmc(strain_ratio, sites=128):
    # Mean-one conformal factor. Eliminate the constant mean curvature
    # by the zero Fourier equation, then solve for the nonconstant modes.
    angle = 2*np.pi*np.arange(sites)/sites
    density = np.cos(angle)**2
    modes = np.fft.fftfreq(sites)*sites
    inv = np.zeros(sites)
    inv[1:] = 1/(8*modes[1:]**2)
    phi = np.ones(sites)
    for _ in range(40):
        curvature = np.mean(density*phi**-7)/np.mean(phi**5)
        rhs = strain_ratio**2*(density*phi**-7-curvature*phi**5)
        update = 1+np.fft.ifft(inv*np.fft.fft(rhs)).real
        if np.max(np.abs(update-phi)) < 4e-16:
            break
        phi = update
    else:
        raise AssertionError("CMC iteration did not converge")
    residual = 8*np.fft.ifft(modes**2*np.fft.fft(phi)).real-rhs
    assert np.max(np.abs(residual)) < 2e-11 and abs(np.mean(rhs)) < 1e-14
    return np.fft.fft(2*(phi**4-1))[2].real/sites


def check_wave_benchmark():
    strength = 1.
    kappa = 45/4
    target = strength**2/(32*np.pi)
    density_floor = kappa**2*strength**4*np.pi**2/4
    previous = np.inf
    for length in [9, 17, 33, 65, 129]:
        wave = 2*np.pi/length
        volume = length**3
        radius = round(kappa*length**4)
        strain = strength*np.sqrt(wave/volume)
        scalar_mode = np.sqrt(volume)*periodic_cmc(strain/wave)
        scaled = np.sqrt(length)*scalar_mode
        x = np.sin(2*wave)**2
        cost = radius**2*x**2*scalar_mode**2/volume
        assert abs(scaled-target)/target < 0.001
        assert abs(cost-density_floor) < previous
        previous = abs(cost-density_floor)
    assert previous/density_floor < 0.01
    print(f"periodic Einstein wave: scaled transverse trace {scaled:.9f}, limit {target:.9f}; "
          f"spin energy-density cost {cost:.5f}, limit {density_floor:.5f}")


def trace_packet(capacity, occupation, transverse, cutoff):
    b = np.sqrt(capacity*occupation*(1-occupation))
    n = np.arange(1, cutoff+1)
    ratios = b/np.sqrt(n*(capacity-transverse-n+1)/capacity)
    steps = 2*np.log(ratios)
    peak = int(np.argmin(np.abs(steps)))
    log_weights = np.r_[-np.cumsum(steps[:peak][::-1])[::-1], 0., np.cumsum(steps[peak:])]
    return np.exp((log_weights-logsumexp(log_weights))/2)


def check_packet_intertwiner():
    for capacity in [120, 480, 1920, 7680]:
        nu = 0.2
        b = np.sqrt(capacity*nu*(1-nu))
        cutoff = capacity//2
        n = np.arange(cutoff+1)
        weights = [trace_packet(capacity, nu, m, cutoff) for m in range(7)]
        factors = []
        for m, state in enumerate(weights):
            lowered = np.r_[np.sqrt(n[1:]*(capacity-m-n[1:]+1)/capacity)*state[1:], 0.]
            relative = np.linalg.norm(lowered-b*state)/b
            assert abs(relative-state[-1]) < 2e-13
            if m:
                shadow = np.sqrt((capacity-m-n+1)/capacity)*state
                coeff = np.linalg.norm(shadow)
                assert np.linalg.norm(shadow-coeff*weights[m-1]) < 2e-13
                factors.append(coeff)
        assert max(abs(v-factors[0]) for v in factors) < 8/capacity
    assert abs(factors[0]**2-(1-nu)) < 0.001
    print("six transverse occupation steps intertwine exactly; trace lowering residual is the cutoff tail")


def check_local_wave_vacuum():
    # Canonically normalized five-flavor traceless sector at saturation.
    size = 31
    axis = 2*np.pi*(np.arange(size)+0.39)/size
    wave = np.stack(np.meshgrid(axis, axis, axis, indexing="ij"), axis=-1).reshape(-1, 3)
    omega = np.linalg.norm(2*np.sin(wave/2), axis=1)
    normal = np.sin(wave)
    normal /= np.linalg.norm(normal, axis=1)[:, None]
    screen = np.eye(3)-normal[:, :, None]*normal[:, None, :]
    basis = [np.diag([1., -1., 0.])/np.sqrt(2), np.diag([1., 1., -2.])/np.sqrt(6)]
    for i, j in [(0, 1), (1, 2), (2, 0)]:
        tensor = np.zeros((3, 3))
        tensor[i, j] = tensor[j, i] = 1/np.sqrt(2)
        basis.append(tensor)
    qq, pp = np.eye(5)/2, np.eye(5)/2
    for j, tensor in enumerate(basis):
        transverse = screen @ tensor @ screen
        projected = transverse-screen*transverse.trace(axis1=1, axis2=2)[:, None, None]/2
        column = np.einsum("nxy,ixy->ni", projected, basis)
        qq[:, j] += ((1/omega-1)[:, None]*column).mean(axis=0)/2
        pp[:, j] += ((omega-1)[:, None]*column).mean(axis=0)/2
    eigenvalues = np.linalg.eigvals(qq @ pp)
    assert max(abs(eigenvalues.imag)) < 1e-12
    lowest = np.sqrt(min(eigenvalues.real))
    assert lowest > 0.53
    print(f"one-site traceless wave vacuum: least symplectic eigenvalue {lowest:.6f} (pure value 0.5)")


if __name__ == "__main__":
    check_normal_cost()
    check_wave_benchmark()
    check_packet_intertwiner()
    check_local_wave_vacuum()
