"""Proper-time homogeneous rotor dynamics with the finite-mesh Gaussian port energies."""

import numpy as np
from scipy.integrate import solve_ivp
from tensor_lorentz_packet_transport import PAULI, IDENTITY, microscopic, real_coordinates


ORDERS = np.array([[0, 1, 2], [1, 2, 0], [2, 0, 1]])
EXPONENTS = np.array([-2., 3., 6.])/7


def area_jacobian(s):
    return np.array([[0, s[2], s[1]], [s[2], 0, s[0]], [s[1], s[0], 0]])


def kasner(t):
    s = t**EXPONENTS
    b = EXPONENTS*s/t
    return np.concatenate((s, b)), np.concatenate((b, (EXPONENTS-1)*b/t))


def potential(points, a):
    """Batched evaluation of the same 8D Gaussian integral and lower port level."""
    s, b = points[:, :3], points[:, 3:]
    r = a*b/2
    g = (np.cosh(r)[:, :, None, None]*IDENTITY
         + np.sinh(r)[:, :, None, None]*PAULI)
    inverse_g = (np.cosh(r)[:, :, None, None]*IDENTITY
                 - np.sinh(r)[:, :, None, None]*PAULI)
    i, j, k = ORDERS.T
    # For U=g_i g_j g_i^{-1} g_j^{-1}, use its inverse in the pullback.
    inverse_u = g[:, j] @ g[:, i] @ inverse_g[:, j] @ inverse_g[:, i]
    left = (inverse_u[..., :, None, :, None]*IDENTITY[None, None, None, :, None, :])
    left = left.reshape(len(points), 3, 4, 4)
    inverse = np.concatenate((np.concatenate((left.real, -left.imag), axis=-1),
                              np.concatenate((left.imag, left.real), axis=-1)), axis=-2)
    tr = inverse.swapaxes(-1, -2)
    prec = np.eye(8) + tr@inverse
    q = real_coordinates(IDENTITY)
    p_basis = np.stack([real_coordinates(-1j*PAULI[c]) for c in k])
    p = s[:, k, None]*p_basis
    rhs = q + (tr @ q[:, None])[..., 0]
    center = np.linalg.solve(prec, rhs[..., None])[..., 0]
    wave = ((tr-np.eye(8)) @ p[..., None])[..., 0]
    def norm2(v):
        return (v*v).sum(axis=-1)
    logmod = (4*np.log(2) - np.linalg.slogdet(prec)[1]/2
              - norm2(center-q)/2 - norm2((inverse@center[..., None])[..., 0]-q)/2
              - (wave*np.linalg.solve(prec, wave[..., None])[..., 0]).sum(axis=-1)/2)
    inc = np.expm1(logmod+1j*(wave*center).sum(axis=-1))
    diag = a*inc.imag
    off2 = np.maximum(0., -2*inc.real-a*a*abs(inc)**2)/4
    sep = a**-4-diag
    energy = diag - 2*off2/(sep+np.hypot(sep, 2*np.sqrt(off2)))
    return energy.sum(axis=1)/a**3


def gradient(point, a):
    d = np.eye(6)*0.00004
    vals = potential(np.concatenate((point+d, point-d)), a)
    return (vals[:6]-vals[6:])/(2*d[0, 0])


def check():
    x0, u0 = kasner(1.)
    x1, _ = kasner(1.25)
    perturb = x1 + np.array([.09, .02, -.11, .15, -.08, .20])
    rods = np.diag(np.r_[1, perturb[:3]])
    connection = np.zeros((4, 2, 2), dtype=complex)
    connection[1:] = perturb[3:, None, None]*PAULI/2
    zero = np.zeros((4, 4, 2, 2), dtype=complex)
    for a in (.32, .14):
        measured = microscopic(rods, connection, zero, a)
        np.testing.assert_allclose(potential(perturb[None, :], a)[0], -measured, atol=5e-13)
    curvature = (4*np.sum((EXPONENTS*(EXPONENTS-1))**2)
                 + 4*sum((EXPONENTS[i]*EXPONENTS[j])**2 for i, j, _ in ORDERS))
    np.testing.assert_allclose(curvature, 576/343)
    print(f"Kasner Kretschmann at t=1: {curvature:.9f}")
    times = np.linspace(1., 1.7, 80)
    reference = np.array([np.r_[kasner(t)[0], kasner(t)[1]] for t in times])
    errors = []
    for a in (.2, .1, .05):
        mu = a
        def equation(t, state):
            x, u = state[:6], state[6:]
            jac = area_jacobian(x[:3])
            magnetic = np.r_[-jac.T@u[3:], jac@u[:3]]
            return np.r_[u, (magnetic - gradient(x, a))/mu]
        result = solve_ivp(equation, (times[0], times[-1]), np.r_[x0, u0],
                           t_eval=times, method="DOP853", atol=8e-9, rtol=8e-8)
        assert result.success
        diff = np.abs(result.y.T-reference)
        energy = mu*np.sum(result.y[6:].T**2, axis=1)/2 + potential(result.y[:6].T, a)
        assert np.ptp(energy) < 3e-7
        err = [np.max(diff[:, :6]), np.max(diff[:, 6:])]
        errors.append(err)
        print(f"a=mu={a:.3f} maximum coordinate error {err[0]:.7f}, velocity {err[1]:.7f}")
    assert np.all(np.array(errors)[2] < .7*np.array(errors)[0])


if __name__ == "__main__":
    check()
