"""Two-lapse bracket from periodic Lorentz links and their measured Berry matrix."""

import numpy as np
from scipy.special import jv
from tensor_lorentz_packet_transport import IDENTITY, PAULI, continuum, port_energy


K = PAULI/2
J = -1j*K
axes = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]


def inv(g):
    out = g.copy()
    out[..., 0, 0], out[..., 1, 1] = g[..., 1, 1], g[..., 0, 0]
    out[..., 0, 1], out[..., 1, 0] = -g[..., 0, 1], -g[..., 1, 0]
    return out  # all group matrices have unit determinant


def group(x):
    r = np.sqrt(np.einsum("...ij,...ji->...", x, x)/2 + 0j)
    return np.cosh(r)[..., None, None]*IDENTITY + np.sinc(r/(1j*np.pi))[..., None, None]*x


def real_flat(matrix):
    a = matrix.reshape(-1, 4)
    return np.column_stack((a.real, a.imag))


def levels(u, vdual, g, a):
    """Batched exact Gaussian inner products and lower levels; u,vdual are matrices."""
    q, p = real_flat(u), real_flat(1j*vdual)
    l = (inv(g)[:, :, None, :, None]*IDENTITY[None, None, :, None, :]).reshape(-1, 4, 4)
    z = np.concatenate((np.concatenate((l.real, -l.imag), axis=-1),
                        np.concatenate((l.imag, l.real), axis=-1)), axis=-2)
    tr = z.swapaxes(1, 2)
    precision = np.eye(8) + tr@z
    center = np.linalg.solve(precision, q[..., None] + tr@q[..., None])
    wave = (tr-np.eye(8))@p[..., None]
    def norm2(x):
        return (x*x).sum(axis=(-1, -2))
    logmod = (4*np.log(2) - np.linalg.slogdet(precision)[1]/2
              - norm2(center-q[..., None])/2 - norm2(z@center-q[..., None])/2
              - (wave*np.linalg.solve(precision, wave)).sum(axis=(-1, -2))/2)
    inc = np.expm1(logmod + 1j*(wave*center).sum(axis=(-1, -2)))
    diag = a*inc.imag
    off = np.maximum(0., -2*inc.real-a*a*abs(inc)**2)/4
    gap = a**-4-diag
    return diag - 2*off/(gap+np.hypot(gap, 2*np.sqrt(off)))


def derivative(a):
    k = np.fft.fftfreq(len(a), 1/len(a))
    return np.fft.ifft((1j*k).reshape((-1,) + (1,)*(a.ndim-1))*np.fft.fft(a, axis=0), axis=0).real


def fields(x, a):
    s, momenta = x[:, :3], x[:, 3:]
    weighted = s*momenta
    b = s*(weighted.sum(axis=1)[:, None]-2*weighted)/(2*np.prod(s, axis=1)[:, None])
    ds = derivative(s)
    c = s[:, 2]
    omega = b[:, :, None, None]*K
    omega[:, 0] += (ds[:, 0]/c)[:, None, None]*J[1]
    omega[:, 1] -= (ds[:, 1]/c)[:, None, None]*J[0]
    k = np.fft.fftfreq(len(x), 1/len(x))
    bz_mid = np.fft.ifft(np.exp(.5j*a*k)*np.fft.fft(b[:, 2])).real
    omega[:, 2] = bz_mid[:, None, None]*K[2]
    return s, b, ds, group(a*omega)


def energy(x, lapse, a, exact=True):
    s, b, ds, g = fields(x, a)
    dlapse = derivative(lapse)
    if not exact:
        kin = sum(s[:, k]*b[:, i]*b[:, j] for i, j, k in axes)
        return np.mean(lapse*kin + (lapse*ds[:, 0]*ds[:, 1]
                        + dlapse*(s[:, 0]*ds[:, 1]+s[:, 1]*ds[:, 0]))/s[:, 2])
    d = group((a*dlapse/s[:, 2])[:, None, None]*K[2])
    total = np.zeros(len(x))
    for i, j, k in axes:
        gj_plus_i = np.roll(g[:, j], -1, 0) if i == 2 else g[:, j]
        gi_plus_j = np.roll(g[:, i], -1, 0) if j == 2 else g[:, i]
        plaquette = g[:, i] @ gj_plus_i @ inv(gi_plus_j) @ inv(g[:, j])
        total += levels(lapse[:, None, None]*IDENTITY, -s[:, k, None, None]*PAULI[k], plaquette, a)
        side = inv(g[:, i])@d@g[:, i]@inv(np.roll(d, -1, 0) if i == 2 else d)
        total += levels(s[:, j, None, None]*PAULI[j], -s[:, k, None, None]*PAULI[k], side, a)
    return np.mean(total)/a**3


def measured_clock_data(n, harmonics):
    a = 2*np.pi/n
    z = a*np.arange(n)
    A = 1.04 + .07*np.cos(z)
    B = .93 + .09*np.sin(2*z)
    C = 1.12 + .08*np.sin(z)
    b = np.array([.13+.17*np.sin(z), -.06+.12*np.cos(2*z), .19-.07*np.cos(z)]).T
    pa = C*b[:, 1]+B*b[:, 2]
    pb = C*b[:, 0]+A*b[:, 2]
    pc = B*b[:, 0]+A*b[:, 1]
    x = np.column_stack((A, B, C, pa, pb, pc))
    lapses = [1+.2*np.sin(z)+.035*np.cos(2*z), .95+.25*np.cos(z)-.09*np.sin(2*z)]
    basis = [np.ones(n)]
    for k in range(1, harmonics+1):
        basis.extend([np.cos(k*z), np.sin(k*z)])
    directions = np.array([f[:, None]*row for row in np.eye(6) for f in basis])
    derivatives = []
    step = 1e-5
    for dx in directions:
        xp, xm = x+step*dx, x-step*dx
        derivatives.append([(energy(xp, l, a) - energy(xm, l, a))/(2*step) for l in lapses])
    gradients = np.array(derivatives).T
    return x, directions, lapses, gradients, measured_berry(x, directions, a)


def measured_berry(x, directions, a):
    n = len(x)
    s, _, _, g = fields(x, a)
    step = 1e-5
    generators = np.array([inv(g) @ ((fields(x+step*dx, a)[3]-fields(x-step*dx, a)[3])/(2*step))
                           for dx in directions])
    # Exterior derivative of the actual link one-form. d(g^-1 dg)=-l wedge l.
    fmat = np.zeros((len(directions), len(directions)))
    for i, j, k in axes:
        area = s[:, j]*s[:, k]
        darea = directions[:, :, j]*s[:, k] + s[:, j]*directions[:, :, k]
        ell = generators[:, :, i]
        tau = -1j*PAULI[i]
        entry = np.einsum("az,bzij,ji->ab", darea, ell, tau, optimize=True)
        comm = np.einsum("z,azij,bzjk,ki->ab", area, ell, ell, tau, optimize=True)
        half = (entry-comm).imag
        fmat += (half-half.T)/(n*a)
    return fmat


def measured_bracket(n, harmonics):
    x, _, lapses, gradients, fmat = measured_clock_data(n, harmonics)
    a = 2*np.pi/n
    z = a*np.arange(n)
    step = 1e-5
    s = x[:, :3]
    _, _, C, pa, pb, pc = x.T
    bracket = gradients[0] @ np.linalg.solve(fmat, gradients[1])
    ds = derivative(s)
    l, m = lapses
    expected = np.mean((l*derivative(m)-m*derivative(l))/C**2
                       * (pa*ds[:, 0]+pb*ds[:, 1]-C*derivative(pc)))
    dn = .1+np.sin(2*z)+.3*np.cos(z)
    d_lapse = (energy(x, l+step*dn, a)-energy(x, l-step*dn, a))/(2*step)
    return bracket, expected, d_lapse, energy(x, dn, a, exact=False)


def check():
    # Independent single-cell energy sanity check against the original routine.
    u, v = np.array([1.2, 0, 0, 0.]), np.array([0., .4, 0, 0])
    g = group((.2*J[0]+.09*K[1])[None, :, :])
    np.testing.assert_allclose(levels(1.2*IDENTITY[None], -.4*PAULI[0, None], g, .17)[0],
                               port_energy(u, v, g[0], .17), atol=2e-14)
    # Direct epsilon contraction before solving for the rotation and time connection.
    rng = np.random.default_rng(104)
    for _ in range(4):
        s, b, rate = rng.uniform(.7, 1.3, 3), rng.normal(size=3), rng.normal(size=3)
        h, k, d, hp, kp, dp = rng.normal(size=6)
        N = 1.1
        con = np.array([d*K[2], b[0]*K[0]+h*J[1], b[1]*K[1]-k*J[0], b[2]*K[2]])
        grad = np.zeros((4, 4, 2, 2), complex)
        grad[0, 1:] = rate[:, None, None]*K
        grad[3, 0], grad[3, 1], grad[3, 2] = dp*K[2], hp*J[1], -kp*J[0]
        A, B, C = s
        result = continuum(np.diag([N, *s]), con, grad)
        target = -sum(s[j]*s[kx]*rate[i]+N*s[kx]*b[i]*b[j] for i,j,kx in axes)
        target += N*(C*h*k+A*kp+B*hp)+d*C*(B*h+A*k)+A*B*dp
        np.testing.assert_allclose(result, target, atol=1e-13)
    err = []
    for n in (24, 96, 384):
        result, expected, change, target = measured_bracket(n, 3)
        err.append([abs(result-expected), abs(change-target)])
        print(f"{n} cells, 42 phase-space coordinates: bracket {result:.9f}, shift {expected:.9f}; "
              f"lapse variation {change:.8f}, expected {target:.8f}")
    assert abs(expected) > .01 and np.all(np.array(err)[-1] < .2*np.array(err)[0])

    # Periodic standing wave solves the nonlinear constrained system in areal time.
    t = 1.3
    z = np.arange(64)*2*np.pi/64
    amp, k = .17, 2
    chi_t = -amp*k*jv(1, k*t)*np.cos(k*z)
    chi_z = -amp*k*jv(0, k*t)*np.sin(k*z)
    chi_tt = -amp*k*k*(jv(0, k*t)-jv(2, k*t))*np.cos(k*z)/2
    chi_zz = -amp*k*k*jv(0, k*t)*np.cos(k*z)
    np.testing.assert_allclose(chi_tt+chi_t/t, chi_zz, atol=2e-15)
    lhs = derivative(-1/(4*t)+t*(chi_t**2+chi_z**2))
    rhs = 2*chi_t*chi_z+2*t*(chi_tt*chi_z+chi_t*derivative(chi_t))
    np.testing.assert_allclose(lhs, rhs, atol=8e-15)
    assert abs(np.mean(chi_t*chi_z)) < 1e-14
    print("Nonlinear standing-wave constraints: compatible periodic metric")


if __name__ == "__main__":
    check()
