"""Check the cutoff mass constants and the interacting scalar force identity."""
import numpy as np
from scipy.integrate import dblquad, quad
from scipy.linalg import eigh
from scipy.special import bdtr
from numpy.polynomial.legendre import leggauss


def limiting_covariances():
    b = 2 * np.arcsin(1 / np.sqrt(8))
    # Divergence theorem cancels the integrable central singularity.
    face, _ = dblquad(lambda y, x: 1 / np.sqrt(1 + x*x + y*y),
                      0, 1, lambda x: 0, lambda x: 1)
    cube = 12 * face * b**2 / (16 * np.pi**3)
    exact = b**2 * (24*np.log((1+np.sqrt(3))/np.sqrt(2))-2*np.pi) / (16*np.pi**3)
    radial, _ = quad(lambda k: k / (4*np.pi**2), 0, np.pi*np.sqrt(3)/8)
    np.testing.assert_allclose([cube, radial], [exact, 3/512], rtol=1e-12)
    print(f"Window constants: cube {cube:.12f}, ball {radial:.12f}")
    return cube, radial


def free_window_sequence(cube, ball):
    # Uniform quadrature in the positive octant; f_R's convergent sine series
    # gives s_R(x)=2 integral f_R. The small am translates R≈log²(1/am).
    nodes, weights = leggauss(100)
    angles = (nodes+1) * np.pi/2
    measure = weights / 2
    w3 = measure[:, None, None] * measure[None, :, None] * measure[None, None, :]
    errors = []
    for order in (64, 256, 1024):
        squared = np.zeros_like(angles)
        ratio = 1.
        for k in range(1, order+1):
            ratio *= (order-k+1)/(order+k)
            squared += 4*(-1)**(k+1)*ratio*(1-np.cos(k*angles))/k**2
        bands = squared[:, None, None]+squared[None, :, None]+squared[None, None, :]
        variance = w3 / (2 * np.sqrt(bands+np.exp(-2*np.sqrt(order))))
        filt = bdtr(order//8, order, np.sin(angles/2)**2)
        cartesian = filt[:, None, None]*filt[None, :, None]*filt[None, None, :]
        radial = bdtr(order//64, order, np.clip(bands/(3*np.pi**2), 0., 1.))
        covariance = np.array([np.sum(variance * cartesian**2), np.sum(variance * radial**2)])
        errors.append(np.abs(covariance - [cube, ball]))
        print(f"R=L={order}: free scaled covariance cube {covariance[0]:.9f}, "
              f"ball {covariance[1]:.9f}")
    assert np.all(errors[-1] < errors[0])


def interacting_two_mode(dim):
    """Two sites with filter gains (1,s); this tests identities at finite cutoff."""
    s, coupling = .65, .8
    freq = np.array([1.1, 1.6])
    ladder = np.diag(np.sqrt(np.arange(1, dim+6)), 1)
    powers = []
    for w in freq:
        pos = (ladder+ladder.T) / np.sqrt(2*w)
        powers.append([np.linalg.matrix_power(pos, k)[:dim, :dim] for k in range(5)])
    x, y = powers
    h = np.diag((np.arange(dim)[:, None]*freq[0]+np.arange(dim)*freq[1]).ravel())
    h += coupling / 48 * (np.kron(x[4], y[0]) + 6*s*s*np.kron(x[2], y[2])
                          + s**4*np.kron(x[0], y[4]))
    levels, states = eigh(h, subset_by_index=(0, 3))
    ground = states[:, 0]
    shifted = h - levels[0]*np.eye(len(h))
    field = np.kron(x[1], y[0])
    variance = .5 * ground @ (np.kron(x[2], y[0])+s*s*np.kron(x[0], y[2])) @ ground
    omega = np.sqrt(freq[0]**2 + coupling*variance/2)
    fluid = coupling / 12 * (np.kron(x[3], y[0]) + 3*s*s*np.kron(x[1], y[2]))
    force = (fluid - coupling*variance*field/2) @ ground
    probe = field @ ground
    gap_action = shifted @ probe
    residual = shifted @ gap_action - omega**2 * probe
    np.testing.assert_allclose(residual, force, atol=3e-8)
    annihilated = (omega*probe - gap_action)/np.sqrt(2*omega)
    assert np.linalg.norm(annihilated) <= np.linalg.norm(force)/(omega*np.sqrt(2*omega))
    np.testing.assert_allclose(2*probe @ gap_action, 1., atol=2e-10)
    print(f"Two oscillators, dimension {dim} per mode: exact force error "
          f"{np.linalg.norm(residual-force):.2g}, mean squared-mass shift "
          f"{omega**2-freq[0]**2:.7f}, measured first gap {levels[1]-levels[0]:.7f}")
    return variance, levels[1]-levels[0]


def finite_torus_force_bound():
    """Evaluate the three-derivative variance bound at λ=a² on unit tori."""
    for side in (32, 48, 64):
        a = 1/side
        order = int(np.ceil(np.log(side)**2))
        theta = 2*np.pi*np.fft.fftfreq(side)
        squared = np.zeros(side)
        ratio = 1.
        for k in range(1, order+1):
            ratio *= (order-k+1)/(order+k)
            squared += 4*(-1)**(k+1)*ratio*(1-np.cos(k*theta))/k**2
        bands = squared[:, None, None]+squared[None, :, None]+squared[None, None, :]
        e = np.sqrt(a*a + bands)
        filt = bdtr(order//8, order, np.sin(theta/2)**2)
        window = filt[:, None, None]*filt[None, :, None]*filt[None, None, :]
        kernel = window**2/e
        transform = np.fft.fftn(kernel)
        triple_zero = np.fft.ifftn(transform**3)[0, 0, 0].real / kernel.size**2
        residual_sq = a**4/(8*a**3) * triple_zero
        assert 0 < residual_sq < 1e-4*a
        print(f"Unit torus n={side}, λ=a²: upper bound on force norm²/a "
              f"{residual_sq/a:.8g}, free trial squared-mass shift {kernel.mean()/4:.7f}")


if __name__ == "__main__":
    free_window_sequence(*limiting_covariances())
    finite_torus_force_bound()
    np.testing.assert_allclose(interacting_two_mode(28), interacting_two_mode(32), atol=1e-9)
