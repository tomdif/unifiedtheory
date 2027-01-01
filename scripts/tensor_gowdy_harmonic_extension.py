"""Finite positive one-particle matrices for the half-line Gowdy mode band."""

from dataclasses import dataclass

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigh
from scipy.optimize import brentq
from scipy.special import gamma, j0, kv, roots_hermitenorm, y0


def gaussian_channels(order):
    x, w = roots_hermitenorm(order)
    w /= np.sqrt(2 * np.pi)
    return np.multiply.outer(x, x).ravel(), np.sqrt(np.multiply.outer(w, w)).ravel()


def bessel_sigma(n, time):
    return np.pi * time * (j0(n*time)**2 + y0(n*time)**2) / 4


def numerical_sigma(n, time):
    # The product XY of two standard normals has density K_0(|z|)/pi.
    from scipy.special import k0
    integrand = lambda z: k0(z) / (np.pi * np.hypot(n, z / (2*time)))
    return quad(integrand, 0, np.inf, epsabs=2e-13, epsrel=2e-13)[0]


def reconstructed_potential(n, time, gain, products, probabilities):
    """Recover the frequency from the measured variance and boundary phase only.

    Here kappa^2=n^2+(gain*XY/T)^2. All derivatives act on the Gaussian average.
    """
    alpha = (gain*products/time)**2
    kappa = np.sqrt(n*n + alpha)
    scaled_sigma = probabilities @ (n/kappa)
    sigma = scaled_sigma / (2*n)
    dt_sigma = probabilities @ (alpha/(2*time*kappa**3))
    dt2_sigma = probabilities @ (-3*n*n*alpha/(2*time*time*kappa**5))
    # Compute 1/(4 sigma^2)-n^2 without subtracting two large close numbers.
    defect = probabilities @ (alpha/(kappa*(kappa+n)))
    phase_excess = n*n*defect*(1+scaled_sigma)/scaled_sigma**2
    return phase_excess - dt2_sigma/(2*sigma) + (dt_sigma/(2*sigma))**2


def gain_selection_check():
    products, g = gaussian_channels(128)
    def potential(n, time, gain):
        return reconstructed_potential(n, time, gain, products, g*g)
    # Select a common local mass term across two different spatial harmonics.
    # No value for that term or its time profile is supplied to the root finder.
    time = 0.9
    defect = lambda gain: potential(4, time, gain) - potential(9, time, gain)
    root = brentq(defect, 0.3, 0.7, xtol=2e-14)
    assert abs(root - 0.5) < 1e-10
    assert defect(0) == 0
    print(f'nonzero common-potential gain {root:.12g}')
    observed = []
    for n, time in ((3, 0.9), (4, 1.2), (7, 0.75), (30, 0.5)):
        observed.append(time*time*potential(n, time, root))
    assert np.max(np.abs(np.array(observed) - root**2)) < 2e-10
    print('reconstructed T^2 potential range', min(observed), max(observed))
    for gain in (0.25, np.sqrt(0.125), np.sqrt(0.5), 1):
        a, b, time = 192, 384, 0.9
        second = time**4 * (potential(a, time, gain) - potential(b, time, gain)) / (a**-2-b**-2)
        prediction = 1.5*gain**2*(1-4*gain**2)
        assert abs(second/prediction - 1) < 0.002
        print(f'gain {gain:g}: measured high-harmonic coefficient {second:.8g}, '
              f'Gaussian moment value {prediction:.8g}')


def continuous_product_potential(n, time, density, upper):
    """Use sigma and its first two T derivatives for a measured product magnitude."""
    def average(func):
        return quad(lambda w: density(w)*func((w/time)**2, np.hypot(n, w/time)),
                    0, upper, epsabs=6e-13, epsrel=6e-13, limit=180)[0]
    scaled = average(lambda a, k: n/k)
    sigma = scaled/(2*n)
    dt = average(lambda a, k: a/(2*time*k**3))
    dt2 = average(lambda a, k: -3*n*n*a/(2*time**2*k**5))
    defect = average(lambda a, k: a/(k*(k+n)))
    return n*n*defect*(1+scaled)/scaled**2 - dt2/(2*sigma) + (dt/(2*sigma))**2


def inverse_selection_checks():
    # iid unit-variance uniform X,Y; W=|XY|/2 has a logarithmic product density.
    b = 1.5
    uniform = lambda w: np.log(b/w)/b
    v4 = continuous_product_potential(4, 1, uniform, b)
    v9 = continuous_product_potential(9, 1, uniform, b)
    assert abs(v4-v9) > 0.01
    n = 100
    high = n**2*(continuous_product_potential(n, 1, uniform, b) - 0.25)
    assert abs(high - 0.27) < 0.001
    print('uniform tags V4 - V9', v4-v9, 'high-harmonic coefficient', high)
    for log_time in (10, 30, 60):
        t = np.exp(-log_time)
        cutoff = np.arcsinh(b/t)
        logscale = np.log(2*b/t)
        remainder = quad(lambda u: -np.log(-np.expm1(-2*u)), 0, cutoff)[0]
        sigma = t*(logscale*cutoff-cutoff**2/2+remainder)/(2*b)
        assert abs(4*b*sigma/(t*logscale**2) - 1) < 2/logscale**2

    # Gamma products with singular/vanishing factor densities at zero. Independent
    # integration reconstructs the entire time potential for three different masses.
    for alpha in (0.25, 1/3, 0.45):
        beta = 1-alpha
        density = lambda w: 4*kv(alpha-beta, 2*w)/(gamma(alpha)*gamma(beta))
        masses = [t*t*continuous_product_potential(n, t, density, np.inf)
                  for n, t in ((1, 0.4), (3, 0.9), (6, 1.2))]
        assert max(abs(value-alpha*beta) for value in masses) < 1e-9
        print(f'Gamma shapes {alpha:.6g}, {beta:.6g}: '
              f'reconstructed T^2 potential {min(masses):.12g} to {max(masses):.12g}')


@dataclass
class HalfLine:
    n: int
    channels: int
    sites: int
    depth: float

    def __post_init__(self):
        self.product, self.g = gaussian_channels(self.channels)
        self.h = self.depth / self.sites
        self.weights = np.ones(self.sites)
        self.weights[0] = 0.5

    def kernel(self, time):
        """Unit boundary amplitude, Dirichlet at the omitted final site."""
        kappa = np.hypot(self.n, self.product / (2*time))
        decay = 2*np.arcsinh(self.h*kappa/2)
        j = np.arange(self.sites)[:, None]
        profile = (np.exp(-j*decay) * np.expm1(-2*(self.sites-j)*decay)
                   / np.expm1(-2*self.sites*decay))
        return profile * self.g * np.sqrt(self.h*self.weights[:, None])

    def compressed(self, time):
        state = self.kernel(time)
        sigma = np.vdot(state, state).real
        readout = np.sqrt(self.h*self.weights) @ (state @ self.g) / (2*np.sqrt(sigma))
        return sigma, readout

    def matrices(self, time):
        """Real nearest-neighbor constraint rows, actual positive square and boundary energy."""
        channels = len(self.g)
        size = self.sites * channels
        edges = 2*self.channels*(self.channels-1)
        rows = np.zeros(((self.sites-1)*channels+edges, size))
        kappa2 = self.n**2 + (self.product/(2*time))**2
        for j in range(1, self.sites):
            for ch in range(channels):
                row = (j-1)*channels+ch
                rows[row, j*channels+ch] = (2/self.h**2 + kappa2[ch]) / np.sqrt(self.weights[j])
                rows[row, (j-1)*channels+ch] = -1/(self.h**2*np.sqrt(self.weights[j-1]))
                if j+1 < self.sites:
                    rows[row, (j+1)*channels+ch] = -1/(self.h**2*np.sqrt(self.weights[j+1]))
        row = (self.sites-1)*channels
        for x in range(self.channels):
            for y in range(self.channels):
                ch = x*self.channels+y
                for xn, yn in ((x+1,y), (x,y+1)):
                    if xn >= self.channels or yn >= self.channels:
                        continue
                    nxt = xn*self.channels+yn
                    norm = np.hypot(self.g[ch], self.g[nxt]) * np.sqrt(self.h*self.weights[0])
                    rows[row, ch], rows[row, nxt] = self.g[nxt]/norm, -self.g[ch]/norm
                    row += 1
        boundary = np.zeros(size)
        boundary[:channels] = 1/(2*self.h*self.weights[0])
        assert row == len(rows)
        return rows, rows.T @ rows, boundary


def continuum_checks():
    for n, time in ((1, 0.2), (1, 0.5), (2, 0.7), (3, 1.3)):
        expected = bessel_sigma(n, time)
        assert abs(numerical_sigma(n, time) - expected) < 5e-13
    n, time, expected = 2, 0.7, bessel_sigma(2, 0.7)
    previous = None
    for h in (0.12, 0.06, 0.03):
        model = HalfLine(n, 56, round(12/h), 12.0)
        sigma, readout = model.compressed(time)
        errors = np.abs([sigma/expected-1, readout/np.sqrt(expected)-1])
        if previous is not None:
            assert np.all(errors < 0.27 * previous)
        previous = errors
        print(f'mesh h={h:g} relative norm/readout errors {errors[0]:.7g}, {errors[1]:.7g}')
    assert previous[0] < 0.002 and previous[1] < 0.0004
    product, g = gaussian_channels(56)
    kappa = np.hypot(n, product/(2*time))
    dh = 0.06
    decay = 2*np.arcsinh(dh*kappa/2)
    infinite_sigma = (g*g) @ (dh/(2*np.tanh(decay)))
    infinite_raw = (g*g) @ (dh/(4*np.tanh(decay/2)))
    previous = None
    for depth in (1.2, 2.4, 4.8):
        sigma, readout = HalfLine(n, 56, round(depth/dh), depth).compressed(time)
        errors = np.array([infinite_sigma-sigma, infinite_raw-readout*np.sqrt(sigma)])
        assert np.all(errors > 0)
        if previous is not None:
            assert np.all(errors < previous * 0.15)
        previous = errors
    print('finite depth 4.8 norm/raw readout absolute errors', *previous)


def finite_matrix_checks():
    model = HalfLine(1, 3, 5, 3.0)
    time = 0.8
    rows, penalty, boundary = model.matrices(time)
    kernel = model.kernel(time).ravel()
    sigma = kernel @ kernel
    state = kernel / np.sqrt(sigma)
    spectrum, vectors = eigh(penalty)
    assert np.linalg.norm(rows @ state) < 1e-13
    assert abs(spectrum[0]) < 1e-12 and spectrum[1] > 0.1
    assert abs(vectors[:, 0] @ state) > 1-1e-12
    assert abs(state @ (boundary*state) - 1/(2*sigma)) < 2e-14
    print(f'local penalty dimension {len(state)}, exact dark band gap {spectrum[1]:.9g}')
    previous = None
    for strength in (100, 400, 1600):
        energies, states = eigh(strength*penalty + np.diag(boundary), subset_by_index=[0, 0])
        errors = np.array([1/(2*sigma) - energies[0],
                           np.linalg.norm(states[:, 0] - np.sign(states[:, 0] @ state)*state)])
        assert np.all(errors > 0)
        if previous is not None:
            assert np.all(errors < previous * 0.26)
        previous = errors
    print('finite strength 1600 energy/state errors', *previous)


def moving_time_check():
    # Reflections and exchange of the two Gaussian axes fix three channel orbits.
    # Use their invariant subspace only after testing reduction of all local matrices.
    model = HalfLine(1, 3, 4, 2.4)
    start, end = 0.65, 1.3
    classes = np.array([int(x==1)+int(y==1) for x in range(3) for y in range(3)])
    orbit = np.column_stack([(classes==j)/np.sqrt(np.count_nonzero(classes==j)) for j in range(3)])
    basis = np.kron(np.eye(model.sites), orbit)
    def unit(t):
        v = model.kernel(t).ravel()
        assert np.linalg.norm(v-basis @ (basis.T @ v)) < 1e-13
        return basis.T @ v / np.linalg.norm(v)
    phase = quad(lambda t: 1 / (2*model.compressed(t)[0]), start, end, epsabs=3e-13)[0]
    expected = np.exp(-1j*phase) * unit(end)
    strengths = (30, 100, 300)
    rows0, _, boundary = model.matrices(np.inf)
    rows1 = model.matrices(1)[0] - rows0
    coefficients = []
    for mat in (rows0.T @ rows0, rows0.T @ rows1 + rows1.T @ rows0, rows1.T @ rows1,
                np.diag(boundary)):
        small = basis.T @ mat @ basis
        assert np.linalg.norm(mat @ basis - basis @ small) < 2e-12
        coefficients.append(small)
    p0, p1, p2, energy = coefficients
    def evolve(strength, steps):
        dt = (end-start)/steps
        state = unit(start).astype(complex)
        for j in range(0, steps, 256):
            indices = np.arange(j, min(j+256, steps))
            u = (start + (indices+0.5)*dt)[:, None, None]**-2
            vals, vecs = np.linalg.eigh(strength*(p0+u*(p1+u*p2))+energy)
            for spectrum, vectors in zip(vals, vecs):
                state = vectors @ (np.exp(-1j*dt*spectrum)*(vectors.T @ state))
        assert abs(np.vdot(state, state)-1) < 2e-10
        return state
    errors = []
    for strength in strengths:
        steps = 96*strength
        state = evolve(strength, steps)
        doubled = evolve(strength, 2*steps)
        assert np.linalg.norm(state-doubled) < 3e-6
        errors.append(np.linalg.norm(doubled-expected))
    assert errors[2] < errors[1] < errors[0]
    assert errors[2] < 0.001
    print('moving clock phase', phase, 'state errors', *errors)


if __name__ == '__main__':
    continuum_checks()
    gain_selection_check()
    inverse_selection_checks()
    finite_matrix_checks()
    moving_time_check()
