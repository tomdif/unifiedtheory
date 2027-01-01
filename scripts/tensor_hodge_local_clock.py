"""Local canonical clock insertion in a full Hodge oscillator and filled-band vacuum."""
from itertools import combinations

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh
from scipy.special import xlogy

MASS_SIGNS = np.array([-1, 3, -3, 1])
FORMS = [part for p in range(4) for part in combinations(range(3), p)]
DEG = np.array([len(p) for p in FORMS])
GRADE_WEIGHT = np.array([-3, 1, 0, 0])[DEG]


def wedge(i):
    w = np.zeros((8, 8))
    for j, part in enumerate(FORMS):
        if i in part:
            continue
        result = tuple(sorted((i, *part)))
        w[FORMS.index(result), j] = (-1)**result.index(i)
    return w


WEDGE = np.array([wedge(i) for i in range(3)])


def finite_clock():
    # A circle of three sites crossed with two one-cell circles. A smooth
    # metric depending on x supplies arbitrary nonuniform grade norms.
    sites = 3
    phase = 2 * np.pi * np.arange(sites) / sites
    dx = np.roll(np.eye(sites), -1, axis=0) - np.eye(sites)
    d = np.kron(WEDGE[0], dx)
    log_lengths = np.array([.07 * np.cos(phase), .21 * np.sin(phase), -.09 * np.cos(phase)])
    densities = np.concatenate([np.exp(log_lengths.sum(axis=0) -
                                       2 * sum((log_lengths[j] for j in part), start=0)) for part in FORMS])
    d = np.sqrt(densities[:, None] / densities[None, :]) * d
    D = d + d.T
    gamma = np.diag(np.repeat((-1)**DEG, sites))
    degree = np.repeat(DEG, sites)
    f = np.tile(.2 + np.sin(phase), 8)
    frames = [np.flatnonzero(degree == p) for p in range(4)]
    expected = 0.
    def energy(amplitude):
        n = 1 + amplitude * f
        square = np.sqrt(n)
        total = 0.
        for j, sign in enumerate(MASS_SIGNS, 1):
            h = D + np.sqrt(j) * gamma
            Q = h @ h
            filled = max(0, -sign, 3 * sign)
            # The filled h and -h blocks give minus the trace norm.
            total -= filled * np.abs(eigvalsh(square[:, None] * h * square)).sum()
            for p, index in enumerate(frames):
                copies = filled + sign * [-3, 1, 0, 0][p]
                # Frequencies squared of kinetic N and stiffness sqrt(N)Qsqrt(N).
                block = Q[np.ix_(index, index)]
                total += copies * np.sqrt(eigvalsh(n[index, None] * block * n[index])).sum()
        return total

    for j, sign in enumerate(MASS_SIGNS, 1):
        for p, index in enumerate(frames[:2]):
            delta = (D @ D)[np.ix_(index, index)]
            lam, vec = np.linalg.eigh(delta)
            expected += sign * [-3, 1][p] * np.sum((vec**2 @ np.sqrt(lam + j)) * f[index])
    hstep = 1e-3
    d1 = (energy(hstep) - energy(-hstep)) / (2 * hstep)
    d2 = (energy(hstep/2) - energy(-hstep/2)) / hstep
    result = (4 * d2 - d1) / 3
    np.testing.assert_allclose(result, expected, atol=5e-9)
    print(f"True finite vacuum local rate derivative {result:+.11g}, trace {expected:+.11g}")


def response_matrix(axis):
    # Bilinear Fourier symbol of the grade difference of the first Hodge variation.
    weights = np.array([.5 - (axis in part) for part in FORMS])
    scale = np.diag(weights)
    dual = WEDGE.transpose(0, 2, 1)
    zero = np.zeros_like(WEDGE)
    dp = np.concatenate([scale @ WEDGE, -scale @ dual, -WEDGE @ scale, dual @ scale])
    at_k = np.concatenate([WEDGE, dual, zero, zero])
    at_shift = np.concatenate([zero, zero, WEDGE, dual])
    return (np.einsum('u,iuv,jvu->ij', GRADE_WEIGHT, at_shift, dp)
            + np.einsum('u,juv,ivu->ij', GRADE_WEIGHT, dp, at_k))


def grid_response(size, mass):
    """Differentiate at flat q with log-length perturbation cos(x) on each axis."""
    spacing = 2 * np.pi / size
    phase = np.exp(2j * np.pi * np.arange(size) / size)
    matrices = [response_matrix(i) for i in (0, 1)]
    results = np.zeros(2)
    # Keep the working memory quadratic in the spatial grid size.
    for i in range(size):
        x, y, z = np.broadcast_arrays(phase[i], phase[:, None], phase[None, :])
        s = (np.stack([x, y, z], axis=-1) - 1) / spacing
        ss = s.copy()
        ss[..., 0] = (phase[(i + 1) % size] - 1) / spacing
        lam = (np.abs(s)**2).sum(axis=-1)
        lamp = (np.abs(ss)**2).sum(axis=-1)
        divided = sum(sign / (np.sqrt(lam + j * mass**2) + np.sqrt(lamp + j * mass**2))
                      for j, sign in enumerate(MASS_SIGNS, 1))
        vec = np.concatenate([s, s.conj(), ss, ss.conj()], axis=-1)
        for k, matrix in enumerate(matrices):
            # Sparsity after taking the form trace makes large grids inexpensive.
            coeff = np.zeros(lam.shape, dtype=complex)
            for a, b in zip(*np.nonzero(matrix)):
                coeff += vec[..., a] * matrix[a, b] * vec[..., b]
            results[k] += np.sum(divided * coeff.real)
    return results / (2 * (2 * np.pi)**3)


def continuum_response(mass):
    # On a 2π torus use the exact winding correction by summing the scalar heat
    # bridge for Fourier momentum +1 along x; use Poisson at short times.
    def bridge(t, v):
        shift = v * (1 - v)
        if t < 1.:
            winding = np.arange(1, 5)
            factors = 2 * np.exp(-np.pi**2 * winding**2 / t)
            return ((1 + factors.sum())**2 *
                    (1 + factors @ np.cos(2*np.pi*winding*v)) *
                    np.exp(-t * shift) / (4 * np.pi * t)**1.5)
        mode = np.arange(-10, 11)
        return (np.exp(-t * mode**2).sum()**2 * np.exp(-t * (mode + v)**2).sum()
                * np.exp(-t * shift) / (2*np.pi)**3)
    def integrand(t):
        weight = np.exp(-mass**2*t) * (-np.expm1(-mass**2*t))**3
        return -weight * quad(lambda v: bridge(t, v), 0, 1, epsabs=3e-12)[0] / np.sqrt(4*np.pi*t)
    return quad(integrand, 0, np.inf, epsabs=8e-11)[0]


def main():
    finite_clock()
    m = 1.3
    target = continuum_response(m)
    flat_space = quad(lambda v: np.dot(MASS_SIGNS, xlogy(np.arange(1, 5)*m*m+v*(1-v),
                                                         np.arange(1, 5)*m*m+v*(1-v))), 0, 1)[0] / (16*np.pi**2)
    print(f"Torus transverse prediction {target:+.10g}; infinite-space prediction {flat_space:+.10g}")
    values = []
    for n in (12, 24, 48, 72):
        value = grid_response(n, m)
        values.append(value)
        print(f"N={n}: longitudinal {value[0]:+.9g}, transverse {value[1]:+.9g}")
    assert abs(values[-1][0]) < 1e-9
    assert abs(values[-1][1] - target) < abs(values[0][1] - target) / 4
    assert abs(values[-1][1] - target) < .015 * abs(target)


if __name__ == "__main__":
    main()
