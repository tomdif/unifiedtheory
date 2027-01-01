"""Energy localization of the first Dirichlet mode of the pinned hyperbolic chain."""
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.sparse.linalg import LinearOperator, eigsh

from tensor_hyperbolic_endpoint_stiffness import one_site


def apply_local(matrix, state, site):
    contracted = np.tensordot(matrix, state, axes=(1, site))
    return np.moveaxis(contracted, 0, site)


def spectral_quadrature(apply, source, steps):
    """Lanczos measure of a source; full reorthogonalization for small spectra."""
    norm = np.linalg.norm(source)
    current = source / norm
    basis = []
    diagonal, off_diagonal = [], []
    for _ in range(min(steps, source.size)):
        basis.append(current)
        image = apply(current)
        alpha = np.dot(current, image)
        diagonal.append(alpha)
        image -= alpha * current
        if off_diagonal:
            image -= off_diagonal[-1] * basis[-2]
        for vector in basis:
            image -= np.dot(vector, image) * vector
        beta = np.linalg.norm(image)
        if len(basis) == min(steps, source.size) or beta < 1e-11:
            break
        off_diagonal.append(beta)
        current = image / beta
    energies, mix = eigh_tridiagonal(diagonal, off_diagonal)
    return energies, norm**2 * mix[0]**2


def chain_reading(bonds, retained, grid, inertia=1.3, length=1., extent=2.8):
    sites = bonds - 1
    spacing = length / bonds
    kinetic, spring = 1 / (2 * inertia * spacing), inertia / spacing
    energies, basis, coordinates, _ = one_site(kinetic, spring, grid, extent, retained)
    def project(value):
        return basis.T @ (value[:, None] * basis)
    height, axis_x, axis_y = map(project, coordinates)
    log_length = project(np.log(coordinates[0] + coordinates[1]))
    eye = np.eye(retained)

    # The single-site basis Hamiltonians each already contain one pin bond.
    local_terms = []
    for i in range(sites):
        pins = int(i == 0) + int(i == sites - 1)
        local_terms.append(np.diag(energies) + (pins - 1) * spring * (height - eye))
    shape = (retained,) * sites
    dimensions = retained**sites

    def apply(state):
        tensor = state.reshape(shape)
        result = -spring * (sites - 1) * tensor
        for i, onsite in enumerate(local_terms):
            result = result + apply_local(onsite, tensor, i)
        for i in range(sites - 1):
            for sign, matrix in [(1, height), (-1, axis_x), (-1, axis_y)]:
                result += sign * spring * apply_local(matrix, apply_local(matrix, tensor, i), i+1)
        return result.ravel()

    operator = LinearOperator((dimensions, dimensions), matvec=apply, dtype=float)
    start = np.random.default_rng(17).normal(size=dimensions)
    lowest, ground = eigsh(operator, k=1, which="SA", v0=start, tol=5e-12)
    ground = ground[:, 0]

    def excitation(state):
        return apply(state) - lowest[0] * state

    residual = np.linalg.norm(excitation(ground))
    assert residual < 1e-8 * max(1, abs(lowest[0]))
    weights = spacing * np.sqrt(2/length) * np.sin(np.pi*np.arange(1,bonds)/bonds)
    smeared = sum(w * apply_local(log_length, ground.reshape(shape), i).ravel()
                  for i, w in enumerate(weights))
    smeared -= np.dot(smeared, ground) * ground
    free_energy = 2*np.sin(np.pi/(2*bonds))/spacing
    first = kinetic * np.dot(weights, weights)
    direct_first = np.dot(smeared, excitation(smeared))
    def readings(steps):
        freq, mass = spectral_quadrature(excitation, smeared, steps)
        assert freq.min() > -1e-8
        x = freq/free_energy
        witness = free_energy*np.dot(mass, np.exp(-x)*np.expm1(-x)**2)/first
        band = (x >= .5) & (x <= 2.)
        fraction = np.dot(mass[band], freq[band])/first
        np.testing.assert_allclose(freq@mass, direct_first, rtol=1e-10)
        return witness, fraction
    witness, fraction = readings(48)
    previous, _ = readings(30)
    assert abs(previous - witness) < 5e-7
    print(f"{bonds:2d} {grid:3d} {retained:3d} {dimensions:7d} "
          f"{direct_first/first:.6f} {witness:.7f} {fraction:.6f}", flush=True)
    return direct_first/first, witness, fraction


def check_filters():
    y = np.geomspace(1e-8, 1e8, 2500)
    u, v = .5, 2.
    actual = (y-1)**2/((y+u)*(y+v))
    via_resolvent = 1 + ((1+u)**2/(y+u) - (1+v)**2/(y+v))/(v-u)
    np.testing.assert_allclose(actual, via_resolvent, atol=2e-15)
    x = np.sqrt(y)
    witness = np.exp(-x) * np.expm1(-x)**2 / x
    assert np.all(witness <= np.minimum(x, np.exp(-x)/x) + 1e-15)
    free = np.exp(-1.) * np.expm1(-1.)**2
    print(f"Free normalized three-time witness: {free:.7f}")


if __name__ == "__main__":
    check_filters()
    print(" N mesh dim   basis   f-sum     witness  band / exact f-sum", flush=True)
    settings = {
        2: [(31, 20), (45, 34)],
        3: [(31, 16), (41, 24)],
        4: [(37, 18), (43, 24)],
        5: [(39, 16), (41, 18)],
        6: [(29, 10), (33, 12)],
    }
    for bonds, grids in settings.items():
        for grid, retained in grids:
            first, witness, band = chain_reading(bonds, retained, grid)
            assert .7 < first < 1.15 and 0 < witness < .25 and 0 < band <= first+1e-9
