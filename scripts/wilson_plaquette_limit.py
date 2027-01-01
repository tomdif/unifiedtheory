"""Finite checks of the Gaussian reference and the signed-layer identities."""
from itertools import combinations, product
import json
import numpy as np

if not __debug__:
    raise RuntimeError('Enable assertions to check the identities.')

axes = (0, 1, 2, 3)
planes = list(combinations(axes, 2))
tol = 2e-10


def projected_energy(n):
    """Obtain the curl projection by Fourier transformation on a periodic cube."""
    grid = np.indices((n,)*4)
    v = n**4
    derivatives = np.expm1((2j*np.pi/n)*grid)
    curl = np.zeros((n,)*4+(6, 4), dtype=complex)
    for a, (i, j) in enumerate(planes):
        curl[..., a, i] = -derivatives[j]
        curl[..., a, j] = derivatives[i]
    lam = np.sum(abs(derivatives)**2, axis=0)
    lam[(0,)*4] = 1
    proj = (curl @ curl.conj().swapaxes(-1, -2))/lam[..., None, None]
    assert np.max(abs(proj@proj-proj)) < tol
    assert abs(np.trace(proj, axis1=-2, axis2=-1).sum()-3*(v-1)) < tol
    kernel = np.fft.ifftn(proj, axes=axes)
    assert np.max(abs(kernel.imag)) < tol
    energy = 1.5*kernel.real**2
    modes = np.fft.fftn(energy, axes=axes)
    assert np.max(abs(modes-modes.conj().swapaxes(-1, -2))) < tol
    vals = np.linalg.eigvalsh(modes)
    assert vals.min() >= 3/64-tol and vals.max() <= 3/4+tol
    zero = modes[(0,)*4]
    assert np.max(abs(zero.sum(axis=-1)-.75*(1-1/v))) < tol
    assert abs(zero.sum()-4.5*(1-1/v)) < tol
    # Check the even-layer normalization including the checkerboard character.
    total = 0
    for i, j in combinations(axes, 2):
        for k in set(axes)-{i, j}:
            d = np.zeros(6)
            d[planes.index(tuple(sorted((i, k))))] = 1
            d[planes.index(tuple(sorted((j, k))))] = -1
            # Work with each species separately to keep both Fourier phases.
            factors = np.stack([d[a]*np.prod([1+derivatives[t]/2
                                              for t in set(axes)-set(f)], axis=0)
                                for a, f in enumerate(planes)], axis=-1)
            alias = tuple(n//2 if t in (i, j) else 0 for t in axes)
            assert np.max(abs(factors[alias])) < tol
            spectral = np.einsum('...i,...ij,...j->...', factors.conj(), modes, factors)
            corr = np.fft.ifftn(spectral)
            h = np.array([corr[(grid[i]+grid[j]) % n == 2*l].sum() for l in range(n//2)])
            assert abs(h.sum()-(d@zero@d)/2) < tol
            total += 1
    return v, total


def packing():
    # Incidence rank and Dirichlet forest count by exact modular elimination.
    checks = 0
    for side in (2, 3, 4):
        sites = list(product(range(side+1), repeat=4))
        def step(x, axis):
            return tuple(t+(i == axis) for i, t in enumerate(x))
        interior = [(x, i) for x in sites for i in axes
                    if x[i] < side and all(0 < x[j] < side for j in axes if j != i)]
        cols = {e: k for k, e in enumerate(interior)}
        pivots = {}
        for x, (i, j) in product(sites, planes):
            if max(x[i], x[j]) >= side:
                continue
            faces = [((x, i), 1), ((step(x, i), j), 1),
                     ((step(x, j), i), -1), ((x, j), -1)]
            row = {cols[e]: v % 101 for e, v in faces if e in cols}
            while row:
                k = min(row)
                z = row[k]
                if k not in pivots:
                    pivots[k] = {a: (v*pow(z, -1, 101)) % 101 for a, v in row.items()}
                    break
                for a, v in pivots[k].items():
                    row[a] = (row.get(a, 0)-z*v) % 101
                    if not row[a]:
                        del row[a]
        assert len(interior) == 4*side*(side-1)**3
        assert len(pivots) == (3*side+1)*(side-1)**3
        checks += len(pivots)
    return checks


if __name__ == '__main__':
    tests = [projected_energy(n) for n in (4, 6, 8)]
    print(json.dumps(dict(fourier_matrices=sum(x[0] for x in tests),
                          diagonal_layer_tests=sum(x[1] for x in tests),
                          dirichlet_pivots=packing()), sort_keys=True, indent=2))
