"""Checks for the eight positive Wilson comparison actions."""

from itertools import product

import numpy as np
from scipy.integrate import trapezoid
from scipy.special import ive, logsumexp


def check_mask(size):
    cells = list(product(range(size), repeat=3))
    masks = [dict() for _ in range(8)]
    anchors = ((0, 0, 0), (0, 1, 0), (1, 0, 1))
    faces = ((0, 1), (1, 2), (2, 0))
    orientation_counts = np.zeros((8, 3), dtype=int)
    for x in cells:
        for orientation, ((i, j), anchor) in enumerate(zip(faces, anchors)):
            bits = [(u-v) % 2 for u, v in zip(x, anchor)]
            label = 4*bits[0]+2*bits[1]+bits[2]
            orientation_counts[label, orientation] += 1
            for axis, shift in ((i, None), (j, i), (i, j), (j, None)):
                origin = list(x)
                if shift is not None:
                    origin[shift] = (origin[shift]+1) % size
                key = tuple(origin), axis
                assert key not in masks[label]
                masks[label][key] = (x, orientation)
    assert np.all(orientation_counts == size**3//8)
    print(f"Spatial masks partition every face of the {size}^3 torus with disjoint edges per mask.")


def check_tile_average(size, side):
    assert size % side == 0
    coords = np.indices((size, size, size))
    for i, j in ((0, 1), (1, 2), (2, 0)):
        total = np.zeros((size, size, size), dtype=int)
        for offset in product(range(side), repeat=3):
            core = ((coords[i]-offset[i]) % side < side-1) & ((coords[j]-offset[j]) % side < side-1)
            total += core
        assert np.all(total == side*(side-1)**2)
    print(f"All translated tiles of side {side} give fraction {(1-1/side)**2:.5f} on every face.")


def singlet_ratio(beta, magnetic_scale):
    # Galerkin in the normalized SU(2) character basis. The magnetic
    # endpoint multiplier is applied on both sides of four edge convolutions.
    size = int(np.ceil(9*np.sqrt(beta*magnetic_scale))) + 15
    nodes = 4*size+1
    theta = np.pi*np.arange(1, nodes+1)/(nodes+1)
    levels = np.arange(size)
    sines = np.sin((levels[:, None]+1)*theta)
    magnetic = np.exp(-beta*magnetic_scale*(1-np.cos(theta))/2)
    multiplier = ((2/(nodes+1)) * sines * magnetic) @ sines.T
    kinetic = (ive(levels+1, beta)/ive(1, beta))**4
    values = np.linalg.eigvalsh((multiplier*kinetic) @ multiplier)
    return values[-2]/values[-1]


def check_square():
    for scale in (1, 8):
        limit = (np.sqrt(1+scale)-np.sqrt(scale))**4
        values = [singlet_ratio(b, scale) for b in (8, 32, 128)]
        assert abs(values[-1]-limit) < abs(values[0]-limit)
        np.testing.assert_allclose(values[-1], limit, rtol=0.02)
        print(f"Isotropic temporal square at magnetic scale {scale}: "
              f"ratios {np.round(values, 7)}, radial limit {limit:.7f}.")


def log_z(kernel, n):
    values = np.linalg.eigvalsh(kernel)
    return logsumexp(n*np.log(values[values > 1e-14]))


def check_geometric_mean():
    block = np.kron(np.eye(2), np.ones((3, 3))/3)
    e, a, d = 0.001, 0.9, 0.1
    kernel = (1-e)*block + e*np.ones((6, 6))/6
    r = np.sqrt((1+2*a*d)/3)
    plus = np.array([1, a, d, r, r, r])
    minus = np.array([1, d, a, r, r, r])
    middle = np.sqrt(plus*minus)
    def transfer(m):
        return m[:, None]*kernel*m[None, :]

    base, mask = transfer(middle), transfer(plus)
    np.testing.assert_allclose(np.sqrt(mask*transfer(minus)), base)
    vals = np.linalg.eigvalsh(base)
    np.testing.assert_allclose(vals[-2:], [r*r*(1-e), r*r])

    def curvature(K, n):
        return log_z(K, n) + log_z(K, 3*n) - 2*log_z(K, 2*n)

    n = round(1/e)
    costs = [log_z(mask, k*n)-log_z(base, k*n) for k in (1, 2, 3)]
    assert min(costs) > 0
    np.testing.assert_allclose(curvature(base, n)-curvature(mask, n),
                               2*costs[1]-costs[0]-costs[2], atol=2e-12)
    assert curvature(base, n) > 0.1 and abs(curvature(mask, n)) < 1e-11

    # Check (6) directly for a short path by enumerating its closed
    # loop law. Endpoint amplitudes contribute M^2 once per time site.
    paths = np.array(list(product(range(6), repeat=4)))
    logweights = np.sum(np.log(base[paths, np.roll(paths, -1, axis=1)]), axis=1)
    contrast = np.sum(np.log(plus[paths]**2 / middle[paths]**2), axis=1)
    svals = np.linspace(0, 1, 1201)
    integrand = []
    for s in svals:
        weights = logweights + s*contrast
        prob = np.exp(weights-logsumexp(weights))
        variance = np.dot(prob, (contrast-np.dot(prob, contrast))**2)
        integrand.append((1-s)*variance)
    np.testing.assert_allclose(trapezoid(integrand, svals), log_z(mask, 4)-log_z(base, 4),
                               atol=2e-7)
    print("Positive-density overlap and its variance integral match; two fast kernels have a slow mean.")


def thermal_curve(freq):
    u = np.exp(-freq)
    return np.log1p(u/(1+u+u*u))


def scalar_curvature(size, s):
    kx = 2*np.pi*np.arange(-size//4, size//4)/size
    k = 2*np.pi*np.fft.fftfreq(size)
    transverse = 4*(np.sin(k[:, None]/2)**2+np.sin(k[None, :]/2)**2)
    root = np.sqrt(np.cos(kx)**2+s*s*np.sin(kx)**2)
    # Rationalized acoustic stiffness avoids subtracting neighboring values.
    acoustic = 2*(1-s*s)*np.sin(kx)**2/(1+root)
    optical = 2*(1+root)
    low = np.sqrt(acoustic[:, None, None] + transverse)
    high = np.sqrt(optical[:, None, None] + transverse)
    return thermal_curve(size*low[low > 0]).sum() + thermal_curve(size*high).sum()


def continuum_curvature(s):
    z = np.arange(-10, 11)
    lengths = np.sqrt((1-s*s)*z[:, None, None]**2+z[None, :, None]**2+z[None, None, :]**2)
    return thermal_curve(2*np.pi*lengths[lengths > 0]).sum()


def check_acoustic_mode():
    ref = continuum_curvature(0.6)-continuum_curvature(0.0)
    assert ref > 0
    errors = []
    for size in (16, 32, 64):
        observed = scalar_curvature(size, 0.6)-scalar_curvature(size, 0.0)
        errors.append(abs(observed-ref))
    assert errors[2] < errors[1] < errors[0]
    np.testing.assert_allclose(observed, ref, rtol=0.012)
    print(f"Staggered massless spring changes the matched three-cover curvature by {ref:.8f} in the limit.")


def check_slab_expansion():
    # A noncommuting three-site transfer with two overlapping weak
    # faces. All slab operators here are evaluated exactly up to roundoff.
    perron = []
    steps = []
    for angle, ratio in [(0.4, 0.28), (0.65, 0.41), (0.77, 0.35)]:
        v = np.array([np.cos(angle), np.sin(angle)])
        p = np.outer(v, v)
        perron.append(p)
        steps.append(p + ratio*(np.eye(2)-p))
    eye = np.eye(2)
    d01 = np.diag(np.exp(0.06*np.array([0.3, -0.9, 0.2, 1.0])))
    d12 = np.diag(np.exp(0.06*np.array([-0.8, 0.5, 0.7, 0.1])))
    power = np.linalg.matrix_power
    base = np.kron(np.kron(steps[0], steps[1]), steps[2])
    only_a = base @ np.kron(d01, eye)
    only_b = base @ np.kron(eye, d12)
    both = only_a @ np.kron(eye, d12)
    supports = {"a": {0, 1}, "b": {1, 2}, "0": {0}, "1": {1}, "2": {2}}

    def slab(ell):
        options = {}
        rest = [power(step, ell)-p for step, p in zip(steps, perron)]
        for bits in product((0, 1), repeat=3):
            keys, factors = [], []
            for i, flag in enumerate(bits):
                if flag:
                    keys.append(str(i))
                factors.append(rest[i] if flag else perron[i])
            options[frozenset(keys)] = np.kron(np.kron(factors[0], factors[1]), factors[2])
        for name, pair, op, spare in [("a", (0, 1), d01, 2), ("b", (1, 2), d12, 0)]:
            twosite = np.kron(steps[pair[0]], steps[pair[1]])
            marked = power(twosite @ op, ell)-power(twosite, ell)
            for extras, mat in [((), perron[spare]), ((str(spare),), rest[spare])]:
                key = frozenset((name, *extras))
                options[key] = np.kron(marked, mat) if spare == 2 else np.kron(mat, marked)
        options[frozenset(("a", "b"))] = (power(both, ell)-power(only_a, ell) -
                                            power(only_b, ell)+power(base, ell))
        np.testing.assert_allclose(sum(options.values()), power(both, ell), atol=2e-15)
        return options

    tables = [slab(length) for length in (2, 3, 2)]

    def weight(configuration):
        result = np.eye(8)
        for table, labels in zip(tables, configuration):
            result = result @ table[labels]
        return np.trace(result)

    summed = sum(weight(c) for c in product(*(table.keys() for table in tables)))
    np.testing.assert_allclose(summed, np.trace(power(both, 7)), atol=1e-13)
    tables += [slab(4), slab(3)]

    def adjacent(left, right):
        dist = (left[0]-right[0]) % len(tables)
        return dist in (0, 1, len(tables)-1) and bool(supports[left[1]] & supports[right[1]])

    rng = np.random.default_rng(73)
    nontrivial = 0
    for _ in range(350):
        config = [list(table)[rng.integers(len(table))] for table in tables]
        unseen = {(j, kind) for j, labels in enumerate(config) for kind in labels}
        factors = []
        while unseen:
            seed = unseen.pop()
            stack, component = [seed], {seed}
            while stack:
                current = stack.pop()
                neighbors = {label for label in unseen if adjacent(current, label)}
                unseen -= neighbors
                component.update(neighbors)
                stack.extend(neighbors)
            isolated = [frozenset(kind for time, kind in component if time == j)
                        for j in range(len(tables))]
            factors.append(weight(isolated))
        nontrivial += len(factors) > 1
        np.testing.assert_allclose(weight(config), np.prod(factors), atol=1e-16, rtol=1e-6)
    assert nontrivial > 15
    print("Overlapping face insertions reconstruct the finite trace and factor on disconnected label sets.")


def open_tile_covariances(side, kappa):
    """One-color magnetic covariance at the middle of the open Maxwell tile."""
    edges = {}
    for point in product(range(side), repeat=3):
        for axis in range(3):
            if point[axis]+1 < side:
                edges[point, axis] = len(edges)
    rows = []
    middle = (side//2, side//2, side//2)
    for point in product(range(side), repeat=3):
        for i, j in ((0, 1), (1, 2), (2, 0)):
            if max(point[i], point[j])+1 >= side:
                continue
            if point == middle and i == 0:
                target = len(rows)
            pi, pj = list(point), list(point)
            pi[i] += 1
            pj[j] += 1
            row = np.zeros(len(edges))
            row[edges[point, i]], row[edges[tuple(pi), j]] = 1, 1
            row[edges[tuple(pj), i]], row[edges[point, j]] = -1, -1
            rows.append(row)
    curl = np.stack(rows)
    values, axes = np.linalg.eigh(curl@curl.T)
    mask = values > 1e-10
    stiffness = kappa*values[mask]
    frequency = 2*np.arcsinh(np.sqrt(stiffness)/2)
    weights = axes[target, mask]**2 * values[mask]/np.sqrt(stiffness*(stiffness+4))
    return np.array([np.dot(weights, np.exp(-t*frequency)) for t in (0, 1)])


def check_open_tiles():
    size = 72
    d = 4*np.sin(np.pi*(np.arange(size)+0.5)/size)**2
    xy = d[:, None, None]+d[None, :, None]
    stiffness = xy+d[None, None, :]
    frequency = 2*np.arcsinh(np.sqrt(stiffness)/2)
    multiplier = xy/np.sqrt(stiffness*(stiffness+4))
    infinite = np.array([np.mean(multiplier*np.exp(-t*frequency)) for t in (0, 1)])
    np.testing.assert_allclose(infinite[0], 0.5, atol=2e-6)
    # This choice uses the actual bulk compensation of the tilted comparison.
    errors = [abs(open_tile_covariances(r, (r/(r-1))**2)-infinite) for r in (3, 4, 6)]
    assert np.all(errors[2] < errors[1]) and np.all(errors[1] < errors[0])
    print("Open-tile magnetic covariances move toward the infinite-lattice Maxwell values at two time lags.")


if __name__ == "__main__":
    for torus_size in (4, 6, 8):
        check_mask(torus_size)
    for torus_size, tile_size in [(4, 2), (6, 3), (8, 4)]:
        check_tile_average(torus_size, tile_size)
    check_square()
    check_geometric_mean()
    check_acoustic_mode()
    check_slab_expansion()
    check_open_tiles()
