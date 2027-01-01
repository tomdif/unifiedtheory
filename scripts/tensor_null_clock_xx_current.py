"""Check the chiral spatial primitive of the half-filled local XX chain.

The circumference is 2π, the Fermi velocity is one, and gamma is one.
An antiperiodic fermion ring with N divisible by four realizes the even
Jordan–Wigner sector of the periodic XX chain. The inverse spatial derivative
omits the zero mode. No bosonic commutation relations are used.
"""

from math import pi
from itertools import combinations

import numpy as np
from scipy.sparse import coo_matrix


def ring(size):
    assert size % 4 == 0
    spacing = 2 * pi / size
    momenta = spacing * (np.arange(size) - size // 2 + 0.5)
    return spacing, momenta, -np.cos(momenta) / spacing


def bond_vertex(momenta, transfer):
    """Fourier matrix element of half the sum of density and centered current."""
    return (1 + np.cos(transfer / 2) * np.sin(momenta + transfer / 2)) / 2


def check_site_fourier():
    size, mode = 32, 5
    spacing, momenta, _ = ring(size)
    sites = np.arange(size)
    phases = np.exp(1j * mode * spacing * sites)
    onsite = np.diag(phases / 2)
    for j in sites:
        following = (j + 1) % size
        twist = -1 if following == 0 else 1
        coefficient = twist * (phases[j] + phases[following]) / (8j)
        onsite[j, following] += coefficient
        onsite[following, j] -= coefficient
    fourier = np.exp(1j * np.outer(sites, momenta)) / np.sqrt(size)
    expected = np.zeros_like(onsite)
    expected[(sites + mode) % size, sites] = bond_vertex(momenta, mode * spacing)
    error = np.max(abs(fourier.conj().T @ onsite @ fourier - expected))
    assert error < 1e-13
    print(f"site/bond Fourier matrix error {error:.3g}")


def primitive(size, cutoff, time, position, chiral=True, lattice=False):
    spacing, momenta, energies = ring(size)
    assert 0 < cutoff <= size // 2
    if cutoff == size // 2:
        assert lattice and abs(position / spacing - round(position / spacing)) < 1e-10
    indices = np.arange(size)
    rows, columns, values = [], [], []
    # At full bandwidth the Nyquist site mode is self-conjugate and occurs once.
    first_mode = -cutoff + int(2 * cutoff == size)
    for mode in range(first_mode, cutoff + 1):
        if mode == 0:
            continue
        target = (indices + mode) % size
        vertex = bond_vertex(momenta, mode * spacing) if chiral else 1
        phase = (energies[target] - energies) * time - mode * position
        derivative = np.expm1(-1j * mode * spacing) / spacing if lattice else -1j * mode
        rows.extend(target)
        columns.extend(indices)
        values.extend(vertex * np.exp(1j * phase) / derivative)
    return coo_matrix((values, (rows, columns)), shape=(size, size)).tocsr()


def crossing_commutator(size, cutoff, time, distance, chiral=True, lattice=False):
    spacing = 2 * pi / size
    result = 0.0
    for mode in range(1, cutoff + 1):
        transfer = spacing * mode
        offset = spacing * ((mode - 1) / 2 - np.arange(mode))
        energy = (2 / spacing) * np.sin(transfer / 2) * np.cos(offset)
        right = (1 + np.cos(transfer / 2) * np.cos(offset)) / 2 if chiral else 1
        left = 1 - right if chiral else 1
        derivative = 2 * np.sin(transfer / 2) / spacing if lattice else mode
        result += np.sum(right**2 * np.sin(time * energy - mode * distance)
                         + left**2 * np.sin(time * energy + mode * distance)) / derivative**2
    return -2j * result


def determinant_fluctuation(commutator, occupied, reference):
    """Exact norm of (dΓ(K) − reference) acting on this Slater determinant."""
    block = commutator[~occupied][:, occupied]
    mean = np.sum(commutator.diagonal()[occupied])
    return np.sqrt(np.sum(abs(block.data)**2) + abs(mean - reference)**2)


def check_exact_commutator():
    time, distance = 0.39, 0.18
    cutoff = 5
    errors = []
    for size in (64, 128, 256):
        _, _, energies = ring(size)
        occupied = energies < 0
        first = primitive(size, cutoff, time, distance)
        second = primitive(size, cutoff, 0, 0)
        commutator = first @ second - second @ first
        exact = np.sum(commutator.diagonal()[occupied])
        crossing = crossing_commutator(size, cutoff, time, distance)
        assert abs(exact - crossing) < 1e-11
        particle_hole = occupied.copy()
        right_edge = 3 * size // 4
        particle_hole[[right_edge - 1, right_edge]] = [False, True]
        errors.append(determinant_fluctuation(commutator, particle_hole, exact))
        print(f"N={size:4}  crossing trace error {abs(exact-crossing):.3g}"
              f"  excited-state central error {errors[-1]:.6g}")
    assert errors[2] < errors[1] / 3 < errors[0] / 9

    physical_first = primitive(size, cutoff, time, distance, lattice=True)
    physical_second = primitive(size, cutoff, 0, 0, lattice=True)
    physical_commutator = physical_first @ physical_second - physical_second @ physical_first
    physical_trace = np.sum(physical_commutator.diagonal()[occupied])
    physical_crossing = crossing_commutator(size, cutoff, time, distance, lattice=True)
    assert abs(physical_trace - physical_crossing) < 1e-11
    print(f"forward-difference primitive trace error {abs(physical_trace-physical_crossing):.3g}")

    left = primitive(64, cutoff, 0, distance, chiral=False)
    right = primitive(64, cutoff, 0, 0, chiral=False)
    equal_time = left @ right - right @ left
    assert np.linalg.norm(equal_time.data) < 1e-12
    print(f"bare density equal-time spatial commutator norm {np.linalg.norm(equal_time.data):.3g}")


def check_diagonal_jump():
    distance = 0.33
    errors = []
    for cutoff in (64, 256, 1024):
        size = cutoff**2
        spacing = 2 * pi / size
        delta = 1 / np.sqrt(cutoff)
        modes = np.arange(1, cutoff + 1, dtype=float)
        values = []
        for side in (-1, 1):
            time = distance + side * delta
            actual = crossing_commutator(size, cutoff, time, distance)
            linear = -2j * np.sum(np.sin(modes * (time - distance)) / modes)
            bound = 2 * spacing**2 * (modes.sum() / 4 + abs(time) * (modes**2).sum() / 6)
            assert abs(actual - linear) < bound
            values.append(actual)
        jump = values[1] - values[0]
        errors.append(abs(jump + 2j * pi))
        print(f"M={cutoff:4}  signed diagonal jump {jump.imag:.8f}i"
              f"  target {-2*pi:.8f}i")
    assert errors[-1] < 0.20


def check_full_band_spatial_jump():
    nearest_fluctuations = []
    for size in (32, 64, 128):
        spacing, _, energies = ring(size)
        occupied = energies < 0
        second = primitive(size, size // 2, 0, 0, lattice=True)
        for site in (1, size // 4, size - 1):
            first = primitive(size, size // 2, 0, site * spacing, lattice=True)
            commutator = first @ second - second @ first
            exact = np.sum(commutator.diagonal()[occupied])
            saw = 1j * spacing * (pi - site * spacing) / (2 * np.sin(spacing / 2))
            assert abs(saw - exact) < 1e-10
            if site == 1:
                fluctuation = determinant_fluctuation(commutator, occupied, exact)
                nearest_fluctuations.append(fluctuation)
                print(f"N={size:4}  full-band nearest-neighbor spatial mean {exact.imag:.6f}i"
                      f"  vacuum fluctuation {fluctuation:.6g}")

    # The thermodynamic commutator has support on lattice sites −3 through 3.
    local_ports = []
    for center in range(1, 6):
        port = np.zeros((7, 7), dtype=complex)
        port[center, center] = 0.5
        for bond in (center - 1, center):
            port[bond, bond + 1] = 1 / (8j)
            port[bond + 1, bond] = -1 / (8j)
        local_ports.append(port)
    center = local_ports[2]
    jump = local_ports[0] + local_ports[1] - local_ports[3] - local_ports[4]
    local = 2 * pi**2 * (center @ jump - jump @ center)
    locations = np.arange(7)
    sea = 0.5 * np.sinc((locations[:, None] - locations[None, :]) / 2)
    variance = np.trace(sea @ local.conj().T @ (np.eye(7) - sea) @ local).real
    exact_variance = pi**2 * (105 * pi**2 - 832) / 1536
    assert abs(np.trace(sea @ local) - 1j * pi) < 1e-12
    assert abs(variance - exact_variance) < 1e-12
    assert abs(nearest_fluctuations[-1] - np.sqrt(variance)) < 0.04
    print(f"infinite-chain full-band nearest-neighbor fluctuation {np.sqrt(variance):.8f}")


def hann_transform(omega, duration):
    """Fourier transform of the normalized positive Hann window on [0,T]."""
    argument = omega * duration / (2 * pi)
    return (np.exp(1j * pi * argument)
            * (np.sinc(argument) + (np.sinc(argument - 1) + np.sinc(argument + 1)) / 2))


def smeared_square_residual(matrix, energies, duration):
    """Exact vacuum norm after removing the mean of a time-averaged dΓ(L)^2."""
    filled = energies < 0
    particle, hole = energies[~filled], energies[filled]
    creation = matrix[~filled][:, filled]
    particle_scattering = matrix[~filled][:, ~filled]
    hole_scattering = matrix[filled][:, filled]
    one_pair = particle_scattering @ creation - creation @ hole_scattering
    one_frequency = particle[:, None] - hole[None, :]
    residual = np.sum(abs(hann_transform(one_frequency, duration) * one_pair)**2)
    h, k = np.triu_indices(len(hole), 1)
    for p in range(len(particle) - 1):
        q = np.arange(p + 1, len(particle))[:, None]
        two_pairs = 2 * (creation[p, h] * creation[q, k] - creation[p, k] * creation[q, h])
        frequency = particle[p] + particle[q] - hole[h] - hole[k]
        residual += np.sum(abs(hann_transform(frequency, duration) * two_pairs)**2)
    return np.sqrt(residual)


def check_fock_residual():
    size = 8
    spacing, _, energies = ring(size)
    field = primitive(size, size // 2, 0, 0, lattice=True).toarray()
    flux = 1j * spacing * (energies[:, None] - energies[None, :]) * field
    determinants = list(combinations(range(size), size // 2))
    positions = {det: index for index, det in enumerate(determinants)}
    lifted = np.zeros((len(determinants), len(determinants)), dtype=complex)
    for column, det in enumerate(determinants):
        for slot, hole in enumerate(det):
            rest = det[:slot] + det[slot + 1:]
            for target in range(size):
                if target in rest:
                    continue
                row = positions[tuple(sorted((*rest, target)))]
                sign = (-1)**(slot + sum(index < target for index in rest))
                lifted[row, column] += sign * flux[target, hole]
    sea = positions[tuple(np.flatnonzero(energies < 0))]
    state_energies = np.array([sum(energies[list(det)]) for det in determinants])
    result = (lifted @ lifted[:, sea]) * hann_transform(state_energies - state_energies[sea], 1.3)
    result[sea] = 0
    wedge = smeared_square_residual(flux, energies, 1.3)
    assert abs(np.linalg.norm(result) - wedge) < 1e-12
    print(f"70-state Fock square residual error {abs(np.linalg.norm(result)-wedge):.3g}")


def check_full_band_time_derivative():
    # The time derivative is a four-site flux with its uniform spatial mean removed.
    flux = np.zeros((4, 4), dtype=complex)
    flux[1, 2], flux[2, 1] = 1 / (4j), -1 / (4j)
    flux[1, 1] = flux[2, 2] = 1 / 8
    for left in (0, 1):
        flux[left, left + 2] = flux[left + 2, left] = -1 / 16

    scaled_residuals = []
    for size in (16, 32, 64, 128):
        spacing, momenta, energies = ring(size)
        occupied = energies < 0
        # Choose a bond well away from the antiperiodic seam.
        site = size // 2
        positions = np.arange(site - 2, site + 2)
        basis = np.exp(1j * np.outer(positions, momenta)) / np.sqrt(size)
        flux_momentum = basis.conj().T @ flux @ basis
        mean_flux = np.diag(flux_momentum)
        average_symbol = (np.sin(momenta) + np.sin(momenta)**2) / (2 * size)
        assert np.max(abs(mean_flux - average_symbol)) < 1e-13
        assert abs(np.sum(mean_flux[occupied]) - 1 / 8) < 1e-12
        predicted = -2 * pi * (flux_momentum - np.diag(mean_flux))
        field = primitive(size, size // 2, 0, site * spacing, lattice=True).toarray()
        actual = 1j * spacing * (energies[:, None] - energies[None, :]) * field
        assert np.max(abs(actual - predicted)) < 1e-12
        variance = np.sum(abs(actual[~occupied][:, occupied])**2)
        one_bond = 1 / (size * np.sin(pi / size))
        three_bonds = -1 / (size * np.sin(3 * pi / size))
        exact = pi**2 * (11 + 36 * one_bond**2 - 4 * one_bond * three_bonds) / 64
        assert abs(variance - exact) < 1e-11
        print(f"N={size:4}  local flux matrix error {np.max(abs(actual-predicted)):.3g}"
              f"  vacuum <(aD)^2> {variance:.8f}")
        if size <= 64:
            residual = smeared_square_residual(actual, energies, duration=1.3)
            scaled_residuals.append(size * residual)
            print(f"        finite-time focusing fluctuation {residual:.8f}"
                  f"  scaled by N {size * residual:.8f}")

    limit = (112 + 33 * pi**2) / 192
    assert abs(variance - limit) < 0.001
    assert scaled_residuals[-1] < 2 * scaled_residuals[0]
    print(f"infinite-chain vacuum <(aD)^2> {limit:.8f}")


def check_pointwise_energy_density():
    """Compress the microscopic D(0)^2 using all intermediate Slater determinants."""
    previous = None
    for size in (32, 64, 128, 256):
        spacing, momenta, energies = ring(size)
        occupied = energies < 0
        sea = sum(1 << int(k) for k in np.flatnonzero(occupied))
        left, right = size // 4, 3 * size // 4
        # All edge-neutral continuum energy levels 0, 1, and 2, including a
        # two-edge excitation. The four level-two single pairs are asymmetric.
        left_pairs = [((), 0), ((left, left-1), 1), ((left+1, left-1), 2), ((left, left-2), 2)]
        right_pairs = [((), 0), ((right-1, right), 1), ((right-2, right), 2), ((right-1, right+1), 2)]
        labels = []
        for lpair, le in left_pairs:
            for rpair, re in right_pairs:
                if le + re <= 2:
                    labels.append(sea ^ sum(1 << k for k in lpair + rpair))
        index = {s: i for i, s in enumerate(labels)}
        field = primitive(size, size // 2, 0, 0, lattice=True).toarray()
        derivative = 1j * (energies[:, None] - energies[None, :]) * field
        right_branch = momenta > 0
        linear_energy = np.where(right_branch, momenta-pi/2, -momenta-pi/2) / spacing
        coefficient = np.where(right_branch, -7/6, -1/6)
        target = np.zeros((len(labels), len(labels)))
        bond_target = np.zeros_like(target, dtype=complex)
        rows, cols, data, intermediate = [], [], [], {}
        bits = [1 << k for k in range(size)]
        for col, state in enumerate(labels):
            filled = np.array([bool(state & b) for b in bits])
            target[col,col] = np.dot(filled.astype(int)-occupied, coefficient*linear_energy)
            bond_target[col,col] = target[col,col]
            prefix = np.concatenate(([0], np.cumsum(filled)))
            particles = np.flatnonzero(~filled)
            for h in np.flatnonzero(filled):
                between = prefix[np.maximum(h, particles)] - prefix[np.minimum(h, particles)+1]
                signs = 1 - 2*(between % 2)
                data.extend(signs*derivative[particles,h])
                cols.extend([col]*len(particles))
                for p, sign in zip(particles, signs):
                    out = state ^ bits[h] ^ bits[p]
                    rows.append(intermediate.setdefault(out, len(intermediate)))
                    if out in index and right_branch[p] == right_branch[h]:
                        row = index[out]
                        target[row,col] = sign*coefficient[h]*(linear_energy[p]+linear_energy[h])/2
                        bond_target[row,col] = target[row,col]*np.exp(.5j*(momenta[p]-momenta[h]))
        columns = coo_matrix((data,(rows,cols)), shape=(len(intermediate),len(labels))).tocsr()
        gram = (columns.conj().T @ columns).toarray()
        compressed = gram-gram[0,0]*np.eye(len(labels))
        error = np.linalg.norm(compressed-target, 2)
        bond_error = np.linalg.norm(compressed-bond_target, 2)
        doubles = [abs(compressed[i,j]) for i, s in enumerate(labels)
                   for j, t in enumerate(labels) if bin(s ^ t).count("1") == 4]
        double_max = max(doubles)
        assert np.isclose(np.max(abs(target-np.diag(target.diagonal()))), 7/6)
        if previous is not None:
            assert error < .65*previous[0]
            assert bond_error < .36*previous[1]
            assert 0 < double_max < .36*previous[2]
        previous = (error,bond_error,double_max)
        print(f"N={size:3}, pointwise eight-state operator error {error:.6g}, "
              f"bond-centered {bond_error:.6g}, largest two-replacement element {double_max:.6g}")


def check_neighbor_energy_flux():
    size = 32
    spacing, momenta, energies = ring(size)
    bonds = []
    for site in range(size):
        adjacent = (site + 1) % size
        twist = -1 if adjacent == 0 else 1
        bond = np.zeros((size, size))
        bond[site, adjacent] = bond[adjacent, site] = -twist/(2*spacing)
        bonds.append(bond)

    sites = np.arange(size)
    first = 1 + .4*np.sin(spacing*sites)
    second = .3*np.cos(2*spacing*sites)
    generators = [sum(weight*bond for weight,bond in zip(profile,bonds))
                  for profile in (first,second)]
    direct = 1j*(generators[0] @ generators[1] - generators[1] @ generators[0])
    local_flux = [1j*(bonds[j-1] @ bonds[j] - bonds[j] @ bonds[j-1]) for j in sites]
    bracket = sum((first[j-1]*second[j]-second[j-1]*first[j])*local_flux[j] for j in sites)
    np.testing.assert_allclose(direct,bracket,atol=1e-13)
    plane_waves = np.exp(1j*np.outer(sites,momenta))/np.sqrt(size)
    flux = spacing*(plane_waves.conj().T @ sum(local_flux) @ plane_waves)
    error = np.max(np.abs(flux - np.diag(energies*np.sin(momenta))))
    assert error < 1e-13
    print(f"Neighbor energy commutators give the conserved flux with matrix error {error:.2e}")


if __name__ == "__main__":
    check_neighbor_energy_flux()
    check_site_fourier()
    check_exact_commutator()
    check_diagonal_jump()
    check_full_band_spatial_jump()
    check_fock_residual()
    check_full_band_time_derivative()
    check_pointwise_energy_density()
