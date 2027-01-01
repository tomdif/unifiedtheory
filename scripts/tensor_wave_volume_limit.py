"""Checks for TENSOR_WAVE_VOLUME_LIMIT.md. Run directly with Python 3."""

import math

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp

from compact_tensor_constraint_audit import stencil_symbols
from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators, symbol_functions


def check_wave_symbols():
    symbols, _ = stencil_symbols()
    evaluate = symbol_functions(symbols)
    for momentum in [(1, 0, 0), (1, 2, 0), (1, -1, 2)]:
        target = 2 * math.pi * la.norm(momentum)
        errors = []
        for length in [16, 32, 64, 128, 256]:
            k = 2 * math.pi * np.array(momentum) / length
            _, _, constraints, gram = evaluate(k)
            kernel = la.null_space(constraints)
            assert kernel.shape == (6, 2)
            ell = 4 * np.sum(np.sin(k / 2) ** 2)
            expected = np.sort([0, 0, 2*ell, 2*ell, 4*ell, 2*ell**2])
            np.testing.assert_allclose(la.eigvalsh(gram), expected, atol=2e-14)
            # Evaluate the lattice stiffness separately in translation variables.
            stiffness = length**-4 + np.sum(abs(np.exp(1j*k) - 1)**2)
            squared = kernel.conj().T @ (stiffness * kernel)
            measured = length * np.sqrt(la.eigvalsh(squared))
            np.testing.assert_allclose(measured, length * math.sqrt(length**-4 + ell))
            errors.append(max(abs(measured - target)))
        assert all(3.8 < a/b < 4.1 for a, b in zip(errors[1:], errors[2:]))
        print(f"m={momentum}, two polarizations, L=256 phase error {errors[-1]:.3g}")


def check_number_localization():
    fast, wave, states = finite_parent(2, thin_carrier_constraint())
    number = np.array([sum(s) for s in states])
    differences = abs(number[:, None] - number[None, :])
    np.testing.assert_allclose(fast[differences != 0], 0.0, atol=1e-12)
    np.testing.assert_allclose(wave[~np.isin(differences, [0, 2])], 0.0, atol=1e-12)
    theta = np.pi/2 * np.clip((number - 1)/2, 0, 1)
    chi = np.cos(theta)
    zeta = np.sin(theta)
    blocks = [wave[np.ix_(number == n, number == n+2)] for n in range(3)]
    bound = 2 * max(la.norm(block, 2) for block in blocks) * (1-math.cos(np.pi/2))
    error = None
    for strength in [1, 64, 4096]:
        generator = strength*fast + wave
        localized = chi[:, None]*generator*chi + zeta[:, None]*generator*zeta
        defect = generator - localized
        if error is None:
            error = defect
            assert 1e-5 < la.norm(defect, 2) <= bound + 1e-12
        np.testing.assert_allclose(defect, error, atol=6e-11)
    print(f"Number localization checked in the full {len(states)}-state collective space")


def check_spin_probe():
    # First check the quadrature convention independently of the lattice.
    oscillator = np.diag(np.sqrt(np.arange(1, 48)), 1)
    quadratures, modes = la.eigh(oscillator + oscillator.T)
    strength = (modes[1] * modes[0]) @ np.sin(quadratures)
    np.testing.assert_allclose(strength, math.exp(-0.5), atol=1e-13)

    constraints = thin_carrier_constraint()
    capacity = 2
    fast, wave, states = finite_parent(capacity, constraints)
    other_states, lowering = finite_operators(12, 6, capacity, 2*capacity)
    assert states == other_states
    parity = (-1.)**np.array([sum(s) for s in states])
    generator = capacity**2*fast + wave
    np.testing.assert_allclose(parity[:, None]*generator*parity, generator)
    energies, vectors = la.eigh(generator)
    assert energies[1] - energies[0] > 1e-7
    # A real staggered wave along y, with the tensor in the xz direction.
    # The phase matched to the stencil is the relative sign of the two sites.
    profile = np.zeros(12)
    profile[[5, 11]] = [1/math.sqrt(2), -1/math.sqrt(2)]
    np.testing.assert_allclose(constraints @ profile, 0.0, atol=1e-14)
    a = sum(weight*op for weight, op in zip(profile, lowering) if weight)
    frequency = math.sqrt(0.4 + 4*0.2)
    quadratures, modes = la.eigh(math.sqrt(frequency)*(a + a.T).toarray())
    applied = modes @ (np.sin(quadratures)*(modes.T @ vectors[:, 0]))
    weights = abs(vectors.T @ applied)**2
    np.testing.assert_allclose(sum(weights), applied @ applied)
    np.testing.assert_allclose(weights[0], 0, atol=1e-14)
    assert 1e-4 < sum(weights) <= 1 + 1e-13
    # Identify the degenerate line carrying the largest total weight. The
    # capacity here is small and this is not a test of the asymptotic bound.
    distinct, indices = np.unique(np.round(energies-energies[0], 8), return_inverse=True)
    by_energy = np.bincount(indices, weights=weights)
    peak = np.argmax(by_energy)
    print(f"R=2 spin probe: strongest line {distinct[peak]:.5g}, weight {by_energy[peak]:.5g}")

    # The linear shear and the local Hamiltonian density are independent
    # measurements in the same exact ground state. Use both TT polarizations.
    ground = vectors[:, 0]
    q = [(op + op.T) / math.sqrt(2) for op in lowering]
    p_im = [(op - op.T) / math.sqrt(2) for op in lowering]
    plus = np.zeros(12)
    plus[[0, 2, 6, 8]] = [0.5, -0.5, -0.5, 0.5]
    shears = []
    for mode in (plus, profile):
        np.testing.assert_allclose(constraints @ mode, 0, atol=1e-14)
        shear = sum(f*op for f, op in zip(mode, q) if f)
        shears.append(shear @ ground)
    amplitudes = vectors.T @ np.column_stack(shears)
    norm_gram = amplitudes.T @ amplitudes
    np.testing.assert_allclose(norm_gram, np.eye(2)*norm_gram[0, 0], atol=2e-12)
    peak_mask = indices == peak
    peak_gram = amplitudes[peak_mask].T @ amplitudes[peak_mask]
    np.testing.assert_allclose(peak_gram, np.eye(2)*peak_gram[0, 0], atol=2e-12)
    assert peak_gram[0, 0] > 0
    print(f"R=2 linear shear: each polarization carries {peak_gram[0,0]/norm_gram[0,0]:.8f} "
          "of its norm squared at the strongest sine-probe frequency")

    # A staggered lapse weights the two local energies oppositely. The bonds
    # are split equally. Each pair of fast rows differs only by its sign here.
    np.testing.assert_allclose(constraints[::2], -constraints[1::2], atol=1e-14)
    local_energy = []
    for site in range(2):
        site_modes = range(6*site, 6*site+6)
        onsite = sum((0.4*(q[j] @ q[j]) - p_im[j] @ p_im[j])/2 for j in site_modes)
        count = np.array([sum(state[6*site:6*site+6]) for state in states])
        local_energy.append(onsite + sp.diags(0.4*(5*count/(2*capacity) + count**3/capacity**2)))
    density = (local_energy[0]-local_energy[1])/math.sqrt(2)
    # The stencil is the negative of the linear spatial scalar curvature.
    row = -(constraints[-2]-constraints[-1])/(2*math.sqrt(2))
    curvature = sum(coef*op for coef, op in zip(row, q) if coef)
    energy_vector = density @ ground
    curvature_vector = curvature @ ground
    joint = np.column_stack((curvature_vector - (ground @ curvature_vector)*ground,
                             energy_vector - (ground @ energy_vector)*ground))
    coordinates = vectors.T @ joint
    euclidean_time = 0.025
    gram = coordinates.T @ (np.exp(-euclidean_time*(energies-energies[0]))[:, None]*coordinates)
    assert min(np.diag(gram)) > 1e-8, gram
    assert abs(gram[0, 1]) < 1e-12*math.sqrt(gram[0, 0]*gram[1, 1])
    print(f"R=2 same-ground staggered curvature/energy Gram at t={euclidean_time}: "
          f"diagonals {gram[0,0]:.9g}, {gram[1,1]:.9g}; mixed {gram[0,1]:.3g}")
    susceptibility = 2*np.sum(amplitudes[1:, 0]**2/(energies[1:]-energies[0]))
    plus_shear = sum(f*op for f, op in zip(plus, q) if f).toarray()
    force = 0.001
    shifted = [la.eigvalsh(generator + sign*force*plus_shear, subset_by_index=[0, 0])[0]
               for sign in (1, -1)]
    energy_response = (2*energies[0]-sum(shifted))/force**2
    np.testing.assert_allclose(energy_response, susceptibility, rtol=5e-6)
    print(f"Static shear susceptibility {susceptibility:.8f}, "
          f"independent ground-energy derivative {energy_response:.8f}")
    check_local_plaquette_response(generator, energies, vectors, (q[0]-q[2])/math.sqrt(2))


def check_local_plaquette_response(generator, energies, vectors, shear):
    """Couple one oriented SU(2) plaquette to a local metric and read both fields."""
    spins = np.arange(3)/2
    electric = np.diag(spins*(spins+1))
    magnetic = np.eye(3) - (np.diag(np.ones(2), 1)+np.diag(np.ones(2), -1))/2
    levels, states = la.eigh(electric+magnetic)
    density = magnetic-electric/2
    matter = states.T @ (density @ states[:, 0])
    strain = vectors.T @ (shear @ vectors[:, 0])
    gaps = energies[1:, None]-energies[0]+levels[None, 1:]-levels[0]
    predicted = 2*np.sum((strain[1:, None]*matter[None, 1:])**2/gaps)
    assert predicted > 0

    spin_id = sp.eye(len(energies), format="csc")
    joint_spin = sp.kron(sp.csr_matrix(generator), sp.eye(3), format="csr")
    joint_seed = np.kron(vectors[:, 0], states[:, 0])

    def mixed_covariance(coupling):
        incident = (coupling*shear).tocsc()
        electric_weight = (spin_id+sp.linalg.expm(incident))/2
        magnetic_weight = sp.linalg.expm(-incident)
        joint = joint_spin+sp.kron(electric_weight, electric)+sp.kron(magnetic_weight, magnetic)
        eig, eigvec = sp.linalg.eigsh(joint, k=1, which="SA", v0=joint_seed, tol=1e-13)
        gs = eigvec[:, 0]
        assert la.norm(joint @ gs-eig[0]*gs) < 2e-10
        gs = gs.reshape(len(energies), 3)
        q_state, t_state = shear @ gs, gs @ density
        return np.vdot(q_state, t_state)-np.vdot(gs, q_state)*np.vdot(gs, t_state)

    slopes = []
    for coupling in (0.002, 0.001):
        high, low = mixed_covariance(coupling), mixed_covariance(-coupling)
        np.testing.assert_allclose(high, -low, atol=2e-12)
        slopes.append((high-low)/(2*coupling))
    extrapolated = (4*slopes[1]-slopes[0])/3
    np.testing.assert_allclose(extrapolated, predicted, rtol=1e-8)
    print(f"2352-state spin–Wilson mixed response: spectral sum {predicted:.10f}, "
          f"independent coupled ground states {extrapolated:.10f}")
    spectral_static = 2*np.sum(matter[1:]**2/(levels[1:]-levels[0]))
    seagull = states[:, 0] @ ((electric/2+magnetic) @ states[:, 0])
    print(f"One-plaquette curvature of the ordinary ground energy: {seagull-spectral_static:.10f}")
    # Rotate the ground state with exactly the same transition amplitudes.
    tangent = np.zeros((3, 3))
    tangent[1:, 0] = matter[1:]/(levels[1:]-levels[0])
    rotation = states @ (tangent-tangent.T) @ states.T
    flat = electric+magnetic
    first = rotation @ flat-flat @ rotation
    second = rotation @ first-first @ rotation
    np.testing.assert_allclose((states.T @ first @ states)[1:, 0], -matter[1:], atol=1e-13)
    np.testing.assert_allclose(states[:, 0] @ second @ states[:, 0], spectral_static, atol=1e-13)
    # A separate canonical oscillator with finite Fock cutoff checks the
    # nonlinear load identity before and after increasing this numerical cutoff.
    frequency = 0.8
    for cutoff in (20, 36):
        lowering = np.diag(np.sqrt(np.arange(1, cutoff)), 1)
        q = (lowering+lowering.T)/math.sqrt(2*frequency)
        oscillator = np.diag(frequency*(np.arange(cutoff)+0.5))
        unperturbed = np.kron(np.eye(cutoff), flat)
        for coupling in (0.7, 1.1):
            unitary = la.expm(coupling*np.kron(q, rotation))
            interacting = np.kron(oscillator, np.eye(3)) + unitary @ unperturbed @ unitary.T
            base = la.eigvalsh(interacting, subset_by_index=[0, 0])[0]
            assert abs(base-frequency/2-levels[0]) > 1e-3
            for load in (0.25, 0.5):
                loaded = interacting-load*np.kron(q, np.eye(3))
                energy = la.eigvalsh(loaded, subset_by_index=[0, 0])[0]
                assert abs(energy-base+load**2/(2*frequency**2)) < 2e-10
    print("Finite-coupling load law verified at two oscillator cutoffs, two couplings and two loads.")
    check_dynamical_soft_shear(flat, rotation)


def check_dynamical_soft_shear(flat, rotation):
    """Independent energy differences with the soft strain quantized."""
    soft_size, hard_size = 12, 18
    soft_frequency, stiffness, ell = 0.9, 1.2, 0.8
    hard_frequency = math.sqrt(stiffness)

    def coordinate(size, frequency):
        lowering = np.diag(np.sqrt(np.arange(1, size)), 1)
        return (lowering+lowering.T)/math.sqrt(2*frequency)

    t = coordinate(soft_size, soft_frequency)
    q = coordinate(hard_size, hard_frequency)
    soft = np.diag(soft_frequency*(np.arange(soft_size)+0.5))
    hard = np.diag(hard_frequency*(np.arange(hard_size)+0.5))
    unitary = la.expm(0.7*np.kron(q, rotation))
    hard_matter = np.kron(hard, np.eye(3)) + unitary @ np.kron(np.eye(hard_size), flat) @ unitary.T
    soft_load, hard_load = 0.3, 0.35
    q2 = np.kron(q @ q, np.eye(3))
    predictions = []
    for strength in (0.006, 0.003):
        bond = sp.kron(ell*(-strength*t + strength**2*(t @ t)), q2, format="csr")
        curvatures = []
        for b in (-soft_load, soft_load):
            loaded_soft = sp.kron(soft-b*soft_frequency**2*t, sp.eye(3*hard_size), format="csr")
            energies = []
            for j in (-hard_load, 0, hard_load):
                loaded_hard = hard_matter-j*np.kron(q, np.eye(3))
                joint = loaded_soft + sp.kron(sp.eye(soft_size), loaded_hard, format="csr") + bond
                start = np.zeros(joint.shape[0])
                start[0] = 1
                energies.append(sp.linalg.eigsh(joint, k=1, which="SA", v0=start,
                                                tol=1e-13, return_eigenvectors=False)[0])
            curvatures.append((energies[0]+energies[2]-2*energies[1])/hard_load**2)
        predictions.append((curvatures[1]-curvatures[0])/(2*soft_load*strength))
    response = (4*predictions[1]-predictions[0])/3
    vertex = stiffness**2*response
    np.testing.assert_allclose(vertex, -2*ell, rtol=2e-6)
    print(f"Quantized soft and hard strains with interacting matter: mixed energy derivative "
          f"gives vertex {vertex:.8f}; geometric value {-2*ell:.8f}")


def cutoff_matrices(capacity, cutoff, constraints):
    # Include one extra layer before squaring each field. Projecting a field
    # first would omit transitions that leave the cutoff and immediately return.
    states, annihilators = finite_operators(12, 6, capacity, cutoff+1)
    kept = [i for i, state in enumerate(states) if sum(state) <= cutoff]
    q = [((a + a.T)/math.sqrt(2))[:, kept] for a in annihilators]
    p = [((a - a.T)/math.sqrt(2))[:, kept] for a in annihilators]
    r, g = 0.4, 0.2
    wave = sum((r*(x.T @ x) + y.T @ y)/2 for x, y in zip(q, p))
    for flavor in range(6):
        edge = q[flavor] - q[6+flavor]
        wave += g * (edge.T @ edge)
    numbers = np.array([[sum(states[i][:6]), sum(states[i][6:])] for i in kept])
    if capacity is not None:
        guard = r * np.sum(5*numbers/(2*capacity) + numbers**3/capacity**2, axis=1)
        wave += sp.diags(guard)
    fast = sp.csr_matrix(wave.shape)
    for row in constraints:
        terms = [v*a[:, kept] for v, a in zip(row, annihilators) if v]
        if terms:
            channel = sum(terms)
            fast += channel.T @ channel
    return fast.toarray(), wave.toarray(), numbers


def check_spectral_comparison():
    constraints = thin_carrier_constraint()
    cutoff = 2
    fast0, wave0, numbers = cutoff_matrices(None, cutoff, constraints)
    eigen, vectors = la.eigh(fast0)
    physical = vectors[:, eigen < 1e-9]
    reference = physical.T @ wave0 @ physical
    reference_levels = la.eigvalsh(reference)
    errors = []
    for capacity in [2, 4, 8, 32]:
        fast, wave, spin_numbers = cutoff_matrices(capacity, cutoff, constraints)
        np.testing.assert_array_equal(spin_numbers, numbers)
        factor = np.ones(len(numbers))
        for index, counts in enumerate(numbers):
            for count in counts:
                factor[index] *= math.prod((1-j/capacity)**-0.5 for j in range(count))
        isometry, _ = la.polar(factor[:, None] * physical)
        np.testing.assert_allclose(fast @ isometry, 0, atol=2e-13)
        fast_eigen, fast_modes = la.eigh(fast)
        assert np.sum(fast_eigen < 1e-9) == len(reference_levels)
        gap = fast_eigen[len(reference_levels)] * capacity**2
        compressed = isometry.T @ wave @ isometry
        identification_error = la.norm(compressed-reference, 2)
        # Compare the spectrum of the full cutoff generator, including its
        # fast states, with the reference levels in the allowed energy window.
        generator = capacity**2*fast + wave
        all_levels, all_modes = la.eigh(generator)
        levels = all_levels[:len(reference_levels)]
        mixing_error = 2*la.norm(wave, 2)**2/gap
        low = reference_levels + identification_error < gap/2
        assert np.any(low)
        assert np.all(levels[low] <= reference_levels[low] + identification_error + 1e-9)
        assert np.all(levels[low] >= reference_levels[low] - identification_error - mixing_error - 1e-9)
        errors.append(max(abs(levels[low]-reference_levels[low])))
        # Check the fast correction against exact evolution on the same
        # finite cutoff, using ordinary canonical reference eigenvectors.
        positive = fast_eigen > 1e-9
        normal = fast_modes[:, positive]
        inverse = (normal / (capacity**2*fast_eigen[positive])) @ normal.T
        reference_energies, reference_modes = la.eigh(reference)
        for index in np.flatnonzero(low)[[0, -1]]:
            energy = reference_energies[index]
            bare = isometry @ reference_modes[:, index]
            correction = -inverse @ (wave @ bare)
            dressed = bare + correction
            expected = isometry @ (isometry.T @ (wave @ bare)) - energy*bare
            expected += wave @ correction - energy*correction
            residual = generator @ dressed - energy*dressed
            np.testing.assert_allclose(residual, expected, atol=2e-10)
            time = 2.0
            evolved = all_modes @ (np.exp(-1j*time*all_levels) * (all_modes.T @ dressed))
            assert la.norm(evolved - np.exp(-1j*time*energy)*dressed) <= time*la.norm(residual) + 1e-9
        print(f"R={capacity}: {sum(low)} cutoff levels, maximum error {errors[-1]:.4g}")
    assert errors[-1] < errors[1]/5


def check_powers():
    volume, mass_squared, cutoff, capacity = 3, -4, 8, 32
    wave_bound = volume + cutoff
    fast_gap = 2*capacity - 4
    assert mass_squared + cutoff > volume
    assert (volume-cutoff, volume+3*cutoff-capacity, 2*wave_bound-fast_gap) == (-5, -5, -38)
    assert volume + 4*(volume - mass_squared/2 - cutoff) == -9


if __name__ == "__main__":
    check_powers()
    check_wave_symbols()
    check_number_localization()
    check_spin_probe()
    check_spectral_comparison()
