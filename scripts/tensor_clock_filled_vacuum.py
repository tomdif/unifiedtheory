"""Tilted Weyl CAR, its polar transport, and the filled-sea lapse variance."""

import numpy as np
from scipy.linalg import eigh


PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


class WeylLattice:
    """Odd periodic spatial mesh, with the two-component nearest-neighbor symbol."""

    def __init__(self, side):
        self.side = side
        self.sites = np.array(list(np.ndindex((side,) * 3)))
        self.volume = len(self.sites)
        self.momenta = 2 * np.pi * self.sites / side
        self.waves = np.exp(1j * self.sites @ self.momenta.T) / np.sqrt(self.volume)
        self.vector = np.sin(self.momenta)
        self.energy = np.linalg.norm(self.vector, axis=1)
        self.symbol = np.einsum("ki,ist->kst", self.vector, PAULI)
        self.hamiltonian = self.assemble(self.symbol[None, :, :, :])

    def assemble(self, symbol):
        # The symbol can depend on the sampling site as well as momentum.
        matrix = np.empty((self.volume, 2, self.volume, 2), dtype=complex)
        for left in range(2):
            for right in range(2):
                matrix[:, left, :, right] = (
                    self.waves * symbol[..., left, right]) @ self.waves.conj().T
        return matrix.reshape(2 * self.volume, 2 * self.volume)

    def sample(self, readings):
        t = np.asarray(readings)[:, None]
        angle = t * self.energy
        sine_over_energy = t * np.sinc(angle / np.pi)
        symbol = (np.cos(angle)[..., None, None] * np.eye(2)
                  - 1j * sine_over_energy[..., None, None] * self.symbol)
        return self.assemble(symbol)

    def polar(self, readings):
        sampled = self.sample(readings)
        gram = sampled @ sampled.conj().T
        spectrum, vectors = eigh(gram)
        assert spectrum[0] > 0
        inverse_root = (vectors / np.sqrt(spectrum)) @ vectors.conj().T
        return inverse_root @ sampled, gram, spectrum


def check_transport(lattice):
    k = 2 * np.pi / lattice.side
    sites = lattice.sites
    shape = np.cos(k * sites[:, 0]) + .3 * np.sin(k * sites[:, 1])
    readings = .4 * shape
    unitary, gram, spectrum = lattice.polar(readings)
    flat = lattice.sample(np.full(lattice.volume, .17))
    shifted, shifted_gram, _ = lattice.polar(readings + .17)
    blocks = gram.reshape(lattice.volume, 2, lattice.volume, 2)
    diagonal = blocks[np.arange(lattice.volume), :, np.arange(lattice.volume), :]
    defects = [
        np.linalg.norm(unitary @ unitary.conj().T - np.eye(len(unitary)), 2),
        np.max(abs(diagonal - np.eye(2))),
        np.linalg.norm(shifted - unitary @ flat, 2),
        np.linalg.norm(gram - shifted_gram, 2),
    ]
    assert max(defects) < 2e-11
    assert spectrum[0] < .8 and spectrum[-1] > 1.2

    lapse = np.diag(np.repeat(shape, 2))
    target = (lapse @ lattice.hamiltonian + lattice.hamiltonian @ lapse) / 2
    errors = []
    for step in [2e-3, 1e-3]:
        plus = lattice.polar(step * shape)[0]
        minus = lattice.polar(-step * shape)[0]
        generator = 1j * (plus - minus) / (2 * step)
        errors.append(np.linalg.norm(generator - target, 2))
    assert errors[1] < errors[0] / 3.8 and errors[1] < 3e-6
    print(f"graph CAR range [{spectrum[0]:.6f}, {spectrum[-1]:.6f}], "
          f"transport defects ≤ {max(defects):.3g}, lapse derivative error {errors[1]:.3g}")

    # A uniform exponential Schur row bound for graph Lipschitz constant .01.
    slope, eta, additional_weight = .01, np.log(100), .03
    decay = eta - slope * np.sinh(eta)
    ratio = np.exp(-(decay - additional_weight) / np.sqrt(3))
    row_bound = ((1 + ratio) / (1 - ratio))**3 - 1
    assert row_bound < .8
    small = slope * shape / (k * np.sqrt(1 + .3**2))
    small_gram = lattice.polar(small)[1] - np.eye(len(gram))
    small_blocks = small_gram.reshape(lattice.volume, 2, lattice.volume, 2).transpose(0, 2, 1, 3)
    distances = abs(sites[:, None, :] - sites[None, :, :])
    distances = np.linalg.norm(np.minimum(distances, lattice.side - distances), axis=-1)
    norms = np.linalg.svd(small_blocks, compute_uv=False)[..., 0]
    measured = np.max(np.sum(np.exp(additional_weight * distances) * norms, axis=1))
    assert 0 < measured < row_bound
    print(f"weighted CAR row defect {measured:.6f}, analytic bound {row_bound:.6f}")


def check_finite_sea(lattice):
    # Compare a dense particle-hole block with exact band overlaps on the same mesh.
    lapse = np.cos(2 * np.pi * lattice.sites[:, 2] / lattice.side)
    n_matrix = np.diag(np.repeat(lapse, 2))
    energy = lattice.hamiltonian
    source = (n_matrix @ energy + energy @ n_matrix) / 2
    values, vectors = eigh(energy)
    block = vectors[:, values > 1e-9].conj().T @ source @ vectors[:, values < -1e-9]
    filled_variance = np.linalg.norm(block, "fro")**2
    predicted = 0.
    for shift in [-1, 1]:
        neighbors = lattice.sites.copy()
        neighbors[:, 2] = (neighbors[:, 2] + shift) % lattice.side
        indices = np.ravel_multi_index(neighbors.T, (lattice.side,) * 3)
        keep = (lattice.energy > 1e-9) & (lattice.energy[indices] > 1e-9)
        indices = indices[keep]
        normal = lattice.vector[keep] / lattice.energy[keep, None]
        final_normal = lattice.vector[indices] / lattice.energy[indices, None]
        overlap = np.sum((normal - final_normal)**2, axis=1) / 4
        predicted += np.sum((lattice.energy[indices] - lattice.energy[keep])**2 * overlap / 16)
    assert filled_variance > .01 and abs(predicted - filled_variance) < 1e-11
    print(f"real cosine strict-band particle–hole variance {filled_variance:.9f}, "
          f"matrix/formula error {abs(predicted - filled_variance):.3g}")


def variance_at_cutoff(cutoff, spacing):
    # Volume (2π)^3, one q=e_z transfer, one cone, |incoming k| ≤ cutoff.
    axis = np.arange(-cutoff, cutoff + 1, dtype=float)
    x, y = np.meshgrid(axis, axis, indexing="ij")
    transverse_k2 = x*x + y*y

    def symbol(k):
        return np.sin(spacing*k) / spacing if spacing else k

    transverse_d2 = symbol(x)**2 + symbol(y)**2
    total = 0.
    for z in axis:
        dz, dz1 = symbol(z), symbol(z + 1)
        e = np.sqrt(transverse_d2 + dz*dz)
        e1 = np.sqrt(transverse_d2 + dz1*dz1)
        keep = (transverse_k2 + z*z <= cutoff**2) & (e > 1e-12) & (e1 > 1e-12)
        e, e1 = e[keep], e1[keep]
        overlap = (transverse_d2[keep] * (1/e - 1/e1)**2 + (dz/e - dz1/e1)**2) / 4
        total += np.sum((e1 - e)**2 * overlap / 4)
    return total


def check_refinement():
    cutoffs = [24, 48, 96]
    predictions = []
    for cutoff in cutoffs:
        side = int(np.ceil(4 * np.pi * cutoff**1.5))
        spacing = 2*np.pi / side
        predictions.append([variance_at_cutoff(cutoff, 0.),
                            variance_at_cutoff(cutoff, spacing)])
    shell_slopes = np.diff(predictions, axis=0) / np.diff(cutoffs)[:, None]
    coefficient = np.pi / 30
    assert np.max(abs(shell_slopes[-1] / coefficient - 1)) < .006
    assert np.all(np.array(predictions[-1]) > .10 * cutoffs[-1])
    print(f"single-transfer continuum and native slopes on shell 48…96 "
          f"{shell_slopes[-1,0]:.8f}, {shell_slopes[-1,1]:.8f}, exact {coefficient:.8f}")


def check_graph_sea(lattice):
    mesh_phase = 2*np.pi*lattice.sites/lattice.side
    times = .32*np.sin(mesh_phase[:, 0]) + .23*np.cos(mesh_phase[:, 2])
    sampled = lattice.sample(times)
    gram = sampled @ sampled.conj().T
    values, vectors = eigh(gram)
    inverse_root = (vectors / np.sqrt(values)) @ vectors.conj().T
    # This kernel is measured by an additional common clock advance.
    step = 1e-4
    derivative = (lattice.sample(times + step) - lattice.sample(times - step)) / (2*step)
    measured_energy = 1j * inverse_root @ derivative @ sampled.conj().T @ inverse_root
    hermitian_error = np.linalg.norm(measured_energy - measured_energy.conj().T, 2)
    flat_values, flat_modes = eigh(lattice.hamiltonian)
    sea = flat_modes[:, flat_values < -1e-8]
    measured_sea = inverse_root @ sampled @ sea
    occupied = measured_sea @ measured_sea.conj().T
    energy, modes = eigh((measured_energy + measured_energy.conj().T)/2)
    reconstructed = modes[:, energy < -1e-8]
    projector_error = np.linalg.norm(occupied - reconstructed @ reconstructed.conj().T, 2)
    assert max(hermitian_error, projector_error) < 2e-10

    # Use a contour inside the gap between strict negative modes and the zero doublet.
    flat_projector = sea @ sea.conj().T
    physical_gap = min(flat_values[flat_values > 1e-8])
    h = lattice.hamiltonian
    clock = np.diag(np.repeat(times, 2))
    drift = -.5j*(clock @ (h@h) - (h@h) @ clock)
    lapse = (clock @ h + h @ clock)/2
    target = -1j*(lapse @ flat_projector - flat_projector @ lapse)
    errors = []
    for tau in [-.001, .001]:
        vals, vecs = eigh(h + tau*drift)
        neg = vecs[:, vals < -physical_gap/2]
        errors.append(neg @ neg.conj().T)
    derivative_error = np.linalg.norm((errors[1]-errors[0])/.002 - target, 2)
    assert derivative_error < 1e-7 and np.linalg.norm(target, 2) > .01
    print(f"occupied Gram vs measured energy sign {projector_error:.3g}, "
          f"native two-step drift projector derivative error {derivative_error:.3g}")


def check_continuum_graph_selector():
    side = 30
    x = 2*np.pi*np.indices((side,)*3)/side
    amplitudes = np.array([.26,.17,.12])[:, None, None, None]
    t = np.sum(amplitudes * np.sin(x), axis=0)
    tilt = np.moveaxis(amplitudes * np.cos(x), 0, -1)
    b = np.eye(2) - np.einsum("...i,ist->...st", tilt, PAULI)
    values, modes = np.linalg.eigh(b)

    def apply_root(power, field):
        back = np.einsum("...ij,...i->...j", modes.conj(), field)
        return np.einsum("...ij,...j->...i", modes, values**power * back)

    freq = np.fft.fftfreq(side, 1/side)
    k = np.stack(np.meshgrid(freq, freq, freq, indexing="ij"), axis=-1)
    symbol = np.einsum("...i,ist->...st", k, PAULI)
    momentum = np.array([2,1,-1])
    energies, spinors = eigh(np.einsum("i,ist->st", momentum, PAULI))
    residuals = []
    for j, energy in enumerate(energies):
        phase = np.einsum("i,i...->...", momentum, x) - energy*t
        data = apply_root(.5, np.exp(1j*phase)[..., None] * spinors[:, j])
        ft = np.fft.fftn(apply_root(-.5, data), axes=(0,1,2))
        dpsi = np.fft.ifftn(np.einsum("...ij,...j->...i", symbol, ft), axes=(0,1,2))
        residuals.append(np.linalg.norm(apply_root(-.5, dpsi) - energy*data)/np.linalg.norm(data))
    assert max(residuals) < 1e-11
    print(f"curved continuum graph eigenmode residual, both helicity bands {max(residuals):.3g}")


def check_extrinsic_symbol():
    # Centered transfer p'=p+e_z. Use full 2x2 projector derivatives (both blocks).
    shells = []
    for base in [12, 24, 48]:
        cutoff = 2*base
        axis = np.arange(-cutoff, cutoff+1, dtype=float)
        x,y = np.meshgrid(axis, axis, indexing="ij")
        square = x*x+y*y
        raw = corrected = wrong_sign = 0.
        for z in axis:
            central = np.sqrt(square+(z+.5)**2)
            select = (central >= base) & (central < cutoff)
            transverse, central = square[select], central[select]
            first = np.sqrt(transverse + z*z)
            last = np.sqrt(transverse + (z+1)**2)
            overlap = (transverse*(1/first-1/last)**2 + (z/first-(z+1)/last)**2)/4
            scalar = (last-first)*overlap/2
            vector = (1/first - 1/last)/4
            predicted = (z+.5)/(4*central**3)
            raw += np.sum(2*(scalar**2 + transverse*vector**2))
            corrected += np.sum(2*(scalar**2 + transverse*(vector-predicted)**2))
            wrong_sign += np.sum(2*(scalar**2 + transverse*(vector+predicted)**2))
        shells.append([raw, corrected, wrong_sign])
    shells = np.array(shells)
    assert np.all((shells[1:, 1]/shells[:-1, 1] > .47)
                  & (shells[1:, 1]/shells[:-1, 1] < .53))
    assert np.all(shells[:, 2]/shells[:, 0] > 3.98)
    print("centered projector shell squared residual before/after curvature correction:",
          *(f"{raw:.5g}/{fixed:.5g}" for raw, fixed, _ in shells))


if __name__ == "__main__":
    mesh = WeylLattice(5)
    check_transport(mesh)
    check_finite_sea(mesh)
    check_refinement()
    check_graph_sea(mesh)
    check_continuum_graph_selector()
    check_extrinsic_symbol()
