"""Exact thin-chain kernel counts and finite-volume one-graviton checks."""

from itertools import product
from math import comb, gcd, pi

import numpy as np
import sympy as sy
from scipy import sparse
from scipy.linalg import eigh

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions
from spin_block_wave_parent_audit import collective, occupations
from tensor_five_graviton import klt


def kernel_dimension(sites, capacity, source):
    # Dual monomials form a cyclic basis for the commuting spin creators.
    # Each array multiplies by one letter and returns -1 at its own site cap.
    local = occupations(6, capacity)
    index = {state: n for n, state in enumerate(local)}
    base = len(local)
    dimension = base**sites
    states = np.arange(dimension)
    shifts = {}
    for site in range(sites):
        stride = base**site
        digits = (states//stride) % base
        for letter in range(6):
            local_shift = np.full(base, -1)
            for n, state in enumerate(local):
                if sum(state) < capacity:
                    updated = list(state)
                    updated[letter] += 1
                    local_shift[n] = index[tuple(updated)]
            target = local_shift[digits]
            shifts[site, letter] = np.where(target >= 0, states+(target-digits)*stride, -1)

    def multiply(factors):
        result = states
        for site, letter in factors:
            result = np.where(result >= 0, shifts[site % sites, letter][result], -1)
        return result

    def normal(site, letter, sign):
        terms = [(sign, shifts[site, letter])]
        if letter == 0:
            for endpoints in source(site):
                terms.append((-sign, multiply([(x, 4) for x in endpoints])))
        return terms

    # Exact integer row reduction with primitive pivots. No rank tolerances.
    pivots = {}
    for letter in range(4):
        for site in range(sites-1):
            terms = normal(site, letter, 1) + normal(site+1, letter, -1)
            for targets in zip(*(indices for _, indices in terms)):
                row = {}
                for target, (sign, _) in zip(targets, terms):
                    if target >= 0:
                        row[target] = row.get(target, 0)+sign
                row = {j: c for j, c in row.items() if c}
                while row:
                    pivot = max(row)
                    if pivot not in pivots:
                        pivots[pivot] = row
                        break
                    prior = pivots[pivot]
                    a, b = prior[pivot], row[pivot]
                    row = {j: int(a)*row.get(j, 0)-int(b)*prior.get(j, 0)
                           for j in row.keys() | prior.keys()}
                    common = gcd(*row.values())
                    row = {j: c//common for j, c in row.items() if c}
    return dimension-len(pivots)


def check_kernel_counts():
    symbols, _ = stencil_symbols()
    evaluate = symbol_functions(symbols)
    for sites, capacity in ((2, 2), (3, 1), (4, 1), (5, 1)):
        tangent = np.eye(6)[:, [0, 5]]
        tangent[:, 0] = (np.eye(6)[0]-np.eye(6)[2])/np.sqrt(2)
        for mode in range(sites):
            _, _, rows, _ = evaluate([0, 2*pi*mode/sites, 0])
            assert np.linalg.matrix_rank(rows, tol=1e-11) == (4 if mode else 0)
            np.testing.assert_allclose(rows @ tangent, 0, atol=1e-12)
        free = sum(comb(j+3, 3)*comb(capacity-j+2, 2)**sites
                   for j in range(capacity+1))
        sources = {
            "free": lambda i: [],
            "site factor": lambda i: [(i, i+1), (i, i-1)],
            "two neighbors": lambda i: [(i-1, i+1)],
        }
        results = {name: kernel_dimension(sites, capacity, source)
                   for name, source in sources.items()}
        assert results["free"] == results["site factor"] == free
        assert results["two neighbors"] == (207 if sites == 5 else free)
        print(f"{sites} sites at capacity {capacity}: {results}", flush=True)


def dispersion(momentum, mass):
    return np.sqrt(mass**2 + (4*np.sin(momentum/2)**2).sum(axis=-1))


def chord_excess(p, q, mass):
    x, y = dispersion(p, mass), dispersion(q, mass)
    k = dispersion(p+q, mass)
    # Rationalized energy difference remains accurate for collinear momenta.
    u = -np.expm1(-1j*p)/x[..., None]
    v = np.expm1(1j*q)/y[..., None]
    distance = (abs(u-v)**2).sum(axis=-1)+(mass/x-mass/y)**2
    return (3*mass**2+x*y*distance)/(x+y+k)


def check_shell():
    rng = np.random.default_rng(137)
    for length in (5, 11, 28, 90):
        mass = length**-2
        momenta = 2*pi/length*rng.integers(-length//2, length//2+1, (2, 5000, 3))
        p, q = momenta
        excess = chord_excess(p, q, mass)
        direct = dispersion(p, mass)+dispersion(q, mass)-dispersion(p+q, mass)
        np.testing.assert_allclose(excess, direct, atol=4e-15, rtol=4e-14)
        assert np.min(excess) > mass**1.5/(128*3)
    for length in (8, 16, 32, 64):
        momenta = 2*pi*np.array(list(product(range(length), repeat=3)))/length
        k = np.array([4*pi/length, 0, 0])
        excess = chord_excess(momenta, k-momenta, length**-2)
        assert excess.min() > 1/(384*length**3)
        print(f"L={length}, lowest two-particle excess at mode (2,0,0) "
              f"times L^3: {length**3*excess.min():.8f}", flush=True)
    length = 4096
    collinear = np.array([2*pi/length, 0, 0])
    coefficient = chord_excess(collinear, collinear, length**-2)*length**3
    np.testing.assert_allclose(coefficient, (3+(2*pi)**4)/(8*pi), rtol=3e-7)


def check_even_readout():
    from scipy.linalg import eigh_tridiagonal
    lam = .7
    for length in (12, 28, 64):
        k = 2*pi*np.arange(length)/length
        v = np.array(np.meshgrid(*(3*[2*np.sin(k/2)]), indexing="ij"))
        norm_squared = (v**2).sum(axis=0)
        n_squared = v**2 / np.where(norm_squared > 0, norm_squared, 1)
        weight = 1-n_squared[0]-n_squared[2]+n_squared[0]*n_squared[2]
        omega = np.sqrt(length**-4+norm_squared)
        variance = np.mean(weight/omega+1-weight)/2
        p, total = omega[0, 1, 0], omega[0, 2, 0]
        volume = length**3
        leg = 1/np.sqrt(2*p*volume)
        # Treat the selected momentum oscillator exactly and contract the
        # independent remainder of the Gaussian. Projection selects two quanta.
        values, basis = eigh_tridiagonal(np.zeros(24), np.sqrt(np.arange(1, 24)))
        matrix_element = (basis[2]*basis[0]) @ np.cos(lam*leg*values)
        measured = 2*total*volume * np.exp(-lam**2*(variance-leg**2))*matrix_element**2
        expected = np.exp(-lam**2*variance)*lam**4*total/(4*volume*p**2)
        np.testing.assert_allclose(measured, expected, rtol=1e-8, atol=0)
        scaled = length**2*measured/(np.exp(-lam**2*variance)*lam**4)
        print(f"L={length}, normalized threshold weight times L^2 = {scaled:.9f}")
    np.testing.assert_allclose(scaled, 1/(4*pi), rtol=.002)


def check_five_wave_witness():
    raw = [(-6, 0, 0, -6), (-6, 0, 0, 6), (3, 3, 0, 0),
           (4, 0, 4, 0), (5, -3, -4, 0)]
    waves = np.array([[sy.Integer(c) for c in row] for row in raw], dtype=object)
    assert np.all(waves.sum(axis=0) == 0)
    spinors = []
    for e, x, y, z in waves:
        assert e**2 == x**2+y**2+z**2
        spinors.append((1, (x+sy.I*y)/(e+z)) if e+z else (0, 1))
    amplitude = sy.simplify(klt(waves, np.array(spinors, dtype=object), [-1, -1, 1, 1, 1]))
    assert amplitude == (1008+3456*sy.I)/5 and abs(amplitude) == 720
    print(f"Einstein tree with rational spinors: {amplitude}")


def check_wave_sources():
    # Real-space operators first. Evaluate on the oscillator vacuum and
    # oppositely traveling number states, including the squeezed quadratures.
    cutoff, k = 7, 2*pi/5
    oscillator = np.diag(np.sqrt(np.arange(1, cutoff)), 1)
    a = np.kron(oscillator, np.eye(cutoff))
    b = np.kron(np.eye(cutoff), oscillator)
    for omega in (.16, .73, 1., 1.27):
        u, v = (1/np.sqrt(omega)+np.sqrt(omega))/2, (1/np.sqrt(omega)-np.sqrt(omega))/2
        bplus, bminus = u*a+v*b.T, u*b+v*a.T
        letters = [(np.exp(1j*k*x)*bplus+np.exp(-1j*k*x)*bminus)/np.sqrt(5)
                   for x in range(5)]
        edge_mass = .01
        edge_stiffness = (omega**2-edge_mass)/(4*np.sin(k/2)**2)
        energy = np.zeros(a.shape, dtype=complex)
        current = np.zeros_like(energy)
        for x, letter in enumerate(letters):
            neighbor = letters[(x+1)%5]
            gradient = neighbor-letter
            holomorphic = edge_mass*(letter@letter) + edge_stiffness*(gradient@gradient)
            energy += holomorphic+holomorphic.conj().T
            current += .5j*(neighbor.conj().T@letter-letter.conj().T@neighbor)
        for nplus, nminus in ((1, 0), (0, 1), (2, 1)):
            idx = cutoff*nplus+nminus
            np.testing.assert_allclose(energy[idx, idx]-energy[0, 0],
                                       omega*(1-omega**2)*(nplus+nminus), atol=1e-13)
            np.testing.assert_allclose(current[idx, idx], np.sin(k)*(nplus-nminus), atol=1e-13)
            # Interior occupations are insensitive to the top oscillator state.
            basis = np.eye(a.shape[0])[:, idx]
            np.testing.assert_allclose(current@basis, current[idx, idx]*basis, atol=1e-13)
    print("spin-letter pair energy and directed current pass opposite-wave, unit-frequency and two-mode tests")


def check_elastic_source():
    size, local_cutoff = 7, 4
    p, q = 2*pi/size*np.array([[1, 2], [-2, 1]])
    coords = np.array(list(product(range(size), repeat=2)))
    mass, stiffness = .02, .15
    freq = np.sqrt(mass+stiffness*np.sum(4*np.sin(p/2)**2))
    osc = np.diag(np.sqrt(np.arange(1, local_cutoff)), 1)
    a, b = np.kron(osc, np.eye(local_cutoff)), np.kron(np.eye(local_cutoff), osc)
    def fields(x):
        annihilator = (np.exp(1j*x@p)*a+np.exp(1j*x@q)*b)/size
        coord = (annihilator+annihilator.conj().T)/np.sqrt(2*freq)
        momentum = (annihilator-annihilator.conj().T)*np.sqrt(freq/2)/1j
        return coord, momentum, (coord+1j*momentum)/np.sqrt(2)

    energy_element = 0j
    pair_element = 0j
    flux = np.zeros(2, dtype=complex)
    conservation_flux = np.zeros_like(flux)
    for x in coords:
        coord, momentum, letter = fields(x)
        energy = (momentum@momentum+mass*coord@coord)/2
        gradient_pairs = mass*(letter@letter)
        applied = mass*letter
        for i, step in enumerate(np.eye(2, dtype=int)):
            neighbor_coord, neighbor_momentum, neighbor = fields(x+step)
            diff, grad = neighbor-letter, neighbor_coord-coord
            energy += stiffness*(grad@grad)/2
            gradient_pairs += stiffness*(diff@diff)
            applied += stiffness*(2*letter-neighbor-fields(x-step)[2])
            link_phase = np.exp(1j*(x+step/2)@(q-p))
            oriented = .5j*(neighbor.conj().T@letter-letter.conj().T@neighbor)
            momenta = neighbor_momentum+momentum
            transported = -(momenta@grad+grad@momenta)/4
            flux[i] += link_phase*oriented[1, local_cutoff]
            conservation_flux[i] += link_phase*transported[1, local_cutoff]
        hol = (gradient_pairs+letter@applied)/2
        weight = np.exp(1j*x@(q-p))
        energy_element += weight*energy[1, local_cutoff]
        pair_element += weight*(hol+hol.conj().T)[1, local_cutoff]
    assert abs(energy_element) > .01 and abs(energy_element.imag) > .001
    np.testing.assert_allclose(pair_element, (1-freq**2)*energy_element, atol=1e-13)
    np.testing.assert_allclose(flux, conservation_flux, atol=1e-13)
    np.testing.assert_allclose(flux, np.sin((p+q)/2), atol=1e-13)
    np.testing.assert_allclose(2*np.sin((p-q)/2)@flux, 0, atol=1e-13)
    print(f"nonforward elastic pair source / energy = {(pair_element/energy_element).real:.9f}")


def check_three_site_current():
    length = 3
    states, coords, momenta, numbers = collective(1)
    base = len(states)
    identity = sparse.eye(base, format="csr")
    def embed(matrix, x):
        factors = [matrix if i == x else identity for i in range(length)]
        return sparse.kron(sparse.kron(factors[0], factors[1]), factors[2], format="csr")
    q = [[embed(letter, x) for letter in coords] for x in range(length)]
    p = [[embed(letter, x) for letter in momenta] for x in range(length)]
    lower = [[(q[x][a]+p[x][a])/np.sqrt(2) for a in range(6)] for x in range(length)]
    symbols, _ = stencil_symbols()
    evaluate = symbol_functions(symbols)
    generator = sparse.csr_matrix((base**length,)*2, dtype=complex)
    pair_energy = generator.copy()
    current = generator.copy()
    for index in range(length):
        k = 2*pi*index/length
        _, _, rows, _ = evaluate([0, k, 0])
        fourier = [sum(np.exp(-1j*k*x)*lower[x][a] for x in range(length))/np.sqrt(length)
                   for a in range(6)]
        for row in rows:
            constraint = sum(weight*letter for weight, letter in zip(row, fourier))
            generator += constraint.conj().T@constraint
    mass_term, stiffness = .4, .08
    for x in range(length):
        y = (x+1)%length
        generator += embed(sparse.diags(mass_term*(2.5*numbers+numbers**3)), x)
        for a in range(6):
            edge = q[y][a]-q[x][a]
            generator += (mass_term*(q[x][a]@q[x][a])-p[x][a]@p[x][a]
                          + stiffness*(edge@edge))/2
            left, right = lower[x][a], lower[y][a]
            diff = right-left
            hol = mass_term*(left@left)+stiffness*(diff@diff)
            pair_energy += hol+hol.conj().T
            current += .5j*(right.conj().T@left-left.conj().T@right)
    grid = np.arange(base**length).reshape((base,)*length)
    shift = np.eye(base**length)[grid.transpose(2, 0, 1).ravel()]
    parity = np.prod([(-1.)**n for n in np.meshgrid(numbers, numbers, numbers, indexing="ij")], axis=0).ravel()
    np.testing.assert_allclose(generator.toarray().imag, 0., atol=1e-13)
    values, vectors = eigh(generator.toarray().real)
    lowest = vectors[:, abs(values-values[0]) < 1e-10]
    seed = np.zeros(base**length)
    seed[0] = 1
    ground = lowest@(lowest.T@(sum(site[5] for site in q)@seed))
    ground /= np.linalg.norm(ground)
    assert lowest.shape[1] == 2 and np.linalg.norm(shift@ground-ground) < 3e-12
    assert np.linalg.norm(parity*ground+ground) < 3e-12
    k = 2*pi/length
    hard = sum(np.exp(1j*k*x)*q[x][5] for x in range(length))@ground
    translation = (np.eye(base**length)+np.exp(-1j*k)*shift+np.exp(-2j*k)*(shift@shift))/3
    projected = translation*(parity > 0)
    basis, singular, _ = np.linalg.svd(projected)
    basis = basis[:, singular > .5]
    levels, modes = eigh(basis.conj().T@(generator@basis))
    eig = basis@modes
    # Take the lowest eigenspace with nonzero overlap with the TT source.
    if np.linalg.norm(basis.conj().T@hard) < 1e-9:
        hard = hard.conj()
    overlaps = eig.conj().T@hard
    line = levels[np.flatnonzero(abs(overlaps) > 1e-8)[0]]
    mask = abs(levels-line) < 1e-9
    wave = eig[:, mask]@overlaps[mask]
    wave /= np.linalg.norm(wave)
    def read(operator, state):
        return np.vdot(state, operator@state).real
    signal = read(pair_energy, wave)-read(pair_energy, ground)
    flux = read(current, wave)
    assert abs(flux) > .01 and abs(signal) > .0001
    np.testing.assert_allclose(read(pair_energy, wave.conj())-read(pair_energy, ground), signal)
    np.testing.assert_allclose(read(current, wave.conj()), -flux)
    print(f"343-state stationary TT pair, energy readout {signal:.9f} in both directions, "
          f"oriented link readout {flux:+.9f} and {-flux:+.9f}")


if __name__ == "__main__":
    check_shell()
    check_kernel_counts()
    check_even_readout()
    check_five_wave_witness()
    check_wave_sources()
    check_elastic_source()
    check_three_site_current()
