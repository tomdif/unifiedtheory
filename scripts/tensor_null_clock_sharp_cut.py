"""Normal-mode and two-particle checks for a sharp Wick-ordered null clock."""

from math import ceil, pi, sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.special import jv, yv


# u=t^2/2, for an original affine-parameter interval .1 <= t <= 1.
A, B = .005, .5
LENGTH = B - A


def radial_combination(order, k, u):
    return jv(0, k*A)*yv(order, k*u) - yv(0, k*A)*jv(order, k*u)


def find_frequencies(count):
    step = pi/(14*LENGTH)
    trial = np.arange(1e-7, (count+2)*pi/LENGTH, step)
    det = radial_combination(0, trial, B)
    changes = np.flatnonzero(det[1:]*det[:-1] < 0)[:count]
    if changes.size != count:
        raise ValueError("Insufficient Dirichlet root brackets")
    return np.array([brentq(lambda k: radial_combination(0, k, B), trial[i], trial[i+1])
                     for i in changes])


def quadrature(end, k_max):
    # The squared wave carries maximum angular frequency near 4*k_max.
    pieces = max(28, ceil((end-A)*k_max/2))
    grid = np.linspace(A, end, pieces+1)
    w_nodes, w_weights = np.polynomial.legendre.leggauss(16)
    du = np.diff(grid)[:, None]
    return ((grid[:-1, None] + du*(w_nodes+1)/2).ravel(),
            (du*w_weights/2).ravel())


def mode_values(k, u):
    k = k[:, None]
    u = np.atleast_1d(u)[None, :]
    # ∫u Z_0(ku)^2du = u²(Z_0²+Z_1²)/2; each endpoint is a zero of Z_0.
    norm = np.sqrt((B**2*radial_combination(1, k, B)**2
                   - A**2*radial_combination(1, k, A)**2)/2)
    eigenfunction = np.sqrt(u)*radial_combination(0, k, u)/norm
    spatial = -np.sqrt(u)*k*radial_combination(1, k, u)/norm
    phase = np.exp(-1j*k*(u-A))
    canonical = 1/np.sqrt(2*k)  # hbar=kappa=1 throughout the checks.
    x = canonical*phase*eigenfunction
    shear = canonical*phase*(spatial-1j*k*eigenfunction)
    return x, shear, eigenfunction, spatial


def verify_canonical_modes(k):
    small = k[:8]
    u, weight = quadrature(B, small[-1])
    x, shear, _, _ = mode_values(small, u)
    omega = (shear.conj()*weight) @ x.T - (x.conj()*weight) @ shear.T
    np.testing.assert_allclose(omega, 1j*np.eye(small.size), atol=2e-10)
    np.testing.assert_allclose((shear*weight) @ shear.T/4, 0, atol=3e-9)
    np.testing.assert_allclose((shear.conj()*weight) @ shear.T/2,
                               np.diag(small/2), atol=3e-9)
    w = A+LENGTH/3
    u, weight = quadrature(w, small[-1])
    _, shear, _, _ = mode_values(small, u)
    _, _, y, dy_minus_vy = mode_values(small, w)
    primitive = (y*dy_minus_vy).ravel()*np.exp(-2j*small*(w-A))/(8*small)
    np.testing.assert_allclose(np.sum(shear**2*weight, axis=1)/4, primitive, atol=2e-9)
    print("First four frequencies k/(2 kappa):", np.round(small[:4]/2, 7))
    print("Canonical symplectic Gram matrix, endpoint and partial-cut primitive verified")


def band_trial(k, first, fraction):
    # The band comprises true continuum modes n=first,...,2*first−1.
    block = k[first-1:2*first-1]
    end = A+fraction*LENGTH
    u, weight = quadrature(end, block[-1])
    _, shear, _, _ = mode_values(block, u)
    summed = np.sum(shear, axis=0)/sqrt(block.size)
    number = np.sum(abs(summed)**2*weight)/2
    pair = np.sum(summed**2*weight)/4
    # Lower eigenvalue of the two-state vacuum and (a_f†)^2|0>/sqrt(2)
    # compression, in rationalized form.
    energy = -2*abs(pair)**2/(number+sqrt(number**2+2*abs(pair)**2))
    assert energy < 0 and abs(pair) <= number/2 + 1e-12
    return energy


def check_exponential_moments(k):
    """Wick square first three moments from independent Fock and Gram matrices."""
    u, weight = quadrature(A+.37*LENGTH, k[1])
    _, shear, _, _ = mode_values(k[:2], u)
    number = (shear.conj()*weight) @ shear.T/2
    pair = (shear*weight) @ shear.T/4
    # A two-mode cutoff at occupation four suffices for these vacuum moments.
    a = np.diag(np.sqrt(np.arange(1, 5)), 1)
    ops = (np.kron(a, np.eye(5)), np.kron(np.eye(5), a))
    vacuum = np.eye(25)[0]
    w = np.zeros((25, 25), dtype=complex)
    for i, ai in enumerate(ops):
        for j, aj in enumerate(ops):
            aa = ai @ aj
            w += number[i, j]*(ai.T @ aj) + pair[i, j]*aa + pair[i, j].conj()*aa.T
    two = w @ vacuum
    variance = 2*np.sum(abs(pair)**2)
    third = 4*np.trace(pair.T @ number @ pair.conj()).real
    np.testing.assert_allclose([vacuum @ two, two.conj() @ two, two.conj() @ w @ two],
                               [0, variance, third], atol=1e-12)
    assert third > 0 and np.linalg.eigvalsh(number)[0] > 0
    # For illustration only: matrix exponentiation in this occupation cutoff.
    eig, vec = np.linalg.eigh(w)
    for lam in (.1, .5, 1.):
        assert abs(vec[0])**2 @ np.exp(lam*eig) >= 1 + lam**2*variance/2


def check_phase_noise_allowance(k):
    """Minimum endpoint allowance implied by the vacuum/two-particle block."""
    x, weights = np.polynomial.legendre.leggauss(48)
    x, weights = (3+x)/2, weights/2
    integral = weights @ (np.sqrt(x[:, None]*x)/(x[:, None]+x)) @ weights
    pair_limit = integral/(8*LENGTH)
    energy_limit = 3*pi/(4*LENGTH)
    slope = 8*pair_limit**2/(np.hypot(energy_limit, np.sqrt(8)*pair_limit)+energy_limit)
    needs = []
    for count in (8, 16, 32, 64, 128):
        band = k[count-1:2*count-1]
        u, weights = quadrature(A+.5*LENGTH, band[-1])
        _, shear, _, _ = mode_values(band, u)
        packet = shear.sum(axis=0)/sqrt(count)
        pair = abs(weights @ packet**2)/4
        energy = band.mean()/2
        noise = 8*pair**2/(np.hypot(energy, np.sqrt(8)*pair)+energy)
        needs.append(noise)
        # Achieve the matrix bound in this compression with a rank-one
        # positive contraction, then check both form inequalities directly.
        end = np.diag([noise, noise+2*energy])
        partial = end/2
        partial[0, 1] = partial[1, 0] = np.sqrt(2)*pair
        for matrix in (partial, end-partial):
            assert abs(np.linalg.eigvalsh(matrix)[0]) < 1e-11
    assert all(y > x for x, y in zip(needs, needs[1:]))
    assert abs(needs[-1]/128/slope-1) < .025
    print("Endpoint noise needed for classical phase response, bands 8–128:",
          np.round(needs, 6), f"limiting cost per mode {slope:.7f}")


def check_joint_phase_noise(k):
    """Window lower bound and positive vacuum/pair construction at finite cutoff."""
    local_nodes, local_weights = np.polynomial.legendre.leggauss(16)
    for size in (4, 8, 16, 32):
        modes = k[:size]
        u, weights = quadrature(B, modes[-1])
        _, f, _, _ = mode_values(modes, u)
        i, j = np.triu_indices(size)
        # Rows act on orthonormal two-particle coefficients for i <= j.
        factor = np.where(i == j, 1/(2*np.sqrt(2)), .5)
        rows = (factor[:, None]*f[i]*f[j]).T
        np.testing.assert_allclose(weights @ rows, 0, atol=4e-10)
        pair_gram = rows.conj().T @ (rows*weights[:, None])
        largest = np.linalg.eigvalsh(pair_gram)[-1]
        upper = np.sqrt(LENGTH*largest)
        p = upper/LENGTH
        if size <= 8:
            eye = np.eye(pair_gram.shape[0])
            end_pair = np.diag((modes[i]+modes[j])/2) + upper*eye
            filler = (end_pair - pair_gram/p)/LENGTH
            assert np.linalg.eigvalsh(filler)[0] >= -1e-9
            # Integrate the full vacuum-to-pair block including the filler.
            vacuum = np.full((len(weights), 1), np.sqrt(p))
            vectors = np.column_stack((vacuum, rows/np.sqrt(p)))
            block = vectors.conj().T @ (weights[:, None]*vectors)
            block[1:, 1:] += LENGTH*filler
            target = np.zeros_like(block)
            target[0, 0], target[1:, 1:] = upper, end_pair
            np.testing.assert_allclose(block, target, atol=2e-9)
            # A non-real packet tests the phase conventions at each sample.
            packet = np.exp(.72j*np.arange(size))/np.sqrt(size)
            two = np.where(i == j, 1., np.sqrt(2))*packet[i]*packet[j]
            np.testing.assert_allclose((rows @ two)/np.sqrt(2),
                                       (packet @ f)**2/4, atol=4e-12)
            np.testing.assert_allclose((f.conj()*weights) @ f.T/2,
                                       np.diag(modes/2), atol=3e-9)
        count = size//2
        indices = np.arange(count, 2*count)
        band = k[indices-1]
        half_width = LENGTH/(64*count)
        centers = A+(np.arange(count)+.5)*LENGTH/count
        points = centers[:, None]+half_width*local_nodes
        _, f_windows, _, _ = mode_values(band, points.ravel())
        f_windows = f_windows.reshape(count, count, len(local_nodes))
        phases = np.exp(2j*np.pi*indices[:, None]*(centers-A)/LENGTH)
        packets = np.sum(phases[:, :, None]*f_windows, axis=0)/np.sqrt(count)
        pair_integrals = half_width*(packets**2 @ local_weights)/4
        cost_square = 2*np.sum(abs(pair_integrals)**2)
        energy = band.mean()/2
        lower = cost_square/(np.hypot(energy, np.sqrt(cost_square))+energy)
        assert 0 < lower < upper
        common_sum = (i+j+2 == 3*count) & (i < j) & (i+1 >= count)
        state = common_sum/np.sqrt(np.count_nonzero(common_sum))
        density_variation = weights @ abs(rows @ state)
        half_energy = np.sum(abs(state)**2*(modes[i]+modes[j]))/4
        pair_lower = density_variation**2/(np.hypot(half_energy, density_variation)+half_energy)
        assert 0 < pair_lower < upper
        print(f"{size} modes, joint noise: windows {lower:.7f}, pair {pair_lower:.7f}, "
              f"construction {upper:.7f}, "
              f"construction/M^1.5 {upper/size**1.5:.7f}")
        # For the matched quartic response, test the vacuum / selected
        # pair compression where the instantaneous field norm is largest.
        strength = np.sum(abs(f)**2, axis=0)
        q = strength.max()
        wick_block = np.array([[0, q/(2*np.sqrt(2))],
                               [q/(2*np.sqrt(2)), q]])
        offset = -np.linalg.eigvalsh(wick_block)[0]
        coefficient = (np.sqrt(1.5)-1)/2
        np.testing.assert_allclose(offset, coefficient*q, rtol=5e-14)
        quartic_lower = coefficient*(weights @ strength)
        raw_allowance = (weights @ strength)/4
        np.testing.assert_allclose([quartic_lower, raw_allowance],
                                   [(np.sqrt(1.5)-1)*np.sum(modes)/2,
                                    np.sum(modes)/4], rtol=2e-12)
        print(f"{size} modes, quartic noise: exact optimum {quartic_lower:.7f}, "
              f"raw square {raw_allowance:.7f}")
        mid_u, mid_weights = quadrature((A+B)/2, modes[-1])
        _, mid_f, _, _ = mode_values(modes, mid_u)
        vacuum_prefix = coefficient * (mid_weights @ np.sum(abs(mid_f)**2, axis=0))
        prefix_pairs = (mid_f*mid_weights) @ mid_f.T/4
        x0, f0, _, _ = mode_values(modes, [(A+B)/2])
        x0, f0 = x0[:, 0], f0[:, 0]
        kx = modes*x0
        analytic = (np.outer(f0, kx)+np.outer(kx, f0)+2j*np.outer(kx, kx))
        analytic /= 4*(modes[:, None]+modes)
        np.testing.assert_allclose(prefix_pairs, analytic, atol=5e-10)
        # The commutator kernel S - conjugate(S) lives in the span of
        # the 2M sampled profiles. QR avoids a large radial eigensystem.
        weighted = mid_f.T*np.sqrt(mid_weights)[:, None]
        r = np.linalg.qr(np.column_stack((weighted, weighted.conj())), mode="r")
        kernel = r[:, :size] @ r[:, :size].conj().T - r[:, size:] @ r[:, size:].conj().T
        ccr_floor = np.sum(abs(np.linalg.eigvalsh(kernel)))/8
        raw_vacuum = np.linalg.norm(weighted)**2/4
        nuclear_floor = raw_vacuum-np.linalg.norm(prefix_pairs, ord="nuc")
        assert nuclear_floor-1e-9 <= ccr_floor <= raw_vacuum+1e-9
        if size == 32:
            assert nuclear_floor > .9*raw_vacuum
            print(f"Bare midpoint, every state: trace lower bound {nuclear_floor:.7f}, "
                  f"commutator lower bound {ccr_floor:.7f}, vacuum {raw_vacuum:.7f}")
        # Even and odd pair blocks go between orthogonal number sectors,
        # so the norm of the Hermitian off-diagonal equals that of its row.
        spectral_floor = vacuum_prefix - np.sqrt(6)*np.linalg.norm(prefix_pairs)
        if size == 32:
            assert spectral_floor > vacuum_prefix/2
            print(f"Quartic optimizer midpoint: vacuum {vacuum_prefix:.7f}, "
                  f"all-state lower bound {spectral_floor:.7f}")
    # Project only the pair term onto total occupations <=3. On one
    # active oscillator this yields each maximal parity block of the
    # many-mode positive density; spectator quanta only shorten them.
    number = np.arange(24)
    a = np.diag(np.sqrt(number[1:]), 1)
    proj = np.diag((number <= 3).astype(float))
    pairs = proj @ (a@a + a.T@a.T) @ proj/4
    density = coefficient*np.eye(len(number)) + np.diag(number)/2 + pairs
    assert abs(np.linalg.eigvalsh(density)[0]) < 2e-15
    for z in (.23+.41j, .32-.15j, .5):
        mu = abs(z)**2
        state = np.empty(len(number), dtype=complex)
        state[0] = np.exp(-mu/2)
        for n in number[1:]:
            state[n] = z*state[n-1]/np.sqrt(n)
        expected = coefficient+mu/2+np.real(z**2)*np.exp(-mu)*(1+mu)/2
        np.testing.assert_allclose(np.vdot(state, density@state), expected, atol=2e-15)

    # One angular weight, unit affine length. Select explicit high
    # occupations. A continuous linear ramp suffices for the check.
    ns = np.arange(4, 18)
    fixed_reading = 1.01
    for retained in ((), (4,), (4, 7, 10), tuple(ns)):
        energy = ns*k[0]/2+25.
        rate = .3*energy
        early = np.expm1(rate)/rate
        late = 1+.5*((np.exp(-rate)-np.exp(-2*rate))/rate-np.exp(-2*rate))
        reading = np.where(np.isin(ns, retained), late, early)
        assert np.array_equal(ns[reading < fixed_reading], np.asarray(retained))
    print("Matched high-sector clocks with 0, 1, 3, or all sampled states under the cap")


def report_vacuum_exponential_bound(k):
    """At a fixed interior cut report a lower bound using one pair wave packet."""
    bounds = []
    for n in (8, 16, 32, 64, 128):
        band = k[n-1:2*n-1]
        u, weight = quadrature(A+.5*LENGTH, band[-1])
        _, shear, _, _ = mode_values(band, u)
        g = shear.sum(axis=0)/sqrt(n)
        pair = weight @ (g*g)/4
        bounds.append(1 + abs(pair)**2)
    assert all(x < y for x, y in zip(bounds, bounds[1:]))
    print("Vacuum lower bound on exp(:Q:) at midpoint for N=8,...,128:",
          np.round(bounds, 5))


def check_phase_averaged_clock(k):
    """Check radial sampling fractions and an excited comparison-clock reading."""
    keep = np.array([0, 3, 15, 63, 127])
    u, weight = quadrature(A+.4*LENGTH, k[keep[-1]])
    _, shear, _, _ = mode_values(k[keep], u)
    fractions = (abs(shear)**2 @ weight)/k[keep]
    assert np.all(fractions > 0) and abs(fractions[-1]-.4) < .001
    # Compare one occupied mode with the exact empty reading. R=1 and
    # lambda=0.05*5*P_2(cos theta)^2, one quadrupolar angular profile.
    nodes, weights = np.polynomial.legendre.leggauss(32)
    eps = sqrt(2*A)
    v = eps + (1-eps)*(nodes+1)/2
    lam = .25*((3*nodes**2-1)/2)**2
    reading = 0.
    for cut, radial_weight in zip(v, weights*(1-eps)/2):
        u, w = quadrature(cut**2/2, k[0])
        _, f, _, _ = mode_values(k[:1], u)
        a = w @ (abs(f[0])**2)/2
        reading += radial_weight*(weights @ np.exp(lam*a))/2
    assert reading > 1-eps
    print("Phase-averaged sampling fractions at radial fraction .4:", np.round(fractions, 6))
    print(f"Phase-averaged clocks: vacuum {1-eps:.7f}, first radial quantum {reading:.7f}")


def check_pointer(k):
    omega = k/2  # kappa=1
    width = .8*min(2*omega[0], np.diff(omega).min())
    # Exact autocorrelation of the Dirichlet cosine ground state on a band.
    def response(shifts):
        x = np.abs(shifts)/width
        return np.where(x < 1, (1-x)*np.cos(pi*x)+np.sin(pi*x)/pi, 0.)
    np.testing.assert_array_equal(response(omega[:, None]-omega), np.eye(len(k)))
    np.testing.assert_array_equal(response(omega[:, None]+omega), np.zeros((len(k), len(k))))
    nodes, weights = np.polynomial.legendre.leggauss(28)
    for shift in (.1*width, .62*width):
        p = (width-shift)*nodes/2-shift/2
        direct = (1-shift/width)*(weights @ (np.cos(pi*p/width)*np.cos(pi*(p+shift)/width)))
        np.testing.assert_allclose(direct, response(shift), atol=1e-13)
    print(f"Pointer removes all sampled beats and pairs; rms timing width {pi/width:.7f}")


if __name__ == "__main__":
    frequencies = find_frequencies(255)
    verify_canonical_modes(frequencies)
    check_exponential_moments(frequencies)
    check_phase_noise_allowance(frequencies)
    check_joint_phase_noise(frequencies)
    report_vacuum_exponential_bound(frequencies)
    check_phase_averaged_clock(frequencies)
    check_pointer(frequencies)
    points, weights = np.polynomial.legendre.leggauss(64)
    x = (points+3)/2
    integral = (weights/2) @ (np.sqrt(x[:, None]*x)/(x[:, None]+x)) @ (weights/2)
    slope = -2*integral**2/((3*pi+sqrt(9*pi**2+2*integral**2))*8*LENGTH)
    print(f"Predicted trial energy per band width: {slope:.9f}")
    for fraction in (.25, .5, .8):
        sizes = (8, 16, 32, 64, 128)
        energies = [band_trial(frequencies, n, fraction) for n in sizes]
        assert all(e2 < e1 for e1, e2 in zip(energies, energies[1:]))
        assert abs(energies[-1]/sizes[-1]/slope-1) < .018
        print(f"Cut fraction {fraction:.2f}, trial expectation for N={sizes}:",
              np.round(energies, 6))
