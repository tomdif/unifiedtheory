"""Twirl the exact two-spin patch area in every total angular momentum sector."""

from math import comb, sqrt

import numpy as np
from scipy.linalg import eigh_tridiagonal


def coupled_traces(spin, eta):
    """Normalized traces of sqrt(1+eta D_z), D_z, D_z^2 and D_z^4."""
    twice_spin = int(round(2*spin))
    if twice_spin != 2*spin or twice_spin < 1 or not 0 < eta < 1:
        raise ValueError("Require positive integer/half-integer spin and 0 < eta < 1")
    traces = np.zeros((twice_spin+1, 4))
    for magnetic in range(-twice_spin, twice_spin+1):
        m1 = np.arange(max(-spin, magnetic-spin), min(spin, magnetic+spin)+1)
        m2 = magnetic-m1
        diagonal = 2*spin*(spin+1)+2*m1*m2
        upper = np.sqrt((spin-m1[:-1])*(spin+m1[:-1]+1)*
                        (spin+m2[:-1])*(spin-m2[:-1]+1))
        if len(m1) == 1:
            values, vectors = diagonal, np.ones((1, 1))
        else:
            values, vectors = eigh_tridiagonal(diagonal, upper)
        ell = np.arange(abs(magnetic), twice_spin+1)
        np.testing.assert_allclose(values, ell*(ell+1), atol=8e-11)
        dz = (m1-m2)/(2*spin)
        targets = np.stack([np.sqrt(1+eta*dz), dz, dz**2, dz**4], axis=1)
        traces[ell] += (vectors**2).T @ targets
    ell = np.arange(twice_spin+1)
    traces /= 2*ell[:, None]+1
    roundoff = 12*(twice_spin+1)*np.finfo(float).eps
    np.testing.assert_allclose(traces[:, 1], 0, atol=roundoff)
    variance = (4*spin*(spin+1)-ell*(ell+1))/(12*spin**2)
    np.testing.assert_allclose(traces[:, 2], variance, atol=2e-14)
    singlet_values = np.arange(-spin, spin+1)/spin
    np.testing.assert_allclose(traces[0, 0], np.mean(np.sqrt(1+eta*singlet_values)),
                               atol=roundoff)
    # Uniformly oriented maximal-spin coherent products give the fourth
    # moment of the difference of two independent binomials at a fixed angle.
    fourth_top = 1/(10*spin**2)-1/(120*spin**3)
    np.testing.assert_allclose(traces[-1, 3], fourth_top, rtol=4e-13, atol=1e-16)
    return traces


def classical_average(t):
    # Rationalized angular average of sqrt(1+t z), z uniform on [-1,1].
    d = np.sqrt(1-t*t)
    return 2*(2+d)/(3*np.sqrt(2*(1+d)))


def limiting_fraction(eta, cap):
    if cap <= 1:
        return 0.
    if cap >= 1/classical_average(eta):
        return 1.
    invcap = 1/cap
    y = (3*invcap+sqrt(9*invcap**2-8))/4
    return 4*y*y*(1-y*y)/eta**2


def spin_operators(spin):
    magnetic = np.arange(-spin, spin+1)
    up = np.diag(np.sqrt((spin-magnetic[:-1])*(spin+magnetic[:-1]+1)), -1)
    return [(up+up.T)/2, (up-up.T)/(2j), np.diag(magnetic)]


def commutator_test(spin=2):
    single = spin_operators(spin)
    one = np.eye(len(single[0]))
    total = [np.kron(a, one)+np.kron(one, a) for a in single]
    difference = [(np.kron(a, one)-np.kron(one, a))/(2*spin) for a in single]
    casimir = sum(a @ a for a in total)
    eigenvalues, modes = np.linalg.eigh(casimir)
    commutator = difference[0] @ difference[1]-difference[1] @ difference[0]
    np.testing.assert_allclose(commutator, 1j*total[2]/(4*spin**2), atol=3e-15)
    for ell in range(2*spin+1):
        sector = modes[:, abs(eigenvalues-ell*(ell+1)) < 1e-8]
        for component in difference:
            np.testing.assert_allclose(sector.conj().T @ component @ sector, 0, atol=5e-15)
        compressed = sector.conj().T @ commutator @ sector
        np.testing.assert_allclose(np.linalg.norm(compressed, 2), ell/(4*spin**2), atol=5e-15)


def quadrupole_exchange(spin):
    """Five real STF readings in the H=L^2/2 basis; verify both Casimir laws."""
    single = spin_operators(spin)
    one = np.eye(len(single[0]))
    total = [np.kron(a, one)+np.kron(one, a) for a in single]
    values, basis = np.linalg.eigh(sum(a @ a for a in total))
    ell = np.rint((np.sqrt(1+4*values)-1)/2).astype(int)
    c = ell*(ell+1)
    energy = c/2
    np.testing.assert_allclose(values, c, atol=2e-13)
    stf = [np.diag([1., -1., 0.])/sqrt(2), np.diag([1., 1., -2.])/sqrt(6)]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        e = np.zeros((3, 3))
        e[i, j] = e[j, i] = 1/sqrt(2)
        stf.append(e)
    ports = []
    for e in stf:
        # The trace term of the microscopic on-site quadrupole cancels.
        local = sum(e[i, j]*(single[i] @ single[j]+single[j] @ single[i])/2
                    for i in range(3) for j in range(3))
        tensor = (np.kron(local, one)-np.kron(one, local))/(2*spin)
        ports.append(basis.conj().T @ tensor @ basis)
    ports = np.array(ports)
    gaps = energy[:, None] - energy[None, :]
    velocity = 1j*gaps*ports
    large = 4*spin*(spin+1)
    strength = c*(large-1-c)/(8*spin**2)
    kinetic = c*(large*(c+2)-c*(c+4))/(8*spin**2)
    np.testing.assert_allclose(sum(t @ t for t in ports), np.diag(strength), atol=2e-13)
    np.testing.assert_allclose(sum(t @ t for t in velocity), np.diag(kinetic), atol=2e-11)
    np.testing.assert_allclose(ports[:, abs(ell[:, None]-ell[None, :]) != 1], 0, atol=3e-14)
    np.testing.assert_allclose(ports[:, :, ell == 0], 0, atol=3e-14)
    assert np.min(kinetic-(ell**3-ell)/2) > -1e-10
    assert np.min(kinetic[ell != 0]) >= 3-1e-12
    for angular in range(int(2*spin)):
        block = ports[:, ell == angular+1][:, :, ell == angular]
        actual = np.sum(abs(block)**2)*8*spin**2
        expected = angular*(angular+1)*(angular+2)*(large-angular*(angular+2))
        np.testing.assert_allclose(actual, expected, atol=1e-10)
    return energy, ell, ports


def hermitian_exp(matrix):
    values, unitary = np.linalg.eigh((matrix+matrix.conj().T)/2)
    return (unitary*np.exp(values)) @ unitary.conj().T


def radiating_clock(energy, ports, bins, alpha=.3):
    """Full two-polarization expression on five equal angular patches."""
    period = 2*np.pi
    dt = period/bins
    gaps = energy[:, None]-energy[None, :]
    xi = np.zeros_like(ports)
    xi_flat = np.zeros_like(ports)
    result = np.zeros_like(ports[0])
    flat = np.zeros_like(result)
    for j in range(bins):
        time = (j+.5)*dt
        rotated = np.exp(1j*gaps*time)*ports
        z = alpha*(rotated-ports)
        dz = alpha*1j*gaps*rotated
        # This is the affine measure dv divided by 1-epsilon, for v=exp(t-period).
        weight = np.exp(j*dt-period)*np.expm1(dt)/(-np.expm1(-period))
        for m in range(len(ports)):
            second = dz[(m+1) % len(ports)]
            increment = dt*(dz[m] @ dz[m]+second @ hermitian_exp(2*z[m]) @ second)/4
            flat_increment = dt*(dz[m] @ dz[m]+second @ second)/4
            result += weight*hermitian_exp(xi[m]+increment/2)/len(ports)
            flat += weight*hermitian_exp(xi_flat[m]+flat_increment/2)/len(ports)
            xi[m] += increment
            xi_flat[m] += flat_increment
    np.testing.assert_allclose((np.exp(1j*gaps*period)-1)*ports, 0, atol=2e-14)
    return result, flat


def two_shear_tests():
    for spin in (1., 1.5, 2., 2.5, 3.):
        energy, ell, ports = quadrupole_exchange(spin)
        if spin > 1.5:
            continue
        coarse, _ = radiating_clock(energy, ports, 48)
        medium, _ = radiating_clock(energy, ports, 96)
        rounded, flat = radiating_clock(energy, ports, 192)
        coarse_error = np.linalg.norm(coarse-medium, 2)
        fine_error = np.linalg.norm(medium-rounded, 2)
        assert fine_error < .32*coarse_error
        nonlinear_shift = np.linalg.norm(rounded-flat, 2)
        assert nonlinear_shift > 1e-4
        full_shape = coupled_traces(spin, .8)[:, 0]
        quiet_fraction = .1
        v = 1-quiet_fraction+quiet_fraction*full_shape[ell]
        inverse_root = 1/np.sqrt(v)
        shaped = inverse_root[:, None]*(
            (1-quiet_fraction)*rounded+quiet_fraction*np.eye(ell.size))*inverse_root
        theoretical = .3**2/20*(2*np.pi/(-np.expm1(-2*np.pi))-1)*3
        for readout, exact_min, gap in ((rounded, 1., theoretical),
                (shaped, 1/v[ell == 0][0], (1-quiet_fraction)*theoretical)):
            eigen = np.linalg.eigvalsh(readout)
            np.testing.assert_allclose(eigen[0], exact_min, atol=2e-11)
            assert eigen[1] >= 1+gap-1e-7 and np.sum(eigen <= 1.01) == 1
        print(f"s={spin:g} two-shear clocks: round {np.linalg.eigvalsh(rounded)[:2]}, "
              f"10% quiet shape {np.linalg.eigvalsh(shaped)[:2]}; "
              f"nonlinear change {nonlinear_shift:.7f}; grid delta {fine_error:.2e}")


def constituent_probe():
    """Resolve the hidden singlets when each site contains four spin halves."""
    n = 4
    half = spin_operators(.5)
    block_dim = 2**n
    total, local = [], []
    for component in half:
        axes = [np.kron(np.kron(np.eye(2**i), component), np.eye(2**(n-i-1)))
                for i in range(n)]
        total.append(sum(axes))
        local.append(axes[0])
    block_casimir = sum(axis @ axis for axis in total)
    casimir, vec = np.linalg.eigh(block_casimir)
    singlet = vec[:, abs(casimir) < 1e-9]
    hidden = np.kron(singlet, singlet)
    assert hidden.shape[1] == 4
    exchange = sum(np.kron(axis, axis) for axis in total)
    pair_probe = (np.kron(local[0], local[0])-np.kron(local[1], local[1]))/np.sqrt(2)
    signal = pair_probe @ hidden
    np.testing.assert_allclose(exchange @ hidden, 0, atol=8e-14)
    np.testing.assert_allclose(exchange @ signal, signal, atol=8e-14)
    np.testing.assert_allclose(signal.conj().T @ signal, np.eye(hidden.shape[1])/16,
                               atol=8e-14)
    one_block = np.kron(local[0], np.eye(block_dim))
    np.testing.assert_allclose(exchange @ (one_block @ hidden), 0, atol=8e-14)
    full_casimir = (2*exchange + np.kron(block_casimir, np.eye(block_dim))
                    + np.kron(np.eye(block_dim), block_casimir))
    all_singlets = np.count_nonzero(abs(np.linalg.eigvalsh(full_casimir)) < 1e-9)
    assert all_singlets == comb(2*n, n)//(n+1)
    print(f"Eight distinguishable spins: {all_singlets} total singlets, "
          f"{hidden.shape[1]} with both blocks singlets; crossing shear speed squared 1/16")


def reference_dimer_tensor_line():
    """Directly retain the four reference spins in each V_ell exchange block."""
    beta, alpha, eta, period = .005, .3, .2, 4*np.pi
    half = spin_operators(.5)
    ref = [[np.kron(np.kron(np.eye(2**p), axis), np.eye(2**(3-p)))
            for axis in half] for p in range(4)]
    stf = [np.diag([1., -1., 0.])/sqrt(2), np.diag([1., 1., -2.])/sqrt(6)]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        frame = np.zeros((3, 3))
        frame[i, j] = frame[j, i] = 1/sqrt(2)
        stf.append(frame)
    r = np.array([sum(e[i,j]*ref[0][i] @ ref[2][j]
                      for i in range(3) for j in range(3)) for e in stf])
    p34, p56 = [sum(ref[p][i] @ ref[p+1][i] for i in range(3))+.75*np.eye(16)
                for p in (0, 2)]
    total_ref = [sum(site[i] for site in ref) for i in range(3)]
    jref2 = sum(axis @ axis for axis in total_ref)
    singlet = np.array([0., 1., -1., 0.])/sqrt(2)
    vacuum = np.kron(singlet, singlet)
    waves = (r @ vacuum).T
    np.testing.assert_allclose(waves.conj().T @ waves, np.eye(5)/16, atol=1e-14)
    np.testing.assert_allclose((p34+p56) @ vacuum, 0, atol=1e-14)
    for triplet in (p34, p56):
        np.testing.assert_allclose(triplet @ waves, waves, atol=1e-14)
    np.testing.assert_allclose(jref2 @ waves, 6*waves, atol=1e-14)
    d = sqrt(3)/4
    assert max(np.linalg.norm(port, 2) for port in r) <= d+1e-12
    h0eig, u0 = np.linalg.eigh(p34+p56)
    for t in (.37, 1.1):
        evolved = (u0*np.exp(-1j*h0eig*t)) @ u0.conj().T
        np.testing.assert_allclose(beta**2*waves.conj().T @ evolved @ waves,
                                   beta**2*np.eye(5)*np.exp(-2j*t)/16, atol=1e-18)
    for ell in (0, 1, 2, 3):
        c = ell*(ell+1)
        dim = 2*ell+1
        l = spin_operators(ell)
        h = (2*c*np.eye(dim*16) + np.kron(np.eye(dim), p34+p56)
             + sum(np.kron(axis, ref[0][i]) for i, axis in enumerate(l)))
        quadrupole = np.array([np.kron(sum(e[i,j]*(l[i]@l[j]+l[j]@l[i])/2
                                    for i in range(3) for j in range(3)), np.eye(16))
                               for e in stf])
        rr = np.array([np.kron(np.eye(dim), port) for port in r])
        reading = quadrupole+beta*rr
        drr = 1j*(h @ rr-rr @ h)
        velocity = 1j*(h @ reading-reading @ h)
        for dd in drr:
            assert np.linalg.norm(dd, 2) <= (ell+2.5)*d+1e-12
        he, uh = np.linalg.eigh(h)
        in_energy = uh.conj().T @ reading @ uh
        gaps = he[:, None]-he[None, :]
        assert np.max(abs(in_energy*(np.exp(1j*period*gaps)-1))) < 4e-11
        if ell >= 2:
            b_l = 3*(2*c*c/3-c/2)*(2*c-ell)/(4*c)
            measured = np.linalg.eigvalsh(sum(port @ port for port in velocity))[0]
            assert measured >= b_l*(1-1.125*beta*sqrt(5)*d)**2-2e-10
        else:
            for port, derivative in zip(reading, velocity):
                assert np.ptp(np.linalg.eigvalsh(port)) <= sqrt(2)+2*beta*d+1e-12
                assert np.linalg.norm(derivative, 2) <= sqrt(3)/2+3.5*beta*d+1e-12
    corner_a = (sqrt(1+eta)+sqrt(1-eta))/2
    low_speed = sqrt(3)/2 + beta*3.5*d
    low_diameter = sqrt(2)+2*beta*d
    upper = np.exp(alpha**2*period*low_speed**2/4*(1+np.exp(2*alpha*low_diameter)))/corner_a
    high_speed2 = 105/4*(1-beta*sqrt(5)*d*1.125)**2
    lower = 1/corner_a+corner_a*alpha**2/20*(period/(-np.expm1(-period))-1)*high_speed2
    assert upper < 2.10 < lower
    print(f"Four reference spins: tensor line energy 2, five weights {beta**2/16:.9g}; "
          f"cap 2.10 bracketed by {upper:.9f}, {lower:.9f}; accepted rank {(1+3)*16}")


if __name__ == "__main__":
    eta, cap = .8, 1.01
    fraction = limiting_fraction(eta, cap)
    print("s  accepted ell      rank/dimension  fraction   top clock     max profile error")
    for spin in (2, 4, 8, 16, 32, 64, 128):
        mean = coupled_traces(spin, eta)[:, 0]
        clock = 1/mean
        ell = np.arange(2*spin+1)
        accepted = ell[clock <= cap]
        rank = int(sum(2*accepted+1))
        label = f"{accepted[0]}..{accepted[-1]}" if accepted.size else "empty"
        if accepted.size:
            assert np.all(np.diff(accepted) == 1)
        assert np.all(mean < 1) and np.all(np.diff(mean) > 0)
        dimension = (2*spin+1)**2
        profile = classical_average(eta*np.sqrt(1-(ell/(2*spin))**2))
        print(f"{spin:<4d}{label:<17}{rank:>6d}/{dimension:<7d} {rank/dimension:.6f}"
              f"   {clock[-1]:.9f}   {max(abs(profile-mean)):.8f}")
    print(f"Limiting accepted fraction {fraction:.10f}; lowest scaled spin {sqrt(1-fraction):.10f}")
    assert abs(rank/dimension-fraction) < .012
    commutator_test()
    two_shear_tests()
    constituent_probe()
    reference_dimer_tensor_line()
