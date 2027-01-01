"""Nonlinear null clock in a conserved dimer sector and two reference spins.

The round and shaped readouts use identical Heisenberg shears. A shaped
patch has two density operators sqrt(1±η n·σ₃), correlated with the same
spin that drives the shear. The computation keeps both sandwiches exactly.
All clock values use normalized affine measure, with the bare quiet round
clock equal to one. The sectors V_ℓ occur once for every dimer spin s≥ℓ/2.
"""

import numpy as np
from scipy.integrate import solve_ivp
from tensor_null_clock_exchange_corner import spin_operators


def readouts(ell, g=1., j=4., reference=1.):
    generators = spin_operators(ell)
    half = spin_operators(.5)
    c = ell*(ell+1)
    dim = 2*ell+1
    one = np.eye(dim*4)
    total = [np.kron(axis, np.eye(4)) for axis in generators]
    third = [np.kron(np.eye(dim), np.kron(axis, np.eye(2))) for axis in half]
    fourth = [np.kron(np.eye(dim*2), axis) for axis in half]
    dot = sum(x@y for x, y in zip(total, third))
    h = (j*c*one/2 + g*dot + reference*(sum(x@y for x, y in zip(third, fourth)) + 3*one/4))
    energy, basis = np.linalg.eigh(h)

    frames = [np.diag([1., -1., 0.])/np.sqrt(2), np.diag([1., 1., -2.])/np.sqrt(6)]
    for i, k in [(0, 1), (0, 2), (1, 2)]:
        frame = np.zeros((3, 3))
        frame[i, k] = frame[k, i] = 1/np.sqrt(2)
        frames.append(frame)
    tensors = np.array([sum(frame[i, k]*(total[i]@total[k]+total[k]@total[i])/2
                            for i in range(3) for k in range(3)) for frame in frames])
    norm_sq = 2*c*c/3-c/2
    np.testing.assert_allclose(sum(t@t for t in tensors), norm_sq*one, atol=1e-11)
    velocity = 1j*(h@tensors-tensors@h)
    speed_sq = sum(t@t for t in velocity)
    expected = (3*g*g*norm_sq/(4*c)*(2*c*one-2*dot) if c else 0*one)
    np.testing.assert_allclose(speed_sq, expected, atol=2e-10)
    floor = 3*g*g*norm_sq*(2*c-ell)/(4*c) if c else 0.
    np.testing.assert_allclose(np.linalg.eigvalsh(speed_sq)[0], floor, atol=1e-10)
    # Five explicit reference axes, normalized independently of the STF basis.
    axes = np.array([[1., 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [1, 0, 1]])
    axes /= np.linalg.norm(axes, axis=1)[:, None]
    patch_spins = np.array([2*sum(v*q for v, q in zip(axis, third)) for axis in axes])
    return energy, basis.conj().T@tensors@basis, basis.conj().T@patch_spins@basis, floor


def symmetric_exp(matrices):
    values, basis = np.linalg.eigh((matrices+matrices.conj().swapaxes(-1, -2))/2)
    return (basis*np.exp(values)[:, None, :])@basis.conj().swapaxes(-1, -2)


def clock_spectrum(ell, period, tolerance, alpha=.3, eta=.2):
    energy, ports, spins, floor = readouts(ell)
    gaps = energy[:, None]-energy[None, :]
    closure = np.max(np.abs((np.exp(1j*gaps*period)-1)*ports))
    start = np.zeros((2, *ports.shape), dtype=complex)
    norm = -np.expm1(-period)

    def derivative(t, state):
        xi = state.reshape(start.shape)[0]
        evolved = np.exp(1j*gaps*t)*ports
        z = alpha*(evolved-ports)
        dz = 1j*alpha*gaps*evolved
        second = np.roll(dz, -1, axis=0)
        focusing = (dz@dz+second@symmetric_exp(2*z)@second)/4
        return np.stack((focusing, np.exp(t-period)/norm*symmetric_exp(xi))).ravel()

    sol = solve_ivp(derivative, (0., period), start.ravel(), method='DOP853',
                    rtol=tolerance, atol=tolerance/20, t_eval=[period])
    assert sol.success, sol.message
    integrated = sol.y[:, -1].reshape(start.shape)[1]
    a = (np.sqrt(1+eta)+np.sqrt(1-eta))/2
    b = (np.sqrt(1+eta)-np.sqrt(1-eta))/2
    rounded = integrated.mean(axis=0)
    shaped = (a*a*rounded+b*b*(spins@integrated@spins).mean(axis=0))/a
    # Pointwise e^Ξ≥1+Ξ and the exact velocity floor give this bound on
    # the round observable. The b² summands in the shaped observable are ≥b²I.
    increase = alpha**2*floor*(period/norm-1)/20
    assert np.linalg.eigvalsh(rounded)[0] >= 1+increase-100*tolerance
    assert np.linalg.eigvalsh(shaped)[0] >= 1/a+a*increase-100*tolerance
    noncommuting = max(np.linalg.norm(spin@m-m@spin, 2) for spin, m in zip(spins, integrated))
    return np.linalg.eigvalsh(rounded), np.linalg.eigvalsh(shaped), closure, noncommuting


def certified_sector_cut():
    # In the Cartesian spin-one representation Q(S)=-S. Its spectral
    # diameter is ≤√2 by Cauchy–Schwarz on its largest and smallest
    # eigenvalues. The lower L+s₃ doublet Wξ=(σ_xξ,σ_yξ,σ_zξ)/√3
    # has W†QW=0 and W†Q²W=I/3, because S is real, STF and unit.
    # The 3/2 gap in L·s₃ therefore gives ||dot Q||=√3/2. The
    # second-shear exponential is ≤exp(2α diam Q)I in every patch.
    alpha, eta, period = .3, .2, 4*np.pi
    a = (np.sqrt(1+eta)+np.sqrt(1-eta))/2
    upper = np.exp(alpha**2*period*3/16*(1+np.exp(2*alpha*np.sqrt(2))))/a
    # The exact kinetic floor increases with ℓ≥1. At ℓ=2 it equals 105/4.
    lower = 1/a+a*(alpha**2/20)*(period/(-np.expm1(-period))-1)*105/4
    assert upper < 2.10 < lower
    print(f'Certified cutoff 2.10: ℓ=1 clocks ≤ {upper:.9f}; '
          f'all ℓ≥2 clocks ≥ {lower:.9f}; accepted rank 16')


if __name__ == '__main__':
    np.set_printoptions(precision=9, linewidth=180)
    for ell in range(6):
        readouts(ell)
    certified_sector_cut()
    for period in (2*np.pi, 4*np.pi):
        for ell in (0, 1):
            coarse = clock_spectrum(ell, period, 1e-7)
            round_e, shaped_e, closure, noncommuting = clock_spectrum(ell, period, 2e-10)
            grid_error = max(np.max(abs(coarse[0]-round_e)), np.max(abs(coarse[1]-shaped_e)))
            assert grid_error < 3e-7
            if ell == 0:
                np.testing.assert_allclose(round_e, 1., atol=1e-9)
                np.testing.assert_allclose(shaped_e, 2/(np.sqrt(1.2)+np.sqrt(.8)), atol=1e-9)
            else:
                assert noncommuting > 1e-3
                assert closure > .1 if period == 2*np.pi else closure < 1e-12
            print(f'ℓ={ell}, T={period/np.pi:.0f}π; endpoint residual {closure:.4g}, '
                  f'patch commutator norm {noncommuting:.4g}, solver change {grid_error:.3g}')
            print('  round ', round_e)
            print('  shaped', shaped_e)
