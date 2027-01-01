"""Test a quantum kinetic operator assembled from signed Lorentz packet returns.

The area coordinates E are Fourier-dual to commuting controls p. The
densitized spatial readout rod is cof(E)_k. Finite differences in p apply
this quadratic rod to wave packets without storing a nine-dimensional grid.
"""
from functools import lru_cache

import numpy as np
from scipy.linalg import expm

from tensor_lorentz_packet_transport import (
    IDENTITY, PAULI, left_matrix, packet_increment, real_coordinates,
)

CYCLIC = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
AXES = np.eye(9).reshape(9, 3, 3)
HBAR = .7
IDENTITY_3 = np.eye(3)
NORMAL = 1.17
BACKGROUND = np.array([[1.16, .13, -.11], [.20, .86, .18], [-.07, .18, 1.06]])
ROD_AXES = np.stack([real_coordinates(-1j * axis) for axis in PAULI])


def cofactor(matrix):
    return np.stack([np.cross(matrix[1], matrix[2]),
                     np.cross(matrix[2], matrix[0]),
                     np.cross(matrix[0], matrix[1])])


def boost_loop(p, i, j, step):
    first = expm(step * np.einsum('a,aij->ij', p[i], PAULI) / 2)
    second = expm(step * np.einsum('a,aij->ij', p[j], PAULI) / 2)
    return first @ second @ np.linalg.inv(first) @ np.linalg.inv(second)


def rod_derivative(loop, step):
    """Derivative of the signed packet overlap in three spatial rod directions."""
    inverse = left_matrix(np.linalg.inv(loop))
    u = NORMAL * real_coordinates(IDENTITY)
    precision = np.eye(8) + inverse.T @ inverse
    center = np.linalg.solve(precision, u + inverse.T @ u)
    gaussian_overlap = np.exp(4*np.log(2) - np.linalg.slogdet(precision)[1]/2
                              - np.sum((center-u)**2)/2
                              - np.sum((inverse@center-u)**2)/2)
    return gaussian_overlap * ROD_AXES @ ((inverse-np.eye(8)) @ center) / step**2


def check_native_return():
    rng = np.random.default_rng(4791)
    p = rng.normal(size=(3, 3))
    m = rng.normal(size=3)
    i, j, _ = CYCLIC[0]
    for step in (.32, .08, .02):
        loop = boost_loop(p, i, j, step)
        u = np.r_[NORMAL, np.zeros(3)]
        gain = .0001
        derivative = (packet_increment(u, np.r_[0., gain*m], loop)
                      - packet_increment(u, np.r_[0., -gain*m], loop)).imag/(2*gain*step**2)
        measured = rod_derivative(loop, step)
        np.testing.assert_allclose(measured @ m, derivative, atol=2e-9)
        error = np.linalg.norm(measured - NORMAL*np.cross(p[i], p[j]))
        print('Boost-loop angle and rod susceptibility error', step, error)
    assert error < .002


def check_classical_symbol():
    e = BACKGROUND
    E = cofactor(e)
    q = e @ e.T
    v = np.linalg.det(e)
    np.testing.assert_allclose(cofactor(E), v*e)
    vals, basis = np.linalg.eigh(q)
    root_inverse = (basis/np.sqrt(vals)) @ basis.T
    shear = np.array([[.31, -.23, .12], [-.23, .17, .24], [.12, .24, -.48]])
    for trace, shape in ((.72, 0*shear), (0., shear), (.72, shear)):
        pi = root_inverse @ (shape + .5*trace*np.eye(3)) @ root_inverse
        def phase(area):
            determinant = area[0] @ np.cross(area[1], area[2])
            metric = determinant * np.linalg.inv(area @ area.T)
            return np.sum(pi * metric)
        p = np.array([phase(E + 1j*1e-15*axis).imag/1e-15 for axis in AXES]).reshape(3, 3)
        target = 2*np.sum(shape**2) - .75*trace**2
        limit = -np.sum(cofactor(E)*cofactor(p))
        reads = []
        for step in (.32, .16, .08, .04):
            reads.append(-sum(cofactor(E)[k] @ rod_derivative(boost_loop(p, i, j, step), step)
                              for i, j, k in CYCLIC)/NORMAL)
        print('Signed trace/shear test, last port reading and target', reads[-1], target)
        np.testing.assert_allclose(limit, target, atol=3e-13)
        assert abs(reads[-1]-target) < .04*abs(reads[0]-target) + 1e-10


def mixed(function, x, a, b, increment):
    dx, dy = increment*a, increment*b
    return (function(x+dx+dy) - function(x+dx-dy)
            - function(x-dx+dy) + function(x-dx-dy))/(4*increment**2)


def fourier_reading(p, step):
    """Apply the actual compressed weak-rod operator at one Fourier point."""
    def wave(x):
        return np.exp(-.28*np.sum(x*x) - 1j*np.sum(BACKGROUND*x)/HBAR)

    @lru_cache(maxsize=None)
    def port(pair, values):
        x = np.reshape(values, (3, 3))
        i, j, _ = CYCLIC[pair]
        if step is None:
            return NORMAL*np.cross(x[i], x[j])
        return rod_derivative(boost_loop(x, i, j, step), step)

    total = 0j
    for pair, (i, j, _) in enumerate(CYCLIC):
        coef = port(pair, tuple(p.ravel()))
        for alpha, beta, c in CYCLIC:
            for a, b, sign in ((alpha, beta, 1), (beta, alpha, -1)):
                def marked_wave(x):
                    return port(pair, tuple(x.ravel()))[c]*wave(x)
                axes = (AXES[3*i+a], AXES[3*j+b])
                # Cofactor multiplication in E is a mixed Fourier derivative.
                total += sign*(coef[c]*mixed(wave, p, *axes, .003)
                               + mixed(marked_wave, p, *axes, .003))
    return HBAR**2 * total / 2


def check_quantum_wave():
    p = np.array([[.43, -.17, .36], [.29, .24, -.28], [-.16, .38, .51]])
    target = fourier_reading(p, None)
    errors = []
    for step in (.48, .24, .12, .06):
        reading = fourier_reading(p, step)
        errors.append(abs(reading-target))
        print('Wavefunction test at finite action quantum', step, reading,
              'target', target, 'error', errors[-1])
    assert errors[-1] < .03 * errors[0] and abs(target.imag) > .1


def check_full_coupled_band():
    """Diagonalize the true pinned lower band on a finite area register."""
    from scipy.linalg import polar

    n = 5
    grid = 2*np.pi*np.arange(n)/n
    x, y = np.meshgrid(grid, grid, indexing='ij')
    x, y = x.ravel(), y.ravel()
    # A finite Fourier register for two area coordinates. Its readout is the
    # product of their two positive row entries, a component of the double cofactor.
    mark = (1+.2*np.cos(x))*(.9+.2*np.sin(y))
    ks = np.fft.fftfreq(n, 1/n)
    kx, ky = (h.ravel() for h in np.meshgrid(ks, ks, indexing='ij'))
    transform = np.exp(1j*(x[:, None]*kx + y[:, None]*ky))/n
    ideal_momentum = (transform * (NORMAL*HBAR**2*kx*ky)) @ transform.conj().T
    target = -(mark[:, None]+mark[None, :])*ideal_momentum/2
    identity = np.eye(n*n)
    reference = NORMAL*real_coordinates(IDENTITY)
    z_axis = ROD_AXES[2]
    gain = .055
    weights = np.array([2/3, -2/3, -1/12, 1/12])
    gains = gain*np.array([1, -1, 2, -2])
    rail_norm = np.abs(weights).sum()
    for step in (.36, .18, .09):
        returned = [np.zeros_like(transform) for g in gains]
        for idx in range(n*n):
            p = np.diag(HBAR*np.array([kx[idx], ky[idx], 0.]))
            loop = boost_loop(p, 0, 1, step)
            inverse = left_matrix(np.linalg.inv(loop))
            prec = np.eye(8) + inverse.T @ inverse
            center = np.linalg.solve(prec, reference + inverse.T @ reference)
            log_base = (4*np.log(2)-np.linalg.slogdet(prec)[1]/2
                        - np.sum((center-reference)**2)/2
                        - np.sum((inverse@center-reference)**2)/2)
            base_difference = (mark[None, :, None]*(inverse.T @ z_axis)
                               - mark[:, None, None]*z_axis)
            attenuation = np.einsum('...i,ij,...j->...', base_difference,
                                    np.linalg.inv(prec), base_difference)
            phase = base_difference @ center
            kernel = np.outer(transform[:, idx], transform[:, idx].conj())
            for readout, g in zip(returned, gains):
                readout += kernel*np.exp(log_base - g*g*attenuation/2 + 1j*g*phase)
        # Reverse the directed return on the positive susceptibility rails
        # so that the physical lower band has positive shear orientation.
        combined = sum(abs(c)*(matrix.conj().T if c > 0 else matrix)
                       for c, matrix in zip(weights, returned))/rail_norm
        returned_pin = (1-step**2)*identity + step**2*combined
        diag = (returned_pin-returned_pin.conj().T)/(2j*step)
        variance = identity - returned_pin.conj().T @ returned_pin
        eig, basis = np.linalg.eigh((variance+variance.conj().T)/2)
        assert eig.min() > -1e-13
        off = (basis*np.sqrt(np.maximum(eig, 0))) @ basis.conj().T/(2*step)
        parent = np.block([[diag, off], [off, step**-4*identity]])
        levels, vectors = np.linalg.eigh(parent)
        lift, _ = polar(vectors[:n*n, :n*n])
        effective = (lift*levels[:n*n]) @ lift.conj().T * rail_norm/(gain*step**3)
        error = np.linalg.norm(effective-target, 2)/np.linalg.norm(target, 2)
        compression_error = np.linalg.norm(effective-diag*rail_norm/(gain*step**3), 2)
        print('Full coupled area/port lower band: step, relative error, dressing correction',
              step, error, compression_error)
    assert error < .025 and compression_error < .002


def moving_pin_data(area, original, site, spacing):
    from tensor_packet_rotation_force import EPS
    e = np.sqrt(np.linalg.det(area))*np.linalg.inv(area).T
    reference = np.sqrt(np.linalg.det(original))*np.linalg.inv(original).T
    if site == 0:
        rods = e
        weights = np.ones(3)
    else:
        rods = reference
        weights = -np.eye(3)[site-1]
    mass = np.einsum('ijk,abc,kc->iajb', EPS, EPS, rods).reshape(9, 9)
    source = np.einsum('ijk,j,kb->ib', EPS, weights/spacing, e-reference)
    center = -np.linalg.solve(mass, source.ravel())
    return np.linalg.eigh(mass), center


def check_rotation_dressing():
    from tensor_packet_rotation_force import EPS, GAIN
    flat = np.einsum('ijk,abk->iajb', EPS, EPS).reshape(9, 9)
    rel = .5*np.trace(AXES, axis1=1, axis2=2)[:, None, None]*IDENTITY_3 - AXES.transpose(0, 2, 1)
    invabs = np.eye(9) - np.outer(IDENTITY_3.ravel(), IDENTITY_3.ravel())/6
    area = np.eye(3)
    for site in range(4):
        weights = np.ones(3) if site == 0 else -np.eye(3)[site-1]
        sources = np.einsum('ijk,j,ukb->uib', EPS, weights, rel).reshape(9, 9)
        contraction = np.sum(flat*(sources @ invabs @ sources.T))/2
        np.testing.assert_allclose(contraction, -2*(weights @ weights)/3, atol=1e-14)
        d, basis = moving_pin_data(area, area, site, .25)[0]
        variations = []
        for axis in AXES:
            offset = .00001*axis
            center_plus = moving_pin_data(area+offset, area, site, .25)[1]
            center_minus = moving_pin_data(area-offset, area, site, .25)[1]
            variations.append((center_plus-center_minus)/.00002)
        variations = np.array(variations)
        actual = GAIN/2 * variations @ ((basis*abs(d)) @ basis.T) @ variations.T
        np.testing.assert_allclose(-np.sum(flat*actual)/2,
                                   GAIN*(weights @ weights)/(3*.25**2), rtol=2e-9)
    print('Bare simultaneous boost and pin: gradient contact at a=.25, predicted', 2*GAIN/.25**2)


def adiabatic_fidelity(duration, spacing, steps):
    from tensor_packet_rotation_force import GAIN
    original = cofactor(BACKGROUND)
    axis = AXES[1]
    def datum(t, site):
        area = original + .16*(1-np.cos(np.pi*t/duration))/2*axis
        (d, basis), center = moving_pin_data(area, original, site, spacing)
        freq = GAIN*abs(d)
        return d, basis, center, freq
    def covariance(basis, freq):
        coordinate = (basis/freq) @ basis.T
        momentum = (basis*freq) @ basis.T
        zero = np.zeros_like(coordinate)
        return np.block([[coordinate, zero], [zero, momentum]])/2
    fidelity = 1.
    dt = duration/steps
    for site in range(4):
        d, basis, center, freq = datum(0, site)
        occupied = basis[:, d < 0].astype(complex)
        state = covariance(basis, freq)
        mean = np.r_[center, np.zeros(9)]
        for j in range(steps):
            d, basis, center, freq = datum((j+.5)*dt, site)
            c = (basis*np.cos(dt*freq)) @ basis.T
            s = np.sin(dt*freq)
            step = np.block([[c, (basis*(s/freq)) @ basis.T],
                             [-(basis*(s*freq)) @ basis.T, c]])
            origin = np.r_[center, np.zeros(9)]
            mean = origin + step @ (mean-origin)
            state = step @ state @ step.T
            occupied = ((basis*np.exp(-1j*GAIN*d*dt)) @ basis.T) @ occupied
        d, basis, center, freq = datum(duration, site)
        total = state+covariance(basis, freq)
        offset = mean - np.r_[center, np.zeros(9)]
        log_boson = -(offset @ np.linalg.solve(total, offset) + np.linalg.slogdet(total)[1])/2
        fermion = abs(np.linalg.det(basis[:, d < 0].T @ occupied))**2
        fidelity *= np.exp(log_boson)*fermion
    return fidelity


def check_adiabatic_transport():
    for duration in (1., 4., 12., 32., 64.):
        steps = max(180, int(6*duration))
        fidelity = adiabatic_fidelity(duration, .25, steps)
        print('Following four coupled rotation vacua, duration and fidelity', duration, fidelity)
    refined = adiabatic_fidelity(duration, .25, 2*steps)
    assert refined > .99995
    np.testing.assert_allclose(fidelity, refined, atol=1e-7)


def spectral_groups(matrix):
    vals, vecs = np.linalg.eigh(matrix)
    result = []
    for value in np.unique(vals.round(10)):
        block = vecs[:, abs(vals-value) < 1e-8]
        result.append((value, block @ block.conj().T))
    return result


def check_noncommuting_area_controls():
    # Two complete linear shears on one column of the area. Compress their
    # generators to three oscillator levels per coordinate only for this test.
    lower = np.diag(np.sqrt([1., 2.]), 1)
    x = (lower+lower.T)/np.sqrt(2)
    p = HBAR*(lower-lower.T)/(1j*np.sqrt(2))
    forward = np.kron(p, x)
    backward = np.kron(x, p)
    assert np.linalg.norm(forward @ backward - backward @ forward) > 1.
    J, K = spectral_groups(forward), spectral_groups(backward)
    target = NORMAL*(forward @ backward+backward @ forward)/2
    for step in (.6, .3, .15, .075):
        def pulses(groups, axis):
            return [(projector, expm(step*value*PAULI[axis]/2),
                     expm(-step*value*PAULI[axis]/2)) for value, projector in groups]
        left, right = pulses(J, 1), pulses(K, 0)
        even, odd = np.zeros_like(target), np.zeros_like(target)
        for A, u, _ in left:
            for B, v, _ in right:
                for C, _, u_inverse in left:
                    for D, _, v_inverse in right:
                        loop = u @ v @ u_inverse @ v_inverse
                        ret = packet_increment(np.array([NORMAL,0,0,0]),
                                               np.array([0,0,0,1]), loop)
                        # Reversing the rod conjugates the scalar Gaussian
                        # return. Its ordered array coefficient remains complex.
                        chain = A @ B @ C @ D
                        even += ret.real*chain
                        odd += 1j*ret.imag*chain
        measured = -(odd-odd.conj().T)/(2j*step**2)
        background = np.linalg.norm((even-even.conj().T)/(2j*step**2), 2)
        error = np.linalg.norm(measured-target, 2)/np.linalg.norm(target, 2)
        print('Noncommuting area shears, relative odd error and even contamination',
              step, error, background)
    assert error < .02
    # Two noncommuting area currents controlling the SAME boost direction
    # have no oriented Lorentz curvature. Their even, order-two return
    # nevertheless detects the area commutator times the boost variance.
    dilation = np.kron((x @ p + p @ x)/2, np.eye(3))
    left = spectral_groups(dilation)
    right = spectral_groups(backward)
    commutator = dilation @ backward-backward @ dilation
    assert np.linalg.norm(commutator, 2) > .2
    normal = np.array([NORMAL, 0, 0, 0])
    rod = np.array([0, 0, 0, 1])
    delta = .0001
    variance = -2*packet_increment(normal, rod, expm(delta*PAULI[0]/2)).real/delta**2
    for step in (.15, .075, .0375):
        full = np.zeros_like(target)
        for a, A in left:
            for b, B in right:
                for c, C in left:
                    for d, D in right:
                        loop = expm(step*(a+b-c-d)*PAULI[0]/2)
                        full += packet_increment(normal, rod, loop)*(A @ B @ C @ D)
        even = -(full-full.conj().T)/(2j*step**2)
        target_even = variance*commutator/1j
        defect = np.linalg.norm(even-target_even, 2)/np.linalg.norm(target_even, 2)
        print('Equal-axis even return, absolute norm and relative error',
              np.linalg.norm(even, 2), defect)
    assert defect < .015


def check_affine_casimir():
    E = cofactor(BACKGROUND)
    omega, step = 1.36, .00025
    for shape in (False, True):
        def wave(q):
            det = np.linalg.det(q)
            relative = (q @ q.T)[0, 0] / det**(2/3) if shape else 1.
            return det**(-1.5+.5j*omega)*relative
        def two_moves(X, Y):
            result = 0j
            for sign in (-1, 1):
                for second in (-1, 1):
                    density = np.exp(1.5*step*(sign*np.trace(X)+second*np.trace(Y)))
                    moved = expm(step*second*Y) @ expm(step*sign*X) @ E
                    result += sign*second*density*wave(moved)
            return result/(4*step**2)
        trace = two_moves(IDENTITY_3, IDENTITY_3)
        casimir = sum(two_moves(X, X.T) for X in AXES)
        result = (trace-casimir)/(2*wave(E))
        target = -.75*omega**2-(10/3 if shape else 0)
        print('Exact area flows, shape', shape, 'measured Casimir and target', result, target)
        np.testing.assert_allclose(result, target, atol=2e-6)


def jordan_action(function, E, proper_lapse=False):
    def rods(x):
        measured = cofactor(x)
        return measured / np.sqrt(np.linalg.det(x)) if proper_lapse else measured
    value = 0j
    for i, j, k in CYCLIC:
        m = rods(E)[k]
        for alpha, beta, c in CYCLIC:
            for a, b, sign in ((alpha, beta, 1), (beta, alpha, -1)):
                axes = (AXES[3*i+a], AXES[3*j+b])
                def marked(x):
                    return function(x)*rods(x)[k, c]
                value += sign*(m[c]*mixed(function, E, *axes, .00015)
                               + mixed(marked, E, *axes, .00015))
    return value/2


def check_invariant_ordering():
    E = cofactor(BACKGROUND)
    omega = 1.36
    for shape in (False, True):
        def eigenfunction(x):
            det = np.linalg.det(x)
            # Convert a Haar-measure generalized eigenfunction to Lebesgue measure.
            value = det**(-1.5 + .5j*omega)
            if shape:
                value *= (x @ x.T)[0, 0] / det**(2/3)
            return value
        actual = jordan_action(eigenfunction, E) / eigenfunction(E)
        # The normalized shape component lies in Sym^2, with traceless Casimir 20/3.
        predicted = 9/4 - 3*omega**2/4 - (10/3 if shape else 0)
        print('Density-ordering test, shape', shape, 'computed and predicted',
              actual, predicted)
        np.testing.assert_allclose(actual, predicted, atol=7e-6)
        def proper_wave(x):
            return np.linalg.det(x)**.25 * eigenfunction(x)
        direct = (np.linalg.det(E)**.25 * jordan_action(proper_wave, E, proper_lapse=True)
                  / eigenfunction(E))
        print('Proper lapse from unscaled rods, computed and predicted', direct, predicted-21/16)
        np.testing.assert_allclose(direct, predicted-21/16, atol=7e-6)


if __name__ == '__main__':
    check_native_return()
    check_classical_symbol()
    check_quantum_wave()
    check_full_coupled_band()
    check_invariant_ordering()
    check_noncommuting_area_controls()
    check_affine_casimir()
    check_rotation_dressing()
    check_adiabatic_transport()
