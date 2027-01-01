#!/usr/bin/env python3
"""Autonomous moving spin projector, laboratory rotor tests, and gap bounds."""
import numpy as np
import scipy.linalg as la
import scipy.special as sc

from spin_block_wave_parent_audit import collective


def spin_lowering(capacity):
    states, q, p, _ = collective(capacity)
    chosen = [states.index((n, 0, 0, 0, 0, 0)) for n in range(capacity + 1)]
    return ((q[0]+p[0])/np.sqrt(2)).toarray()[np.ix_(chosen, chosen)]


def native_pair(capacity=5, d=2, eta=.65, inertia=1.3, gap=5.7):
    a, b = spin_lowering(capacity), spin_lowering(1)
    pair = eta*(np.kron(a.T, b.T) - np.kron(a, b))
    saturated = 2*capacity  # |R,0> is dark at every clock position.
    assert np.all(pair[:, saturated] == 0)
    sector = [2*d, 2*(d+1)+1]
    assert np.max(abs(np.delete(pair[:, sector], sector, axis=0))) == 0
    generator = pair[np.ix_(sector, sector)]
    c = eta*np.sqrt((d+1)*(1-d/capacity))
    np.testing.assert_allclose(generator, [[0, -c], [c, 0]], atol=1e-14)
    K = -1j*generator
    # Actual laboratory rotor. A Bloch momentum k is included in each spectral derivative.
    size = 17
    theta = 2*np.pi*np.arange(size)/size
    u = np.stack([la.expm(s/c*generator) for s in theta])
    pin = np.einsum("xi,xj->xij", u[:, :, 1], u[:, :, 1])
    momenta = c*np.fft.fftfreq(size, d=1/size)
    largest = 0.
    for k in (0., -.37, .51, 1.25):
        eig, vec = la.eigh((k*np.eye(2)+K) @ (k*np.eye(2)+K)/(2*inertia)
                           + np.diag([0., gap]))
        energy = (k*k+c*c)/(2*inertia) + gap/2 - np.hypot(gap/2, c*k/inertia)
        wave = u @ vec[:, 0]
        kin = np.fft.ifft((momenta+k)[:, None]**2 * np.fft.fft(wave, axis=0), axis=0)/(2*inertia)
        residual = kin + gap*(pin @ wave[..., None])[:, :, 0] - energy*wave
        largest = max(largest, la.norm(residual)/np.sqrt(size))
        pop = np.einsum("xi,xij,xj->", wave.conj(), pin, wave).real/size
        np.testing.assert_allclose(eig[0], energy, atol=1e-14)
        np.testing.assert_allclose(pop, .5-gap/(4*np.hypot(gap/2, c*k/inertia)), atol=1e-14)
        assert pop <= (c*k/(inertia*gap))**2 + 1e-14
    assert largest < 1e-12
    return c, c*c/(2*inertia), 1/inertia-2*c*c/(inertia**2*gap), largest


def oscillator_bound(d=2, eta=.65, k=.4, inertia=1.3, cutoff=45):
    axis = np.arange(cutoff+1)
    coeff = eta*np.sqrt((axis[:-1]+1)*(axis[:-1]+d+1))
    anti = np.diag(coeff, -1)-np.diag(coeff, 1)
    momentum = k*np.eye(cutoff+1)-1j*anti
    kinetic = momentum @ momentum/(2*inertia)
    e = kinetic[0, 0].real
    w = kinetic[1:, 0]
    y = w/axis[1:]
    chi = np.vdot(w, y).real
    np.testing.assert_allclose(chi, coeff[0]**2*(k*k+coeff[1]**2/8)/inertia**2)
    checks = []
    for gap in (20., 40., 80., 160.):
        eig, vec = la.eigh(kinetic+np.diag(gap*axis), subset_by_index=(0, 0))
        shift = e-eig[0]
        low = chi/gap - np.vdot(y, kinetic[1:, 1:] @ y).real/gap**2
        high = chi/gap + e*np.vdot(w, w).real/(gap*(gap-e))
        assert low-1e-12 <= shift <= high+1e-12
        n = abs(vec[:, 0])**2 @ axis
        checks.append((gap, gap*shift, gap**2*n))
    return chi, checks


def sphere_clock(inertia=1.3, gap=5.7, cutoff=5):
    # Restricted native pair gates connect each of the two active states to the frozen state.
    b = spin_lowering(1)
    gate1 = np.kron(np.kron(b.T, np.eye(2)), b.T)
    gate2 = np.kron(np.kron(np.eye(2), b.T), b.T)
    assert all(np.all((op-op.T)[:, 6] == 0) for op in (gate1, gate2))  # |110>
    idx = [4, 2, 7]  # |100>, |010>, |111>
    generators = [(op-op.T)[np.ix_(idx, idx)] for op in [gate1, gate2]]
    projector = np.diag([1., 1., 0.])
    def comm(a, b):
        return a @ b - b @ a
    dp1, dp2 = [comm(op, projector) for op in generators]
    curvature = projector @ comm(dp1, dp2) @ projector
    np.testing.assert_allclose(curvature[:2, :2].T @ curvature[:2, :2], np.eye(2))
    # Laboratory orbital harmonic basis, three Cartesian components at each (ell,m).
    x, gx = np.polynomial.legendre.leggauss(2*cutoff+5)
    az = 2*np.pi*np.arange(4*cutoff+7)/(4*cutoff+7)
    phi, theta = np.meshgrid(az, np.arccos(x))
    weights = (gx[:, None]*np.ones_like(phi)*2*np.pi/len(az)).ravel()
    phi, theta = phi.ravel(), theta.ravel()
    n = np.stack([np.sin(theta)*np.cos(phi), np.sin(theta)*np.sin(phi), np.cos(theta)], axis=1)
    modes = [(ell, m) for ell in range(cutoff+1) for m in range(-ell, ell+1)]
    if hasattr(sc, "sph_harm_y"):
        Y = np.column_stack([sc.sph_harm_y(ell, m, theta, phi) for ell, m in modes])
    else:
        Y = np.column_stack([sc.sph_harm(m, ell, phi, theta) for ell, m in modes])
    orbital = np.repeat([ell*(ell+1)/(2*inertia) for ell, _ in modes], 3)
    row = (Y[:, :, None]*n[:, None, :]).reshape(len(weights), len(orbital))
    measured_pin = row.conj().T @ (weights[:, None]*row)
    eig, vec = la.eigh(np.diag(orbital)+gap*measured_pin)
    observations = []
    for ell in range(1, min(cutoff-1, 4)):
        L = ell*(ell+1)
        t = L/(2*inertia)
        gamma = gap + 1/inertia
        split = np.hypot(gamma, 2*np.sqrt(L)/inertia)
        low, high = t+(gamma-split)/2, t+(gamma+split)/2
        low_pop = .5*(1-gamma/split)
        for target, pop in [(t, 0), (low, low_pop), (high, 1-low_pop)]:
            selection = abs(eig-target) < 1e-8
            assert selection.sum() == 2*ell+1
            vectors = vec[:, selection]
            np.testing.assert_allclose(vectors.conj().T @ measured_pin @ vectors,
                                       pop*np.eye(selection.sum()), atol=2e-12)
        observations.append((ell, low, t, low_pop))
    return observations


if __name__ == "__main__":
    print("hard-core clock (pair strength, band offset, inverse inertia, laboratory residual)")
    print(native_pair())
    print("oscillator (predicted coefficient, [(gap, scaled lowering, scaled occupation)])")
    print(oscillator_bound())
    print("spherical quantum clock (ell, lower poloidal energy, toroidal energy, frozen occupation)")
    for result in sphere_clock():
        print(result)
