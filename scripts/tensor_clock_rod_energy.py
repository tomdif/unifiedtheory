"""Minimal vacuum excitation energy for instantaneous and time-averaged rod rates."""

import numpy as np
from scipy.linalg import eigh

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators
from tensor_native_crossed_exchange import build_native_levels
from tensor_quantum_sourced_spin import oscillator


def endpoint_sum(gaps, weights, duration):
    # sinc avoids subtracting close endpoints for a low-energy line.
    return np.sum(weights * gaps * np.sinc(gaps*duration/(2*np.pi))**2)


def coupled_cells():
    local_h, eta, tensors = build_native_levels()
    omega, shears = tensors[:, 0], tensors[:, 1:]
    identity = np.eye(16)
    swap = np.eye(256).reshape([2]*16).swapaxes(3, 4).reshape(256, 256)
    rods = []
    for state in [eta, *shears.T]:
        transition = np.outer(state, omega.conj())
        local_q = transition + transition.conj().T
        rods.append((np.kron(local_q, identity) - np.kron(identity, local_q))/np.sqrt(2))
    for bond in [0., .85, 2.]:
        h = (np.kron(local_h, identity) + np.kron(identity, local_h)
             + bond * (swap/2 - np.eye(256)/4))
        energies, vectors = eigh(h)
        assert energies[1]-energies[0] > .1
        ground = vectors[:, 0]
        gaps = energies[1:]-energies[0]
        elements = vectors[:, 1:].conj().T @ np.column_stack([q @ ground for q in rods])
        fsum = (elements.conj().T @ (gaps[:, None]*elements)).real
        shifted = h-np.eye(256)*energies[0]
        direct = np.array([[np.vdot(q @ ground, shifted @ (r @ ground)).real
                            for r in rods] for q in rods])
        np.testing.assert_allclose(fsum, direct, atol=4e-13)
        np.testing.assert_allclose(fsum, np.diag([fsum[0,0]]+[fsum[1,1]]*5), atol=1e-13)
        ratio = (2+fsum[1,1]/fsum[0,0])/3
        if bond == 0:
            np.testing.assert_allclose(ratio, 5/3)
        schmidt = np.linalg.svd(ground.reshape(16,16), compute_uv=False)
        if bond:
            assert schmidt[1] > .01
        print(f"Bond {bond:.2f}: Schmidt weight outside first {1-schmidt[0]**2:.5g}, "
              f"rank-one/shear velocity cost {ratio:.7f}")
        assert ratio > 2/3


def exact_longitudinal_channel():
    duration = .8
    for capacity in (2, 8, 32, 128):
        lowering, slow = oscillator(capacity)
        h = capacity**2 * lowering.T @ lowering + slow
        q = (lowering + lowering.T)/np.sqrt(2)
        gap = capacity**2 + 1 - 1/capacity + 1/capacity**2
        energies, states = eigh(h)
        gaps = energies[1:]-energies[0]
        elements = states[:,1:].conj().T @ q @ states[:,0]
        weights = abs(elements)**2
        instant = weights @ gaps
        finite = endpoint_sum(gaps, weights, duration)
        np.testing.assert_allclose(instant, gap/2)
        np.testing.assert_allclose(finite, (1-np.cos(gap*duration))/(gap*duration**2),
                                   atol=1e-14)
        assert finite <= 2/(gap*duration**2)
        print(f"R={capacity:3}: instantaneous rod sum {instant:.6g}, "
              f"endpoint rod sum {finite:.6g}")


def original_two_site_parent():
    rows = thin_carrier_constraint()
    # Direction yy normal to a flat slicing ripple along the two-site y axis.
    normal = np.kron([1., -1.], [0., 1., 0., 0., 0., 0.])/np.sqrt(2)
    shear = np.kron([1., -1.], [1., 0., -1., 0., 0., 0.])/2
    y = np.linalg.lstsq(rows.T, normal, rcond=None)[0]
    np.testing.assert_allclose(rows.T @ y, normal, atol=1e-13)
    np.testing.assert_allclose(rows @ shear, 0., atol=1e-13)
    for capacity in (1, 2):
        stiff, slow, _ = finite_parent(capacity, rows)
        _, lowering = finite_operators(12, 6, capacity, 2*capacity)
        h = capacity**2 * stiff + slow
        energies, states = eigh(h)
        gaps = energies[1:]-energies[0]
        duration = .8
        measured = []
        for profile in (normal, shear):
            b = sum(coef*a for coef, a in zip(profile, lowering) if coef)
            q = (b+b.T)/np.sqrt(2)
            qground = q @ states[:, 0]
            elements = states[:, 1:].T @ qground
            measured.append(endpoint_sum(gaps, abs(elements)**2, duration))
        bound = (np.linalg.norm(y)**2/(2*capacity**2)
                 * (np.sqrt(2*energies[0]/duration+4/duration**2)
                    + np.sqrt(2*energies[0]/duration))**2)
        assert 0 < measured[0] <= bound and measured[1] > 0
        print(f"{len(energies)} states: measured longitudinal sum {measured[0]:.6g}, "
              f"bound {bound:.6g}, shear sum {measured[1]:.6g}")


def conditional_spin_length():
    # Columns are unnormalized branches of a stationary-label, two-state clock.
    phases = np.exp(2j*np.pi*np.arange(16)/16)
    for capacity in (2, 8, 32):
        lowering, slow = oscillator(capacity)
        h = capacity**2 * lowering.T @ lowering + slow
        q = (lowering+lowering.T)/np.sqrt(2)
        joint = np.zeros((capacity+1, 2))
        joint[0, 0] = np.sqrt(1-capacity**-2)
        joint[1, 1] = 1/capacity
        energy = np.sum(joint*(h @ joint))
        # Uniform discrete covariant phase POVM. Both phase endpoints have equal weight.
        branch = (joint[:, 0, None] + joint[:, 1, None]*phases)/np.sqrt(len(phases))
        prob = np.sum(abs(branch)**2, axis=0)
        means = np.sum(branch.conj()*(q @ branch), axis=0).real/prob
        ms = prob @ (means**2)
        np.testing.assert_allclose(prob, 1/len(phases))
        np.testing.assert_allclose(ms, (1-capacity**-2)/capacity**2)
        assert ms <= 2*energy/capacity**2 and energy < 2
        # Prepare a rare, resolved large excursion in the ordinary clock basis.
        joint[1, 1] /= np.sqrt(2)
        joint[0, 1] = joint[1, 1]
        energy = np.sum(joint*(h @ joint))
        p = np.linalg.norm(joint[:, 1])**2
        rare_mean = joint[:, 1] @ q @ joint[:, 1]/p
        np.testing.assert_allclose([p, rare_mean], [capacity**-2, 1/np.sqrt(2)])
        assert p*rare_mean**2 <= 2*energy/capacity**2
        print(f"R={capacity}: conditional RMS {np.sqrt(ms):.6g}, "
              f"resolved large-reading probability {p:.6g}")


if __name__ == "__main__":
    coupled_cells()
    exact_longitudinal_channel()
    original_two_site_parent()
    conditional_spin_length()
