"""Test vacuum overlaps for a local clock energy transfer in the scalar spin constraint."""

import numpy as np


def axial_weights(length):
    angles = 2*np.pi*np.arange(length)/length
    one_dimensional = 4*np.sin(angles/2)**2
    yz = np.add.outer(one_dimensional, one_dimensional)
    weights = np.empty(length)
    coulomb = np.empty(length)
    for i in range(length//2 + 1):
        denominator = yz + one_dimensional[i]
        if i == 0:
            denominator[0,0] = np.inf
        inverse = 1/denominator
        weights[i] = np.sum(inverse**2)/length**3
        weights[-i % length] = weights[i]
        coulomb[i] = np.sum(inverse)/length**3
        coulomb[-i % length] = coulomb[i]
    return angles, weights, coulomb


def test_sections():
    # Solve the static four constraints without using the explicit screen solution.
    from tensor_shifted_spin_exchange import FRAMES

    rng = np.random.default_rng(193)
    for _ in range(36):
        angles = rng.uniform(-np.pi, np.pi, size=3)
        wave = 2*np.sin(angles/2)
        lap = wave @ wave
        screen = np.eye(3)-np.outer(wave, wave)/lap
        div = np.einsum("aij,j->ia", FRAMES, wave)
        curvature = lap*np.einsum("aij,ij->a", FRAMES, screen)
        charge = -.4 + .8*np.exp(3j*angles[0])
        q, *_ = np.linalg.lstsq(np.vstack((div, curvature)), [0,0,0,-charge], rcond=None)
        np.testing.assert_allclose(np.vdot(q,q).real/4, abs(charge)**2/(8*lap**2))


def infinite_dipole(distance):
    # Integrate axial momentum analytically, then integrate a triangular quadrant.
    # Midpoint Gauss-Legendre keeps the integrable zero-momentum corner off the nodes.
    nodes, weights = np.polynomial.legendre.leggauss(120)
    x = (nodes[:,None]+1)*np.pi/2
    y = x*(nodes[None,:]+1)/2
    a = 4*(np.sin(x/2)**2 + np.sin(y/2)**2)
    theta = 2*np.arcsinh(np.sqrt(a)/2)
    sh = np.sqrt(a*(a+4))
    u = distance*theta
    # Differentiate (1-exp(-distance*theta))/sh with respect to -a.
    diff = (-np.expm1(-u)*(a+2) - distance*sh*np.exp(-u))/sh**3
    jac = x*np.pi/4
    measure = weights[:,None]*weights[None,:]*jac/np.pi**2
    exponent = np.sum(measure*diff)/2  # overlap uses 1/8; the field energy uses 1/4
    coulomb_energy = np.sum(measure*(-np.expm1(-u))/sh)
    return exponent, coulomb_energy


def finite_spin_cloud_bound():
    from scipy.linalg import eigh
    from tensor_quantum_sourced_spin import oscillator

    # A normalized collective scalar normal. Separate real sources produce two
    # actual ground states; neither is an eigenvector of the finite lowering matrix.
    for capacity in (3, 12, 40):
        b, slow = oscillator(capacity)
        ident = np.eye(len(b))
        comm = b @ b.T-b.T @ b
        np.testing.assert_allclose(np.linalg.norm(comm, 2), 1.)
        vectors = []
        errors = []
        for z in (-1.15, 1.15):
            residual = b-z*ident
            energies, states = eigh(capacity**2 * residual.T @ residual + slow)
            ground = states[:, 0]
            epsilon = np.linalg.norm(residual @ ground)
            assert epsilon <= np.sqrt(energies[0])/capacity + 1e-12
            errors.append(epsilon + np.sqrt(1+epsilon**2))
            vectors.append(ground)
        bound = sum(errors)/(2*2.3)
        overlap = abs(vectors[0] @ vectors[1])
        assert overlap <= bound
        if capacity == 40:
            assert bound < .5
            assert abs(overlap-np.exp(-2.3**2/2)) < .01
        print(f"capacity {capacity}: finite-spin overlap {overlap:.6g}, moment bound {bound:.6g}")


def mobile_energy_density():
    # In the one-excitation sector the singlet bond projector is a rank-one Laplacian.
    size = 8
    eye = np.eye(size)
    edges = eye-np.roll(eye, -1, axis=0)
    densities = np.einsum("xi,xj->xij", edges, edges)/2
    h = np.sum(densities, axis=0)
    source = densities-h/size
    flow = 1j*(h @ densities-densities @ h)
    i, j = 0, size//2
    comm = source[i] @ source[j]-source[j] @ source[i]
    np.testing.assert_allclose(1j*size*comm, flow[i]-flow[j], atol=1e-14)
    defect = np.linalg.norm(comm, 2)
    assert defect > .01
    np.testing.assert_allclose(np.linalg.eigvalsh(h),
                               np.sort(1-np.cos(2*np.pi*np.arange(size)/size)), atol=1e-14)
    print(f"eight-site mobile energy: distant mean-subtracted source commutator {defect:.8f}")


def dressed_history_ground(weights, coulomb, density_change):
    pin = .2
    shift = abs(density_change)**2
    w = weights @ shift/8
    field_energy = coulomb @ shift/4+2*pin*w
    return history_visibility(w, field_energy)


def history_visibility(w, field_energy):
    mix = .20
    a = 9*mix/16
    b = 6*.13+4*.10+5*mix/16+field_energy
    offdiag = -3*mix/16*np.exp(-w)
    levels, vectors = np.linalg.eigh([[a, offdiag], [offdiag, b]])
    assert levels[0] <= a and a < .20 < levels[1]
    visibility = 2*abs(np.prod(vectors[:,0]))*np.exp(-w)
    np.testing.assert_allclose(visibility, 2*abs(offdiag)*np.exp(-w)/np.hypot(b-a,2*offdiag))
    return visibility


def main():
    test_sections()
    finite_spin_cloud_bound()
    mobile_energy_density()
    monopoles = []
    neutrals = []
    for length in (24, 48, 96, 192):
        k, weights, coulomb = axial_weights(length)
        charged = np.sum(weights)/8
        neighbor = weights @ (4*np.sin(k/2)**2)/8
        np.testing.assert_allclose(neighbor, np.sum(coulomb)/24, rtol=1e-13)
        neutral = weights @ (4*np.sin(2*k)**2)/8
        neutrals.append(neutral)
        monopoles.append(charged/length)
        matched = dressed_history_ground(weights, coulomb, np.exp(4j*k)-1)
        unbalanced = dressed_history_ground(weights, coulomb, 2*np.exp(4j*k)-1)
        print(f"L={length}: unit net-charge exponent/L {charged/length:.8f}, "
              f"neutral separation-four exponent {neutral:.8f}, "
              f"clock visibility equal/unequal gains {matched:.6g}/{unbalanced:.6g}")
    # The monopole is linear in L, and the neutral dipole has a finite positive limit.
    assert abs(monopoles[-1]/monopoles[-2]-1) < .025
    assert abs(neutrals[-1]/neutrals[-2]-1) < .05
    # Infinite-volume nearest-neighbor and intermediate-distance comparisons use the
    # independent two-dimensional quadrature, not a Fourier-grid extrapolation.
    near, neighbor_energy = infinite_dipole(1)
    np.testing.assert_allclose(near, .01053, atol=.00002)
    np.testing.assert_allclose(neighbor_energy, 1/12, atol=1e-12)
    four, field_energy = infinite_dipole(4)
    assert 0 < four-neutrals[-1] < .002
    matched_limit = history_visibility(four, field_energy+2*.2*four)
    assert abs(matched-matched_limit) < .0002
    print(f"infinite box, separation 4: equal-gain clock visibility {matched_limit:.8f}")
    expected = 1/(32*np.pi)
    for distance in (4, 12, 36, 72):
        exponent, _ = infinite_dipole(distance)
        slope = (infinite_dipole(2*distance)[0]-exponent)/distance
        print(f"infinite volume, separation {distance}: exponent {exponent:.8f}, "
              f"secant slope {slope:.8f}")
    np.testing.assert_allclose(slope, expected, rtol=.001)
    print(f"analytic large-distance slope {expected:.8f}")


if __name__ == "__main__":
    main()
