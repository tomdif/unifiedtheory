"""Ordinary vacuum energy of two transports sharing one five-state register."""
import numpy as np
from scipy.linalg import eigh, null_space
from scipy.special import ndtri
from scipy.stats import qmc

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions
from tensor_packet_oblique_spring import compact_average, phase_average, strain
from tensor_packet_rotation_force import AXES, EPS, adj, mul, pin_at, quat
from tensor_packet_band_rotation_bias import force_matrix


def shared_pin(first, second, spacing, gain):
    gap = spacing**-4 + 8 * gain * spacing
    weight = 2 * gain * spacing / gap
    vectors = []
    for path in (first, second):
        tag = np.full_like(path[..., :1], np.sqrt(1 - weight))
        vectors.append(np.concatenate((tag, np.sqrt(weight) * path), axis=-1))
    u, v = vectors
    matrix = gap * (2 * np.eye(5) - u[..., :, None] * u[..., None, :]
                    - v[..., :, None] * v[..., None, :])
    return matrix, u, v


def check_spectrum_and_gauge():
    rng = np.random.default_rng(1977)
    def rotations():
        quaternions = rng.normal(size=(30, 4))
        return quaternions / np.linalg.norm(quaternions, axis=-1, keepdims=True)

    left, right, middle_a, middle_b = [rotations() for _ in range(4)]
    edge, upper, side, lower = [rotations() for _ in range(4)]
    first, second = mul(edge, upper), mul(side, lower)
    def transform(link, start, end):
        return mul(mul(start, link), adj(end))
    transformed_first = mul(transform(edge, left, middle_a), transform(upper, middle_a, right))
    transformed_second = mul(transform(side, left, middle_b), transform(lower, middle_b, right))
    levels = []
    for u, v in ((first, second), (transformed_first, transformed_second),
                 (first, -first), (first, first)):
        a, gain = .48, 1.7
        matrix, tag_u, tag_v = shared_pin(u, v, a, gain)
        spectrum = np.linalg.eigvalsh(matrix)
        expected = gain * a * np.sum((u - v)**2, axis=-1)
        np.testing.assert_allclose(spectrum[:, 0], expected, atol=4e-14)
        gap = a**-4 + 8 * gain * a
        overlap = np.sum(tag_u * tag_v, axis=-1)
        np.testing.assert_allclose(spectrum[:, 1] - spectrum[:, 0], 2 * gap * overlap,
                                   atol=5e-14)
        levels.append(spectrum)
    np.testing.assert_allclose(levels[0], levels[1], atol=5e-14)
    print("Four independently gauged endpoints, antipodal paths and coincident paths pass.")


def measured_density(_coframe, _lapse, a, links):
    density = 0.
    for i, j, _ in AXES:
        first = mul(links[0][..., i, :], links[1+i][..., j, :])
        second = mul(links[0][..., j, :], links[1+j][..., i, :])
        matrix, _, _ = shared_pin(first, second, a, 1.)
        density += np.linalg.eigvalsh(matrix)[..., 0] / a**3
    return density


def wilson_spring(q, shape):
    difference = np.exp(1j*q) - 1
    source = np.einsum('ijk,j,kl->il', EPS, 1-np.exp(-1j*q), shape)
    rotation = source.T
    curls = [difference[i]*rotation[j] - difference[j]*rotation[i] for i, j, _ in AXES]
    return np.sum(np.abs(curls)**2)/2


def check_native_waves():
    constraint = symbol_functions(stencil_symbols()[0])
    rng = np.random.default_rng(314)
    ratios = []
    for j, q in enumerate([np.pi*np.array([1., 1., 0.]), *rng.uniform(-np.pi, np.pi, (100, 3))]):
        basis = null_space(constraint(q)[2])
        ell = np.sum(np.abs(np.exp(1j*q)-1)**2)
        shapes = [strain(col) for col in basis.T]
        if j < 4:
            shape = (shapes[0] + 1j*shapes[1])/np.sqrt(2)
            def extracted(h):
                return 4*.55**2*compact_average(q, shape, .55, h, measured_density)/h**2
            observed = (4*extracted(.004) - extracted(.008))/3
            expected = wilson_spring(q, shape)
            np.testing.assert_allclose(observed, expected, rtol=8e-8, atol=1.2e-8)
        def stiffness(shape):
            return phase_average(q, shape, .1, -(.1**3)) + wilson_spring(q, shape)
        p, c = (stiffness(shape) for shape in shapes)
        s, t = shapes
        off = (stiffness(s+t)-p-c - 1j*(stiffness(s+1j*t)-p-c))/2
        ratios.append(np.linalg.eigvalsh([[p, off], [off.conjugate(), c]])[0]/ell)
    print(f"At unit gain, minimum ordinary spring/Laplacian on 101 sampled momenta: {min(ratios):.7f}")


def check_time_evolution():
    for n in (4, 7, 12):
        a, time, gain = 1/n, .73, 1.
        u = np.array([1., 0., 0., 0.])
        v = quat(np.array([2*a*a, 0., 0.]), 1.)
        matrix, tag_u, tag_v = shared_pin(u, v, a, gain)
        ground = tag_u + tag_v
        ground /= np.linalg.norm(ground)
        energy = gain*a*np.sum((u-v)**2)
        # Common left quaternion rotation, with speed a, in a rotating frame.
        generator = np.zeros((5, 5))
        generator[2, 1] = generator[4, 3] = a
        generator -= generator.T.copy()
        levels, states = eigh(matrix-1j*generator)
        evolved = states @ (np.exp(-1j*time*levels) * (states.conj().T @ ground))
        mismatch = np.linalg.norm(evolved - np.exp(-1j*time*energy)*ground)
        bound = time * np.linalg.norm(generator@ground)
        assert mismatch <= bound + 2e-12
        print(f"n={n}: joint tracking error at most {n**3*mismatch:.3g}, "
              f"integrated additional ground energy {n**3*energy:.7f}")


def check_native_rotation_width():
    # Each square samples independent rotations at its three distinct vertices.
    normals = ndtri(qmc.Sobol(27, scramble=True, seed=1789).random_base2(15))
    normals = normals.reshape(-1, 3, 9)
    gain = .8
    for shear in (0., .4):
        axes = np.exp([shear, -shear, 0.])
        coframe = np.diag(axes)
        vals, vecs = eigh(force_matrix(coframe))
        root = (vecs / np.sqrt(np.abs(vals))) @ vecs.T
        positive_root = np.roots([1., 0., -axes@axes, -2.]).real.max()
        trace = 2*np.sum(1/axes) + 2/positive_root + (axes@axes)/2
        np.testing.assert_allclose(np.sum(root**2), trace, atol=3e-14)
        rotations = (normals @ root).reshape(-1, 3, 3, 3)
        def read_native(a):
            total = 0.
            signed = 0.
            for sign in (-1., 1.):
                links = quat(sign*rotations, a)
                for i, j, k in AXES:
                    first = mul(links[:, 0, i], links[:, 1, j])
                    second = mul(links[:, 0, j], links[:, 2, i])
                    mismatch = first-second
                    total += gain*np.mean(np.sum(mismatch**2, axis=1))/(2*a*a)
                    loop = mul(first, adj(second))
                    increment = np.expm1(-(1-loop[:, 0])*(1+axes[k]**2)
                                          - 2j*loop[:, k+1]*axes[k])
                    signed -= increment.imag.mean()/(2*a*a)
            return np.array([total, signed])
        extrapolated = (4*read_native(.03)-read_native(.06))/3
        expected = [gain*trace, .25]
        np.testing.assert_allclose(extrapolated, expected, atol=.006)
        print(f"Fixed-width rods at shear {shear:.1f}: Wilson {extrapolated[0]:.4f} "
              f"(limit {expected[0]:.4f}), odd curvature {extrapolated[1]:.4f} (limit .25)")


def check_shape_independent_width():
    samples = qmc.Sobol(39, scramble=True, seed=4949).random_base2(14)
    positions = 2*np.pi*samples[:, :3]
    noise = ndtri(samples[:, 3:]).reshape(-1, 4, 3, 3)
    offsets = np.vstack((np.zeros(3), np.eye(3)))
    def contributions(links, coframe):
        wilson, signed = 0., 0.
        for i, j, k in AXES:
            first = mul(links[:, 0, i], links[:, 1+i, j])
            second = mul(links[:, 0, j], links[:, 1+j, i])
            loop = mul(first, adj(second))
            rod = coframe[:, k]
            overlap = np.expm1(-(1-loop[:, 0])*(1+np.sum(rod**2, axis=-1))
                               -2j*np.sum(loop[:, 1:]*rod, axis=-1))
            wilson += np.mean(np.sum((first-second)**2, axis=-1))
            signed -= np.mean(overlap.imag)
        return np.array([wilson, signed])
    for a in (.12, .06, .03):
        pins = [pin_at(positions+a*offset, a, np.zeros((len(positions), 9)))
                for offset in offsets]
        mean = np.stack([pin[0] for pin in pins], axis=1)
        coframe = pins[0][2]
        baseline = contributions(quat(mean, a), coframe)
        noisy = sum(contributions(quat(mean+sign*noise, a), coframe)
                    for sign in (-1, 1))/2
        bias = (noisy-baseline)/a**2
        print(f"Isotropic rotation width on a smooth varying coframe at a={a}: "
              f"Wilson bias {bias[0]:.5f}, odd curvature bias {bias[1]:.5f}")
    np.testing.assert_allclose(bias, [9., 0.], atol=.025)


if __name__ == '__main__':
    check_spectrum_and_gauge()
    check_native_waves()
    check_time_evolution()
    check_native_rotation_width()
    check_shape_independent_width()
