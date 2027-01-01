"""Positive clock band at its upper edge, overlapping advances, and chiral constraints."""
from collections import defaultdict
from itertools import combinations

import numpy as np


def passive_jacobi_test():
    rng = np.random.default_rng(817)
    factor = rng.normal(size=(5, 5))
    metric = factor.T@factor + .4*np.eye(5)
    velocity = rng.normal(size=5)
    length = np.sqrt(velocity@metric@velocity)
    support_hessian = metric/length - np.outer(metric@velocity, metric@velocity)/length**3
    eig = np.linalg.eigvalsh(support_hessian)
    assert abs(eig[0]) < 1e-12 and eig[1] > 1e-2
    print(f"Positive Jacobi Hessian eigenvalue interval [{eig[0]:.2g}, {eig[-1]:.4f}]")


def local_clock_bracket(n, delta):
    a = 2*np.pi/n
    x = a*np.arange(n)
    # Rows are clock, stretched rod, and two transverse polarizations.
    q = np.stack([.4*np.sin(x), .12*np.cos(2*x), .32*np.sin(2*x), .2*np.cos(x)])
    p = np.stack([1+.22*np.sin(2*x), .14*np.cos(x), .27*np.sin(x), .24*np.cos(2*x)])
    strain = (np.roll(q, -1, axis=1)-q)/a
    strain[1] += 1.3
    lapse = 1+.3*np.cos(2*x)
    other = np.sin(x)+.4*np.sin(2*x)
    dp, dq = p.copy(), strain.copy()
    dp[0] = -np.sin(delta*p[0])/delta
    dq[0] = -np.sin(delta*strain[0])/delta

    def gradient(weight):
        face = weight*dq
        return np.roll(face, 1, axis=1)-face, a*weight*dp

    qn, pn = gradient(lapse)
    qm, pm = gradient(other)
    bracket = np.sum(qn*pm-pn*qm)/a
    face_lapse = lapse*np.roll(other, -1)-other*np.roll(lapse, -1)
    flux = np.sum(np.roll(dp, -1, axis=1)*dq, axis=0)
    np.testing.assert_allclose(bracket, face_lapse@flux, atol=1e-12)
    spatial_shift = lapse*(np.cos(x)+.8*np.cos(2*x))+.6*np.sin(2*x)*other
    derivative = np.stack([.4*np.cos(x), 1.3-.24*np.sin(2*x),
                           .64*np.cos(2*x), -.2*np.sin(x)])
    target = a*spatial_shift@np.sum(p*derivative, axis=0)
    return bracket, target


def chiral_pair_norm(m):
    # Build the full vector L_(-m)|0> in the normalized two-particle Fock basis.
    amplitudes = defaultdict(float)
    for k in range(1, m):
        l = m-k
        amplitudes[tuple(sorted((k, l)))] += .5*np.sqrt(k*l*(2 if k == l else 1))
    return sum(v*v for v in amplitudes.values())


def brane_bracket(n, delta):
    a = 2*np.pi/n
    x, y, z = np.meshgrid(*(3*[a*np.arange(n)]), indexing='ij')
    values = np.stack([.2*np.sin(x+z), .16*np.cos(y), .1*np.cos(z-x),
                       .12*np.sin(x+y), .13*np.sin(y+z), .09*np.cos(x-z)], axis=-1)
    momenta = np.stack([1+.06*np.cos(x), .2+.4*np.cos(x), .15*np.sin(y),
                        .08*np.cos(z), .24*np.cos(y+z), .14*np.sin(x-z)], axis=-1)
    lapse, other = 1+.2*np.sin(x-y), np.sin(x)+.2*np.cos(y+z)
    def difference(value, j):
        return (np.roll(value, -1, j)-np.roll(value, 1, j))/(2*a)
    gradients = np.stack([difference(values, j) for j in range(3)], axis=-2)
    for j in range(3):
        gradients[..., j, j+1] += 1.  # stretched, winding rods
    normal_velocity = momenta.copy()
    normal_velocity[..., 0] = -np.sin(delta*momenta[..., 0])/delta
    stress = np.zeros_like(gradients)
    for j, k, l in combinations(range(6), 3):
        u, v, w = (gradients[..., d] for d in (j, k, l))
        vu = np.cross(v, w)
        minor = np.sum(u*vu, axis=-1)
        force = -np.sin(delta*minor)/delta if j == 0 else minor
        for component, cof in ((j, vu), (k, np.cross(w, u)), (l, np.cross(u, v))):
            stress[..., component] += force[..., None]*cof
    def displacement_variation(weight):
        return -sum(difference(weight[..., None]*stress[..., j, :], j)
                    for j in range(3))
    measured = a**3*np.sum(normal_velocity*(other[..., None]*displacement_variation(lapse)
                                            - lapse[..., None]*displacement_variation(other)))

    metric = (gradients*np.array([-1, 1, 1, 1, 1, 1]))@np.swapaxes(gradients, -1, -2)
    assert np.linalg.eigvalsh(metric).min() > .4
    cofactor = np.linalg.det(metric)[..., None, None]*np.linalg.inv(metric)
    lapse_gradient = np.stack([lapse*difference(other, j)-other*difference(lapse, j)
                               for j in range(3)], axis=-1)
    transport = np.einsum('...ij,...j->...i', cofactor, lapse_gradient)
    momentum_constraint = np.einsum('...is,...s->...i', gradients, momenta)
    geometric = a**3*np.sum(momentum_constraint*transport)
    return measured, geometric


def circular_section_test():
    rng = np.random.default_rng(231)
    matrices = rng.normal(size=(2, 3, 3))
    matrices = matrices+matrices.transpose(0, 2, 1)
    (lo, mid, hi), basis = np.linalg.eigh(matrices[0])
    v = (np.sqrt((hi-mid)/(hi-lo))*basis[:, 0]
         + np.sqrt((mid-lo)/(hi-lo))*basis[:, 2])
    plane = np.stack([basis[:, 1], v], axis=1)
    readout = plane.T@matrices@plane
    polarizations = np.stack([readout[:, 0, 0]-readout[:, 1, 1],
                              2*readout[:, 0, 1]])
    singular = np.linalg.svd(polarizations, compute_uv=False)
    assert singular[0] > .1 and singular[1] < 1e-13
    print(f"Two-normal TT readout singular values {singular}")
    four = [np.diag([1., -1., 0.])/np.sqrt(2)]
    axes = np.eye(3)
    for i, j in combinations(range(3), 2):
        four.append((np.outer(axes[i], axes[j])+np.outer(axes[j], axes[i]))/np.sqrt(2))
    worst = 1.
    for n in np.vstack((axes, rng.normal(size=(500, 3)))):
        n = n/np.linalg.norm(n)
        u = np.cross(n, axes[np.argmin(abs(n))])
        u /= np.linalg.norm(u)
        v = np.cross(n, u)
        screen = np.stack([np.outer(u, u)-np.outer(v, v), np.outer(u, v)+np.outer(v, u)])
        response = np.einsum('aij,bij->ab', screen/np.sqrt(2), four)
        worst = min(worst, np.linalg.svd(response, compute_uv=False)[-1])
    np.testing.assert_allclose(worst, .5)
    print(f"Four-normal worst observed TT singular value {worst:.8f}")


def main():
    passive_jacobi_test()
    for n, delta in ((64, .3), (128, .15), (256, .075), (512, .0375)):
        bracket, shift = local_clock_bracket(n, delta)
        print(f"{n:3d} sites, bandwidth step={delta:.4f}: bracket={bracket:.7f}, "
              f"spatial shift={shift:.7f}, error={abs(bracket-shift):.6f}")
    assert abs(bracket-shift) < .02 and abs(shift) > .5

    ell = 1.4
    transverse_p = np.array([.19, -.24])
    transverse_d = np.array([.32, .14])
    rod_p = -transverse_p@transverse_d/ell
    clock_p = np.sqrt(ell**2 + transverse_p@transverse_p
                      + transverse_d@transverse_d + rod_p**2)
    kinetic_constraint = (-clock_p**2 + ell**2 + transverse_p@transverse_p
                          + transverse_d@transverse_d + rod_p**2)/2
    shift_constraint = ell*rod_p + transverse_p@transverse_d
    np.testing.assert_allclose([kinetic_constraint, shift_constraint], 0, atol=1e-15)
    delta = .2
    exact_p = 2*np.arcsin(delta*clock_p/2)/delta
    np.testing.assert_allclose(2*np.sin(delta*exact_p/2)**2/delta**2,
                               clock_p**2/2, atol=1e-14)
    print(f"Gauge-fixed two-wave clock momentum {clock_p:.8f}; finite band {exact_p:.8f}")

    for m in (2, 3, 4, 5):
        anomalous = 2*(3-1)*chiral_pair_norm(m)
        np.testing.assert_allclose(anomalous, (m**3-m)/3)
        print(f"m={m}, central vacuum matrix element {anomalous:g}")

    errors = []
    for n, delta in ((8, .3), (16, .15), (32, .075)):
        measured, geometric = brane_bracket(n, delta)
        errors.append(abs(measured-geometric))
        print(f"3D {n}³: local bracket={measured:.7f}  cofactor shift={geometric:.7f}, "
              f"error={errors[-1]:.6f}")
    assert errors[-1] < .15*errors[0] and abs(geometric) > 1
    circular_section_test()


if __name__ == "__main__":
    main()
