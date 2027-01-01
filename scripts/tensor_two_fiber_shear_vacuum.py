"""Vacuum alignment and both shear responses on a square clock and rod lattice."""

from math import pi

import numpy as np
from scipy.special import roots_legendre
from scipy.integrate import quad, solve_ivp


def shape_stiffness(spacing, mass, area):
    angles = 2*pi*(np.arange(384) + .5)/384
    spatial = 2 - 2*np.cos(angles)
    denominator = (spacing*mass)**2 + spatial[:, None] + spatial[None, :]
    return area * (np.sin(angles)**2 / denominator).mean() / (6*pi*spacing**2)


def transfer_inertia(spacing, mass, area):
    # Sum time separations of the exact two-particle spectral correlator.
    # The transverse angle has already been integrated for either polarization.
    nodes, weights = roots_legendre(96)
    radial = (1 + nodes)/(1 - nodes)
    jacobian = 2/(1 - nodes)**2
    angle = pi*(nodes + 1)
    exponent = np.arccosh(1 + ((spacing*mass)**2 + (spacing*radial[:, None])**2
                               + 2 - 2*np.cos(angle)) / 2)
    ratio = np.exp(-2*exponent)
    time_moment = 2*ratio*(1 + ratio)/(1-ratio)**3 / (4*np.sinh(exponent)**2)
    return area*spacing**4/(4*pi) * (
        (weights*jacobian*radial**5) @ time_moment @ (weights/2))


def normalized_energy(inverses, mass, spacing, area):
    # Four by four periodic base. Its bipartite graph makes the walk determinant
    # an accurately evaluable log(1-lambda²) even far into the transverse UV.
    labels = np.arange(16).reshape(4, 4)
    ident = np.eye(16)
    adjacency = sum(ident[np.roll(labels, step, axis=ax).ravel()]
                    for ax in (0, 1) for step in (-1, 1))
    radial_nodes, radial_weights = roots_legendre(36)
    radii = (1+radial_nodes)/(1-radial_nodes)
    radial_measure = radial_weights * 2*radii/(1-radial_nodes)**2
    angles = 2*pi*(np.arange(72) + .5)/72
    directions = np.stack([np.cos(angles), np.sin(angles)], axis=1)
    norms = np.einsum("ki,nij,kj->kn", directions, inverses, directions)
    value = 0.0
    for r, measure in zip(radii, radial_measure):
        diagonal = 4 + spacing**2 * (mass**2 + r**2 * norms/area)
        factors = 1/np.sqrt(diagonal)
        adjacency_normalized = adjacency * factors[:, :, None] * factors[:, None, :]
        positive = np.linalg.eigvalsh(adjacency_normalized)[:, 8:]
        value += measure * np.log1p(-positive**2).sum(axis=1).mean()
    return value / (4*pi)


def check_shape_markers(profile):
    # An edge overlap is a Gram matrix even when areas and principal axes vary.
    copies = 3
    mean_extra = np.linspace(.3, 2.4, len(profile))
    inner = 2/np.sqrt(np.linalg.det(profile[:, None] + profile[None, :]))
    overlap = inner**copies * np.exp(
        -(mean_extra[:, None] + mean_extra[None, :])/2
        + np.sqrt(np.outer(mean_extra, mean_extra))*inner)
    eigenvalues = np.linalg.eigvalsh(overlap)
    assert eigenvalues[0] > -1e-12
    np.testing.assert_allclose(np.diag(overlap), 1, atol=1e-14)
    integrable_edge = 8*pi*quad(lambda t: t**(1-copies), 1, np.inf)[0]
    np.testing.assert_allclose(integrable_edge, 8*pi/(copies-2))
    strain, mean = .0001, 2.1
    log_inner = -np.log1p(2*np.sinh(strain/2)**2)
    kinetic = -2*(copies*log_inner + mean*np.expm1(log_inner))/strain**2
    np.testing.assert_allclose(kinetic, mean+copies, rtol=1e-8)
    print(f"Marker Gram minimum {eigenvalues[0]:.5g}; edge Haar majorant mass {integrable_edge:.8g}; "
          f"inertia per marker patch {kinetic:.8g}")


def check_area_response():
    angles = 2*pi*np.arange(128)/128
    area_vertex = -np.ones_like(angles)
    plus_vertex = -2*np.cos(2*angles)
    cross_vertex = -2*np.sin(2*angles)
    vertices = np.stack((area_vertex, plus_vertex, cross_vertex))
    np.testing.assert_allclose(vertices @ vertices.T/len(angles),
                               np.diag((1, 2, 2)), atol=1e-14)
    amplitude = .003
    def affine_evolution(u, state):
        shear_rate = amplitude*pi*np.sin(2*pi*u)
        return state[1], -state[0]*shear_rate**2
    solve = solve_ivp(affine_evolution, (0, 1), (1, 0), rtol=1e-11, atol=1e-15)
    assert solve.success
    slope = solve.y[1, -1]/amplitude**2
    np.testing.assert_allclose(slope, -pi*pi/2, rtol=1e-5)
    print(f"Einstein outgoing area-radius slope/amplitude² {slope:.9g}; "
          f"leading coefficient {-pi*pi/2:.9g}")


def main():
    spacing, mass = .83, 1.2
    check_area_response()
    for area in (0.7, 1.0, 1.6):
        static = shape_stiffness(spacing, mass, area)
        time = transfer_inertia(spacing, mass, area)
        np.testing.assert_allclose(static, time, rtol=2e-12)
        print(f"area {area:.1f}: static stiffness/k² {static:.10g}, real-time inertia {time:.10g}")
    uniform = np.tile(np.eye(2), (16, 1, 1))
    profile = []
    for n in range(16):
        angle, squeeze = .4*n, .35*np.cos(.8*n)
        rot = np.array([[np.cos(angle), -np.sin(angle)], [np.sin(angle), np.cos(angle)]])
        profile.append(rot @ np.diag(np.exp([2*squeeze, -2*squeeze])) @ rot.T)
    profile = np.array(profile)
    check_shape_markers(profile)
    base = normalized_energy(uniform, mass, spacing, 1)
    distorted = normalized_energy(profile, mass, spacing, 1)
    congruence = np.array([[1, .3], [0, 1]])
    reshaped = normalized_energy(congruence.T @ profile @ congruence, mass, spacing, 1)
    expanded = normalized_energy(profile, mass, spacing, 1.6)
    assert base < distorted < 0
    np.testing.assert_allclose(reshaped, distorted, atol=2e-11)
    np.testing.assert_allclose(expanded, 1.6*distorted, atol=2e-11)
    print(f"Uniform vacuum {base:.10g}, varying noncommuting shapes {distorted:.10g}, "
          f"global shape transformation error {abs(reshaped-distorted):.2g}")


if __name__ == "__main__":
    main()
