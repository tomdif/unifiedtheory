"""Independent finite checks for exterior plaquette prediction and contour signs."""

import numpy as np
from scipy.special import ive, kve, sici


def free_prediction_variance(radius):
    """One-color curl of two independent 4D lattice Gaussian potentials.

    Conditioning the potentials outside a cube gives the Dirichlet Green
    function inside. In infinite volume the unconditional curl variance is 1/2.
    """
    side = 2*radius + 1
    modes = np.arange(1, side+1)
    momenta = np.pi * modes / (side+1)
    levels = 4*np.sin(momenta/2)**2
    center_amplitude = np.sin(np.pi*modes/2)
    diff = np.sin((radius+2)*momenta) - center_amplitude
    diff_weights = (2/(side+1))*diff**2
    # The center has zero amplitude in every even mode on the other three axes.
    odd_levels = levels[::2]
    remainder = (odd_levels[:, None, None]+odd_levels[None, :, None]
                 +odd_levels[None, None, :])
    dirichlet_variance = 2*(2/(side+1))**3 * sum(
        weight*np.sum(1/(level+remainder)) for level, weight in zip(levels, diff_weights))
    return 0.5-dirichlet_variance


def check_shell_scaling():
    radii = np.array([6, 12, 24, 48])
    variances = np.array([free_prediction_variance(r) for r in radii])
    assert np.all(variances > 0)
    assert np.all(variances[1:] < variances[:-1])
    scaled = variances * (radii+1)**4
    np.testing.assert_allclose(scaled[-2:], scaled[-1], rtol=0.02)
    powers = np.log(variances[:-1]/variances[1:])/np.log((radii[1:]+1)/(radii[:-1]+1))
    np.testing.assert_allclose(powers[-1], 4, atol=0.035)
    print("Dirichlet Gaussian curl predictor powers:", np.round(powers, 4))


def relative_face_sigma(side):
    """Relative exact-form projector on a centered 12-face of an even cube."""
    modes = np.arange(side)
    levels = 4*np.sin(np.pi*modes/(2*side))**2
    edge_weights = (2/side)*np.cos(np.pi*modes*(side/2+0.5)/side)**2
    edge_weights[0] = 1/side
    numerator = levels[:, None]+levels[None, :]
    face_weight = edge_weights[:, None]*edge_weights[None, :]
    # At the central vertex, only odd sine modes in directions 3,4 contribute.
    vertex_levels = levels[1::2]
    denominator_extra = vertex_levels[:, None]+vertex_levels[None, :]
    diagonal = (2/side)**2 * sum(np.sum(face_weight*numerator/(numerator+extra))
                                  for extra in denominator_extra.ravel())
    return 0.5-diagonal


def continuum_image_sum(cutoff):
    """Grouped, signed images of the 12-to-12 projector from equation (10)."""
    grid = np.arange(-cutoff, cutoff+1)
    k = np.meshgrid(grid, grid, grid, grid, indexing="ij", sparse=True)
    result = np.zeros([len(grid)]*4)
    for mask in np.ndindex(2, 2, 2, 2):
        squared = [(2*axis+shift)**2 for axis, shift in zip(k, mask)]
        norm_sq = sum(squared)
        inverse = np.divide(1.0, norm_sq, out=np.zeros_like(result), where=norm_sq>0)
        coefficient = (1-2*(squared[0]+squared[1])*inverse)*inverse**2/np.pi**2
        result -= (-1)**(mask[2]+mask[3])*coefficient
    return np.sum(result)


def check_relative_cube_constant():
    sides = (12, 24, 48)
    values = [side**4 * relative_face_sigma(side) for side in sides]
    images = continuum_image_sum(9)
    assert images > 0
    np.testing.assert_allclose(values[-1], images, rtol=0.012)
    assert abs(values[-1]-images) < abs(values[0]-images)
    print("Relative cubical spectral constants:", np.round(values, 6),
          f"grouped continuum images: {images:.6f}")


def check_physical_radius_crossover():
    def log_variance(radius, mass):
        z = radius*mass
        return (4*np.log(mass)-np.log(16*np.pi**2)+np.log(kve(2, z))
                -np.log(ive(2, z))-2*z)

    radius = 0.67
    small_mass = 1e-4
    np.testing.assert_allclose(np.exp(log_variance(radius, small_mass)),
                               1/(np.pi**2*radius**4), rtol=5e-8)
    mass = 0.8
    large_radius = 180
    rate = log_variance(large_radius, mass)-log_variance(large_radius+1, mass)
    np.testing.assert_allclose(rate, 2*mass, rtol=0.001)
    print(f"Massive Gaussian fixed-thickness shell rate at R={large_radius}: {rate:.6f}")


def entire_sign(z):
    # Primitive of (sin z/z)^2 taking value zero at the origin.
    si, _ = sici(2*z)
    return (2/np.pi)*(si - np.sin(z)**2/z)


def check_holomorphic_sign():
    real_grid = np.linspace(-12, 12, 219) + 0.001
    real_signs = entire_sign(real_grid)
    assert np.max(abs(real_signs)) <= 1
    assert np.min(real_grid * real_signs) >= 0
    assert np.min(np.diff(real_signs)) >= -1e-12
    for height in (-1, -0.2, 0, 0.35, 1.2):
        assert np.max(abs(entire_sign(real_grid+1j*height))) <= np.exp(2*abs(height))

    # Check the weighted period itself is unchanged on a nonlinear complex cycle.
    grid = 2*np.pi*(np.arange(4096)+0.5)/4096
    integrals = []
    for amplitude in (0, 0.16, 0.31):
        angle = grid+1j*amplitude*np.sin(2*grid+0.27)
        derivative = 1+2j*amplitude*np.cos(2*grid+0.27)
        source = 0.5+np.cos(angle)
        twisted = np.exp(np.cos(angle))*source*entire_sign(source)*derivative
        integrals.append(np.mean(twisted))
    np.testing.assert_allclose(integrals, integrals[0], rtol=1e-12, atol=1e-12)
    print(f"Sign-witness period on three circle contours: {integrals[0].real:.8f}")


if __name__ == "__main__":
    check_shell_scaling()
    check_relative_cube_constant()
    check_physical_radius_crossover()
    check_holomorphic_sign()
