"""Coherent integration over the four flat positions of a common Regge refinement."""

import numpy as np
from scipy.special import ndtri
from scipy.stats import binom, qmc

from tensor_regge_stationary_star_continuation import CROSS, FLAT, SECTION, STAR


def boundary_vertices():
    angles = 2*np.pi*np.arange(3)/3
    triangle = np.column_stack((np.cos(angles), np.sin(angles)))
    vertices = np.zeros((6, 4))
    vertices[:3, :2] = triangle
    vertices[3:, 2:] = np.sqrt(2)*triangle
    return vertices


VERTICES = boundary_vertices()
DIRECTIONS = np.zeros((21, 3))
DIRECTIONS[:15, 0] = CROSS
DIRECTIONS[15:, 1:] = SECTION


def shape_response(position):
    radial = np.sum((VERTICES-position)**2, axis=1)
    squared = np.r_[FLAT, radial]
    # Only three directional second derivatives of the original action are needed.
    columns = []
    for vector in DIRECTIONS.T:
        momentum = STAR.evaluate(squared + (1e-19j)*vector)[1]
        columns.append(DIRECTIONS.T @ (momentum.imag / 1e-19))
    hessian = np.column_stack(columns)
    np.testing.assert_allclose(hessian, hessian.T, atol=5e-12)
    heights = hessian[1:, 1:]
    sign, logdet = np.linalg.slogdet(heights)
    assert sign == -1
    mixed = hessian[0, 1:]
    coefficient = (hessian[0, 0] - mixed @ np.linalg.solve(heights, mixed))/2
    return coefficient, np.exp(-logdet/2)



def spin_vacuum_check(curvatures, time):
    """Exact four-block spin-vacuum readout for the quadratic insertion phase."""
    reference = abs(1/np.prod(1+1j*time*curvatures))
    errors = []
    for copies in (4, 16, 64, 256):
        outcomes = np.arange(copies+1)
        measured = (2*outcomes-copies)/np.sqrt(copies)
        probability = binom.pmf(outcomes, copies, .5)
        block = np.exp(-.5j*time*np.outer(curvatures, measured**2)) @ probability
        visibility = abs(np.prod(block**2))
        errors.append(abs(visibility-reference))
        print(f"Cells per block {copies:3d}, exact quadratic overlap {visibility:.7f}")
    assert all(fine < coarse for coarse, fine in zip(errors, errors[1:]))
    assert errors[-1] < .001

def run():
    reference, _ = shape_response(np.zeros(4))
    curvatures = np.array([81/98, 324/98])
    for i, value in enumerate(curvatures):
        direction = np.eye(4)[2*i]
        width = 1e-3
        upper, _ = shape_response(width*direction)
        lower, _ = shape_response(-width*direction)
        np.testing.assert_allclose((upper+lower-2*reference)/width**2, -value, rtol=2e-5)
    # A fixed quadrature sample is reused at each width; comparison at the same
    # nodes distinguishes geometric error from Gaussian integration error.
    gaussian = ndtri(qmc.Sobol(d=4, scramble=True, seed=21).random_base2(10))
    scaled_time = .25
    spin_vacuum_check(curvatures, scaled_time)
    axes = np.repeat(curvatures, 2)
    gaussian_phase = np.exp(-.5j*scaled_time*(gaussian**2 @ axes))
    ideal = abs(1/np.prod(1+1j*scaled_time*curvatures))
    print(f"Limiting Gaussian overlap {ideal:.7f}; quadrature {abs(gaussian_phase.mean()):.7f}")
    assert abs(abs(gaussian_phase.mean())-ideal) < .005
    errors = []
    for width in (.030, .015, .0075):
        response = np.array([shape_response(width*probe) for probe in gaussian])
        coefficient, jacobian = response.T
        phase = np.exp(1j*scaled_time*(coefficient-reference)/width**2)
        visibility = abs(np.average(phase, weights=jacobian))
        errors.append(abs(visibility-abs(gaussian_phase.mean())))
        print(f"Width {width:.4f}, star overlap {visibility:.7f}, "
              f"same-node difference {errors[-1]:.7f}")
        assert visibility < .99
    assert errors[-1] < errors[0] and errors[-1] < .003


if __name__ == "__main__":
    run()
