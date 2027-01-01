"""Finite-momentum heat response of a two-base, two-fiber Gaussian vacuum.

Use proper-time units, tau=1. Integrate over internal base and fiber momenta
in the second Duhamel variation. The carrier is a real scalar with fiber
dispersion y and microscopic base kinetic density Z=A**b.
"""
from math import exp, pi, sqrt
import numpy as np
from numpy.polynomial.hermite import hermgauss
from numpy.polynomial.laguerre import laggauss
from numpy.polynomial.legendre import leggauss


def nodes_on_unit_interval(order):
    nodes, weights = leggauss(order)
    return (1 + nodes) / 2, weights / 2


def measured_variations(x, b, dilation, shear):
    """Return raw shape/area Hessian and mixed base/Weyl--area Hessian.

    Both are in units of the unperturbed heat trace per unit volume. An
    x-independent shape/area seagull cancels in the reported difference.
    """
    k = sqrt(x)
    v_nodes, v_weights = nodes_on_unit_interval(16)
    l_nodes, l_weights = hermgauss(5)
    base_x, base_z = np.meshgrid(l_nodes, l_nodes, indexing="ij")
    base_weights = np.outer(l_weights, l_weights) / pi
    y, radial_weights = laggauss(9)
    angles = 2 * pi * np.arange(32) / 32
    normals = np.array([np.cos(angles), np.sin(angles)])
    angular_shear = np.sum(normals * (shear @ normals), axis=0)
    # E_Z contributes b*Delta ln(A)/2 to the first-order vertex.
    shape_vertex = -(y[:, None] * (dilation + angular_shear)
                     + b * dilation * x / 2)
    area_vertex = -(y + b * x / 2)
    second_shape = float(radial_weights @ np.mean(shape_vertex**2, axis=1))
    first_area = float(radial_weights @ area_vertex)
    diffusivity = 0.0
    mixed = 0.0
    for v, weight in zip(v_nodes, v_weights):
        bridge = exp(-x * v * (1 - v))
        # Derivative of e^{-omega} (-Delta) e^{-omega} in flat measure.
        weyl_vertex = -(2 * base_x**2 + (base_z - v*k)**2
                        + (base_z + (1-v)*k)**2)
        diffusivity += weight * bridge * second_shape
        mixed += weight * bridge * first_area * np.sum(base_weights * weyl_vertex)
    return np.array([diffusivity - (b * dilation)**2 * x / 2, mixed - b * x])


def closed_variations(x, b, dilation, shear):
    v, weights = nodes_on_unit_interval(24)
    bridge = np.exp(-x * v * (1 - v))
    f = weights @ bridge
    power = dilation**2 + np.trace(shear @ shear)/4
    shape = (2*power*(f-1) + dilation**2 *
             (b*x*f + b*b*x*x*f/4 - b*b*x/2))
    mixed = (1+b*x/2)*(weights @ ((2+x*(1-2*v*(1-v)))*bridge))-2-b*x
    return np.array([shape, mixed])


def passive_shell(b):
    # Leading cutoff coefficient times 64*pi**2.
    z, weights = leggauss(12)
    return weights @ (b - (1-z*z)/2)**2 / 2


def main():
    shear = np.array([[0.35, -0.65], [-0.65, -0.35]])
    dilation = 0.8
    for b in (-0.4, 0.0, 1/3, 1.0, 1.7):
        zero = measured_variations(0, b, dilation, shear)
        for x in (0.002, 0.22, 1.31):
            direct = measured_variations(x, b, dilation, shear)-zero
            np.testing.assert_allclose(direct, closed_variations(
                x, b, dilation, shear), atol=5e-13, rtol=2e-12)
        x = 1e-3
        def difference(s):
            return (measured_variations(s, b, dilation, shear)-zero)/s
        slope = 2*difference(x/2) - difference(x)
        target = np.array([(1/6-(b-1)**2/2)*dilation**2
                           - np.trace(shear @ shear)/12, 1/3])
        np.testing.assert_allclose(slope, target, atol=3e-8)
        np.testing.assert_allclose(passive_shell(b), (b-1/3)**2+1/45)
        print(f"b={b:6.3f}  heat strain={slope[0]: .8f}  "
              f"heat Weyl-area={slope[1]:.8f}  canonical area={passive_shell(b):.8f}")
    print("Finite-momentum Duhamel identities, both gradient slopes, and oscillator shell pass.")


if __name__ == "__main__":
    main()
