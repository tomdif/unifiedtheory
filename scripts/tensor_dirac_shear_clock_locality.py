"""A mobile Dirac clock measuring finite-range regularizations of the shear vertex."""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.linalg import solve


def panels(edges, degree):
    nodes, weights = leggauss(degree)
    points = []
    measures = []
    for left, right in zip(edges, edges[1:]):
        points.append((left + right + (right - left) * nodes) / 2)
        measures.append((right - left) * weights / 2)
    return np.concatenate(points), np.concatenate(measures)


def windowed_inertia(length, degree=10):
    # Physical mass and clock speed are one; a=L^-2. The shape of one
    # cartesian factor is the square of sin(L x)/(L sin x), of degree 2L-2.
    am = 1 / length**2
    angular_edges = list(np.arange(0, length / 2) * np.pi / length) + [np.pi / 2]
    edge = am / 4
    while edge < np.pi / length:
        angular_edges.append(edge)
        edge *= 2
    angles, weights = panels(np.unique(angular_edges), degree)
    sine2 = np.sin(angles)**2
    window2 = (np.sin(length * angles) / (length * np.sin(angles)))**4
    weights *= 2 / np.pi * window2

    # The zone integral of (s_x²+s_y²)W²/(s²+am²)^(3/2) factorizes at
    # each Schwinger parameter. Use u=log(sqrt(t)) over the entire nodal range.
    low, high = -17., np.log(9 / am)
    u, du = panels(np.linspace(low, high, int(np.ceil(high - low)) + 1), degree)
    t = np.exp(2 * u)
    heat = np.exp(-t[:, None] * sine2[None, :])
    base = heat @ weights
    derivative = heat @ (weights * sine2)
    integrand = (8 / np.sqrt(np.pi) * np.exp(3*u - t*am**2)
                 * derivative * base**2)
    return du @ integrand


def range_check():
    scaled = []
    for length in (4, 8, 16, 32, 64, 128):
        dimensionless = windowed_inertia(length)
        sharp = length**2 * dimensionless
        physical = length**4 * dimensionless
        scaled.append(sharp)
        print(f"L={length:3}  L²a² I={sharp:.9f}, I={physical:.5f}, "
              f"static-strength × speed² (unit clock)={1/physical:.8f}")
    assert scaled[-1] > .01
    assert abs(scaled[-1] / scaled[-2] - 1) < .006
    np.testing.assert_allclose(windowed_inertia(64, 14), windowed_inertia(64),
                               rtol=1e-7)


def relaxed_clock_check():
    # Four statically relaxing gapped coordinates, with positive spectral inertia.
    rng = np.random.default_rng(821)
    bare = rng.normal(size=(5, 5))
    static = bare.T @ bare + np.eye(5)
    tangent = np.r_[1, -solve(static[1:, 1:], static[1:, 0], assume_a="pos")]
    vertices = rng.normal(size=(9, 5))
    inertia = vertices.T @ vertices
    gaps = np.linspace(.3, 2., len(vertices))

    def effective(nu2):
        dressed = static + nu2 * vertices.T @ ((gaps**2 / (gaps**2 + nu2))[:, None]
                                                * vertices)
        return dressed[0, 0] - dressed[0, 1:] @ solve(
            dressed[1:, 1:], dressed[1:, 0], assume_a="pos")

    t = .00001
    numerical = (-3 * effective(0) + 4 * effective(t) - effective(2*t)) / (2*t)
    predicted = tangent @ inertia @ tangent
    np.testing.assert_allclose(numerical, predicted, rtol=2e-8)
    print(f"Relaxed-clock inertia: direct {numerical:.8f}, tangent {predicted:.8f}")


if __name__ == "__main__":
    range_check()
    relaxed_clock_check()
