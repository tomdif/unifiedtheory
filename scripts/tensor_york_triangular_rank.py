"""Exact leading curvature-rank coefficient for a periodic three-wave CMC seed.

Pass --volume-check for an independent numerical test on the quantum-volume
project's classical Hamiltonian flow. The exact calculation uses only fractions.
"""

import argparse
from fractions import Fraction


TAU = Fraction(-5, 4)
KASNER = tuple(Fraction(n, 43) for n in (42, 7, -6))
PHI4 = Fraction(16, 25)
PHI6 = Fraction(64, 125)
MOMENTUM = tuple(PHI6 * TAU * (Fraction(1, 3) - n) for n in KASNER)


def exact_rank():
    assert sum(KASNER) == sum(n**2 for n in KASNER) == 1
    assert tuple(3225 * p for p in MOMENTUM) == (1328, -352, -976)
    assert sum(p**2 for p in MOMENTUM) == 2 * TAU**2 * PHI6**2 / 3
    k = [TAU * n for n in KASNER]
    e = [TAU * ki - ki**2 for ki in k]
    assert sum(e) == 0 and len(set(e)) == 3
    i0, j0 = sum(ei**2 for ei in e), sum(ei**3 for ei in e)
    v = 2 * (MOMENTUM[0] - MOMENTUM[1]) / (PHI4**2 * (8 + 8 * TAU**2 * PHI4))
    assert v == Fraction(875, 5504)

    # d_i is the diagonal polarization of the sin(z) wave.
    electric_z = []
    for i, d_i in enumerate((1, -1, 0)):
        ricci_z = 2 * v * (1 + (i == 2)) / PHI4
        k_z = (-d_i + 6 * v * MOMENTUM[i]) / PHI6
        electric_z.append(ricci_z + (TAU - 2 * k[i]) * k_z)
    assert sum(electric_z) == 0
    s_z = 3 * sum((ei**2 - j0 * ei / i0) * ri for ei, ri in zip(e, electric_z))
    pairs = ((2, 1), (0, 2))
    imag_i = [2 * (e[i] - e[j]) / PHI4**2 for i, j in pairs]
    imag_j = [3 * (e[i]**2 - e[j]**2) / PHI4**2 for i, j in pairs]
    assert [imag_j[i] / imag_i[i] for i in range(2)] == [-3 * e[i] / 2 for i in range(2)]
    coefficient = -(4 * i0 / TAU) * s_z * (imag_i[0] * imag_j[1] - imag_i[1] * imag_j[0])
    assert s_z == Fraction(460174025390625, 4453476124377088)
    assert coefficient == Fraction(279603922628796391189098358154296875,
                                   9388044362916767839967027147818663936)
    print(f"Kasner electric eigenvalues {e}")
    print(f"spatial derivative of corrected cubic invariant {s_z}")
    print(f"oriented rank coefficient {coefficient} = {float(coefficient):.12g}")
    return coefficient


def check_volume_flow(coefficient):
    import numpy as np
    import torch

    from tensor_york_curvature_rank import invariant_values, sample_metrics
    from tensor_york_volume_flow import VolumeFlow

    class ThreeWaveFlow(VolumeFlow):
        def __init__(self, n, amplitude):
            super().__init__(n)
            self.amplitude = amplitude

        def seed(self):
            n = self.n
            q = np.broadcast_to(np.eye(3), (n, n, n, 3, 3)).copy()
            p = np.broadcast_to(np.diag([float(pi) for pi in MOMENTUM]), q.shape).copy()
            coords = np.arange(n) * 2 * np.pi / n
            x, y, z = np.meshgrid(coords, coords, coords, indexing="ij")
            p[..., 1, 2] = p[..., 2, 1] = self.amplitude * np.cos(x)
            p[..., 2, 0] = p[..., 0, 2] = self.amplitude * np.cos(y)
            p[..., 0, 0] += self.amplitude * np.sin(z)
            p[..., 1, 1] -= self.amplitude * np.sin(z)
            return q, p

    torch.set_num_threads(1)
    exact = float(coefficient)
    errors = []
    for amplitude in (.02, .01, .005):
        step = .003
        source = ThreeWaveFlow(7, amplitude)
        metrics = sample_metrics(source, step, float(TAU))
        values = [invariant_values(source, metrics, j, step) for j in (-1, 0, 1)]
        time = (values[2][0, 0, 0] - values[0][0, 0, 0]) / (2 * step)
        grad = np.column_stack((time, source.gradient(values[1])[0, 0, 0]))
        observed = np.linalg.det(grad) / amplitude**3
        errors.append(abs(observed - exact))
        print(f"volume flow amplitude {amplitude:.4f}  scaled determinant {observed:.11g}")
    assert errors[2] < errors[1] < errors[0]
    assert errors[2] < .02 * exact


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--volume-check", action="store_true")
    args = parser.parse_args()
    coefficient = exact_rank()
    if args.volume_check:
        check_volume_flow(coefficient)
