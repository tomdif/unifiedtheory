"""Test local lapse commutators from the physical Weyl hopping."""
import numpy as np
from scipy.linalg import block_diag

from tensor_chiral_cone_selection import PAULI, IDENTITY


def symbol(k, e, other, mass, a=0):
    momentum = np.sin(a * k) / a if a else k
    mixing = mass + .7 * np.sum(1 - np.cos(a * k)) / a if a else mass
    return matrix_a(momentum, e, other) + np.kron([[0, mixing], [mixing, 0]], IDENTITY)


def matrix_a(k, e, other):
    return block_diag(np.tensordot(e @ k, PAULI, axes=1), -np.tensordot(other @ k, PAULI, axes=1))


def local_bracket(p, f, g, e, other, mass, spacing):
    def vertex(initial, wave):
        return (symbol(initial, e, other, mass, spacing) + symbol(initial + wave, e, other, mass, spacing)) / 2
    return vertex(p + g, f) @ vertex(p, g) - vertex(p + f, g) @ vertex(p, f)


def predicted(p, f, g, e, other, mass):
    d = g - f
    midpoint = p + (f + g) / 2
    transport = block_diag(*[IDENTITY * np.dot(frame @ d, frame @ midpoint) for frame in (e, other)])
    af, ag, ad = (matrix_a(k, e, other) for k in (f, g, d))
    spin = (af @ ag - ag @ af) / 4
    link = np.kron([[0, mass], [mass, 0]], IDENTITY)
    return transport + spin + (link @ ad + ad @ link) / 2


def geometry_smearing_check():
    n = 9
    x = 2 * np.pi * np.arange(n) / n
    f = 1.1 + np.cos(x)
    g = np.sin(2 * x)
    d2 = lambda h: np.roll(h, -2) - 2 * np.roll(h, -1) + h
    assert np.array_equal(d2(np.ones(n)), np.zeros(n))
    amplitudes = np.linspace(-.3, .8, n)
    backward2 = amplitudes - 2 * np.roll(amplitudes, 1) + np.roll(amplitudes, 2)
    np.testing.assert_allclose(f @ backward2, d2(f) @ amplitudes, atol=1e-14)
    # Slow oscillator truncation. Interior matrix entries of the polynomial
    # commutators agree with the infinite-dimensional operators.
    size = 12
    ladder = np.diag(np.sqrt(np.arange(1, size, dtype=float)), 1)
    coord = (ladder + ladder.T) / np.sqrt(2)
    momentum = (ladder - ladder.T) / (1j * np.sqrt(2))
    kinetic = momentum @ momentum / 2
    site = 3
    cf = f[site] * kinetic + d2(f)[site] * coord
    cg = g[site] * kinetic + d2(g)[site] * coord
    bracket = cf @ cg - cg @ cf
    double = bracket @ coord - coord @ bracket
    target = g[site] * d2(f)[site] - f[site] * d2(g)[site]
    np.testing.assert_allclose(double[:7, :7], target * np.eye(7), atol=1e-13)
    print(f"Identical uniform clock, local geometric commutator change {target:+.8f}")


def main():
    geometry_smearing_check()
    e = np.array([[1, .2, 0], [0, 1.2, -.1], [.1, 0, .8]])
    other = e + np.diag([.4, -.1, .25])
    p, f, g = np.array([[1, -2, 3], [2, 1, 0], [0, -1, 1]], dtype=float)
    for frame in (e, other):
        target = predicted(p, f, g, e, frame, mass=1.1)
        result = local_bracket(p, f, g, e, frame, mass=1.1, spacing=0)
        np.testing.assert_allclose(result, target, atol=1e-13)
        mixed = np.linalg.norm(result[:2, 2:])
        print(f"Continuum matrix error {np.linalg.norm(result-target):.3g}, chiral mixing {mixed:.8f}")
        errors = np.array([np.linalg.norm(local_bracket(p, f, g, e, frame, 1.1, a) - target)
                           for a in (.02, .01, .005, .0025)])
        print("Four Wilson lattice errors", errors)
        assert np.all(errors[1:] < .55 * errors[:-1])
    # v=exp(ix) in the x direction. Its curl vanishes. D_v=v d_x+v'/2
    # transfers p -> p+1 with matrix i(p+1/2)I. [D_v,h] is nonzero.
    k = np.array([2., 0, 0])
    step = np.array([1., 0, 0])
    strain = 1j * (k[0] + .5) * (symbol(k, e, e, 1.1) - symbol(k + step, e, e, 1.1))
    assert np.linalg.norm(strain) > 1
    print(f"Fixed-geometry mixed-bracket defect at constant lapse {np.linalg.norm(strain):.8f}")


if __name__ == "__main__":
    main()
