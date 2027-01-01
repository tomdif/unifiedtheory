"""On-shell external light-leg residue of the connected four-flavor density."""
import numpy as np
import sympy as sp

from tensor_dirac_hybrid_clock import ALPHA, BETA


def orbitals(heavy=8):
    flip = sp.Matrix([[0, 1], [1, 0]])
    exchange = sp.zeros(4)
    exchange[1, 2] = exchange[2, 1] = 3 * sp.Rational(heavy, 10)
    mass = sp.diag(1, heavy, heavy, heavy)
    hop_x = 4 * sp.eye(4) / 5 + 3 * sp.kronecker_product(flip, sp.eye(2)) / 10
    density = sp.kronecker_product(sp.eye(2), flip)
    return mass, exchange, hop_x, density


def axial_coefficients():
    """Exact nondegenerate perturbation theory in one axial helicity block."""
    mass, exchange, hop_x, density = orbitals()
    rest = sp.diag(mass + exchange, -mass + exchange)
    hop = sp.kronecker_product(sp.Matrix([[0, 1], [1, 0]]), hop_x)
    source = sp.diag(density, density)
    light = sp.eye(8)[:, 0]
    projector = light * light.T
    reduced_resolvent = (sp.eye(8) - rest + projector).inv() - projector
    states = [light]
    energy = [1]
    for order in range(1, 5):
        rhs = hop * states[-1]
        energy.append((light.T * rhs)[0])
        for j in range(1, order):
            rhs -= energy[j] * states[order - j]
        states.append(reduced_resolvent * rhs)
    vertex = []
    for order in range(5):
        numerator = sum((states[j].T * source * states[order - j])[0]
                        for j in range(order + 1))
        for j in range(order):
            norm = sum((states[k].T * states[order - j - k])[0]
                       for k in range(order - j + 1))
            numerator -= norm * vertex[j]
        vertex.append(numerator)
    gain = vertex[2] / (2 * energy[2])
    mismatch = vertex[4] - 4 * gain * energy[4]
    assert energy[1] == energy[3] == vertex[0] == vertex[1] == vertex[3] == 0
    assert gain == sp.Rational(244960, 7472953)
    assert mismatch == sp.Rational(15203618385288, 12350329979835155)
    print(f"Exact coframe gain {gain}, fourth-order residue discrepancy {mismatch}")
    return float(gain), np.sqrt(float(2 * energy[2])), float(mismatch)


def external_pole(gain, speed, mismatch):
    mass, exchange, hop_x, density = [np.array(x, dtype=float) for x in orbitals()]
    rest = np.kron(BETA, mass) + np.kron(np.eye(4), exchange)
    source = np.kron(np.eye(4), density)
    ax = np.kron(ALPHA[0], hop_x)
    az = np.kron(ALPHA[2], speed * np.eye(4))
    for p, longitudinal in ((.05, 0.), (.3, 0.), (1., 0.), (2., 0.), (1., .6)):
        flat = rest + p * ax + longitudinal * az
        energy, states = np.linalg.eigh(flat)
        light = states[:, 8:10]
        e = energy[8]
        assert abs(energy[9] - e) < 1e-12
        response = light.conj().T @ source @ light
        vertex = np.trace(response).real / 2
        geometric = gain * p * np.trace(light.conj().T @ ax @ light).real / 2
        np.testing.assert_allclose(response, vertex * np.eye(2), atol=3e-14)
        vz = np.trace(light.conj().T @ az @ light).real / 2
        np.testing.assert_allclose(light.conj().T @ az @ light, vz * np.eye(2), atol=3e-14)
        if longitudinal:
            assert .1 < vz < speed
        if p == .05:
            np.testing.assert_allclose((vertex - geometric) / p**4, mismatch, rtol=.01)
        print(f"hard (px,pz)=({p:g},{longitudinal:g}), v_z={vz:.6f}, light E={e:.7f}, "
              f"density={vertex:.9f}, coframe={geometric:.9f}, ratio={vertex / geometric:.6f}")
        errors = []
        for q in (1e-3, 1e-4, 1e-5):
            omega = speed * q
            leg = (omega - vz * q) * np.linalg.solve(
                (e + omega) * np.eye(16) - flat - q * az, source @ light)
            errors.append(np.linalg.norm(leg - light @ response, 2))
        assert .08 < errors[-1] / errors[-2] < .12
        assert errors[-1] < 3e-6
        print(f"  full soft-leg norm errors {errors[0]:.2e}, {errors[1]:.2e}, "
              f"{errors[2]:.2e}")


def fixed_momentum_scaling():
    """Keep t/M fixed and compare the soft vertex with its Schur limit."""
    c, d, gamma, p = .8, .3, .3, 1.
    limiting = 2 * d * gamma / (8 * (1 - gamma**2)) * c * p**2 / np.hypot(1., c*p)
    errors = []
    for heavy in (64, 256, 1024):
        mass, exchange, hop_x, density = [np.array(x, dtype=float) for x in orbitals(heavy)]
        rest = np.kron(np.diag([1., -1.]), mass) + np.kron(np.eye(2), exchange)
        hop = np.kron([[0., 1.], [1., 0.]], hop_x)
        source = heavy / 8 * np.kron(np.eye(2), density)
        _, vec = np.linalg.eigh(rest + p * hop)
        f = vec[:, 4] @ source @ vec[:, 4]
        errors.append(abs(f - limiting))
    assert errors[2] < errors[1] < errors[0]
    assert max(np.array(errors) * [64, 256, 1024]) < .002
    print(f"Fixed p={p:g}, t/M=1/8, limiting soft vertex {limiting:.8f}, "
          f"errors at M=64,256,1024: {errors[0]:.3g}, {errors[1]:.3g}, {errors[2]:.3g}")


if __name__ == "__main__":
    external_pole(*axial_coefficients())
    fixed_momentum_scaling()
