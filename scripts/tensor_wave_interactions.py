"""Exact checks of the tensor-cubic forward residue and constrained exchange."""

import itertools
import json
from pathlib import Path

import numpy as np
import scipy.linalg as la
import sympy as sp

from bond_tensor_audit import basis_matrices
from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions
from ultraviolet_metric_control_audit import stf_basis


def load_cubic_table():
    root = Path(__file__).resolve().parents[1]
    report = json.loads((root / "data/collective_gravity_coupling_audit.json").read_text())
    table = report["einstein_cubic_density"]
    names = [f"h{i}" for i in range(5)] + [f"d{i}" for i in range(15)]
    assert table["variables"] == names
    assert len(table["cubic_polynomial"]) == 93
    return table["cubic_polynomial"]


def check_stored_vertex(terms):
    # Use the table producer's tensor coordinates. The Cartesian spin stencil
    # stores its shears in a different order and converts through a 3x3 tensor.
    basis = [sp.diag(1, -1, 0) / sp.sqrt(2), sp.diag(1, 1, -2) / sp.sqrt(6)]
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        shear = sp.zeros(3)
        shear[i, j] = shear[j, i] = 1 / sp.sqrt(2)
        basis.append(shear)
    shapes = sp.symbols("h:5")
    soft = sum((x * a for x, a in zip(shapes, basis)), sp.zeros(3))
    plus, cross = sp.symbols("plus cross", real=True)
    hard = plus * sp.diag(0, 1, -1) / sp.sqrt(2) + cross * basis[4]

    def vertex(direction, polarization):
        components = [sp.trace(a * polarization) for a in basis]
        values = list(shapes) + [v * e for v in direction for e in components]
        total = 0
        for term in terms:
            monomial = sp.prod(x**p for x, p in zip(values, term["powers"]) if p)
            total += sp.sympify(term["coefficient"]) * monomial
        return sp.expand(total)

    def xy_rotation(cosine, sine):
        return sp.Matrix([[cosine, -sine, 0], [sine, cosine, 0], [0, 0, 1]])

    tilt = sp.Matrix([[1, 0, 0], [0, 0, -1], [0, 1, 0]])
    oblique = sp.Matrix([[1, 2, 2], [2, 1, -2], [-2, 2, -1]]) / 3
    rotations = [sp.eye(3), tilt * xy_rotation(0, 1),
                 xy_rotation(1/sp.sqrt(2), 1/sp.sqrt(2)), oblique]
    for rotation in rotations:
        assert rotation.T * rotation == sp.eye(3) and rotation.det() == 1
        direction = rotation[:, 0]
        polarization = rotation * hard * rotation.T
        assert sp.simplify(polarization * direction) == sp.zeros(3, 1)
        expected = -(plus**2 + cross**2) * direction.dot(soft * direction) / 2
        assert sp.simplify(vertex(direction, polarization) - expected) == 0
    print("93 stored terms: both hard polarizations and their cross term verified in four frames")


def check_finite_transfer(terms):
    # Use the actual lattice polarizations on all three legs and central
    # differences on the differentiated legs, retaining derivatives of the
    # soft field as well. Momenta are continuous Bloch momenta of the stencil.
    symbols, _ = stencil_symbols()
    evaluate = symbol_functions(symbols)
    cartesian = basis_matrices()
    shapes = stf_basis()
    coefficients = []
    indices = []
    for term in terms:
        expanded = [j for j, power in enumerate(term["powers"]) for _ in range(power)]
        assert len(expanded) == 3
        indices.append(expanded)
        coefficients.append(float(sp.sympify(term["coefficient"])))
    a, b, c = np.array(indices).T

    def leg(momentum, seed):
        _, _, constraints, _ = evaluate(momentum)
        kernel = la.null_space(constraints)
        assert kernel.shape == (6, 2)
        components = np.einsum("aij,ij->a", cartesian, seed)
        physical = kernel @ (kernel.conj().T @ components)
        assert la.norm(physical) > 0.99
        tensor = np.einsum("a,aij->ij", physical / la.norm(physical), cartesian)
        h = np.einsum("aij,ij->a", shapes, tensor)
        return np.concatenate([h, *(1j*factor*h for factor in np.sin(momentum))])

    def trilinear(legs):
        result = 0j
        for left, middle, right in itertools.permutations(legs):
            result += np.dot(coefficients, left[a]*middle[b]*right[c])
        return result

    vertical = np.array([0, 0, 1.])
    soft_shapes = [np.diag([1, -1, 0])/np.sqrt(2), cartesian[3]]

    def beam(angle, hard_momentum, transfer, polarization):
        n = np.array([np.cos(angle), np.sin(angle), 0])
        sideways = np.cross(vertical, n)
        pin = hard_momentum*n - transfer/2
        pout = hard_momentum*n + transfer/2

        def seed(momentum):
            other = np.cross(momentum/la.norm(momentum), sideways)
            if polarization == "plus":
                return (np.outer(sideways, sideways)-np.outer(other, other))/np.sqrt(2)
            return (np.outer(sideways, other)+np.outer(other, sideways))/np.sqrt(2)

        hard_legs = [leg(pin, seed(pin)), leg(-pout, seed(pout))]
        return np.array([trilinear([leg(transfer, soft), *hard_legs]) for soft in soft_shapes])

    for angle in [np.pi/4, np.pi/2, 2*np.pi/3]:
        target = np.cos(angle)**2 - 0.5
        errors = []
        for p in [0.08, 0.04, 0.02, 0.01, 0.005]:
            transfer = p**2 * vertical
            left = beam(0, p, transfer, "cross")
            right = beam(angle, p, -transfer, "plus")
            # Bilinear pairing at opposite transfer momenta. The external
            # polarizations may carry staggered lattice phases.
            residue = left.dot(right)/p**4
            errors.append(abs(residue-target))
        if abs(target) < 1e-12:
            assert max(errors) < 1e-12
        else:
            assert errors[-1] < 2e-4 and errors[-1] < errors[0]/10
        print(f"Incident angle {np.degrees(angle):g} degrees, lattice residue {residue:.7g}, continuum {target:.7g}")


def conserved_source(suffix, u):
    rho, x, y, xx, xy, yy = sp.symbols(" ".join(k+suffix for k in ("rho", "j1", "j2", "xx", "xy", "yy")))
    return sp.Matrix([
        [rho, x, y, u*rho],
        [x, xx, xy, u*x],
        [y, xy, yy, u*y],
        [u*rho, u*x, u*y, u**2*rho],
    ])


def check_source_exchange():
    k, u = sp.symbols("k u", nonzero=True)
    eta = sp.diag(-1, 1, 1, 1)
    left, right = conserved_source("a", u), conserved_source("b", u)
    covector = sp.Matrix([-k*u, 0, 0, k])
    assert left * covector == right * covector == sp.zeros(4, 1)
    covariant = sp.trace(left * eta * right * eta) - sp.trace(left*eta) * sp.trace(right*eta)/2

    def split(source):
        plane = source[1:3, 1:3]
        traceless = plane - sp.eye(2) * sp.trace(plane)/2
        sources = sp.Matrix([source[0, 0], sp.trace(source[1:, 1:]), *source[1:, 0]])
        return traceless, sources

    tensor_a, sources_a = split(left)
    tensor_b, sources_b = split(right)
    q = sp.Matrix([0, 0, k])
    vector = -(k**2*sp.eye(3) + q*q.T/3)/2
    scalar = k**2 * sp.Matrix([[0, 2], [2, -2]])
    stiffness = sp.diag(scalar, vector)
    assert sp.simplify(stiffness.det()) != 0
    auxiliary = sources_a.dot(stiffness.inv() * sources_b)
    wave_denominator = k**2 * (1-u**2)
    tensor = sp.trace(tensor_a * tensor_b)
    assert sp.expand(covariant - tensor - wave_denominator*auxiliary) == 0
    density = sp.Matrix([1, 0, 0, 0, 0])
    current = sp.Matrix([0, 0, 1, 0, 0])
    assert density.dot(stiffness.inv() * density) == 1/(2*k**2)
    assert current.dot(stiffness.inv() * current) == -2/k**2
    print("Arbitrary conserved source pair: covariant exchange equals tensor plus constrained exchange")


def check_ray_angles():
    c, s = sp.symbols("c s", real=True)
    n, m = sp.Matrix([1, 0, 0]), sp.Matrix([c, s, 0])
    transverse = sp.diag(1, 1, 0)
    tt_a = n*n.T - transverse/2
    tt_b = m*m.T - transverse/2
    residue = sp.trace(tt_a * tt_b).subs(s**2, 1-c**2).expand()
    assert residue == c**2 - sp.Rational(1, 2)
    # Both rays have rho=tau=1, j_z=0 and j dot j'=cos(theta).
    instantaneous = sp.Rational(3, 2) - 2*c
    assert sp.expand(residue + instantaneous - (1-c)**2) == 0
    c45 = sp.sqrt(2)/2
    assert residue.subs(c, c45) == 0
    assert sp.expand((1-c45)**2) == sp.Rational(3, 2)-sp.sqrt(2)
    print("45-degree crossing: TT residue 0, Einstein residue 3/2 - sqrt(2)")


def check_constraint_action():
    # On the exact graph z_normal = coupling * z_tangent**2, test the
    # symplectic term as well as the energy. Velocities scale with fields.
    q, p, dq, dp, coupling, scale = sp.symbols("q p dq dp coupling scale", real=True)
    a, b = sp.symbols("a b", positive=True)
    qn = coupling * (q**2 - p**2) / sp.sqrt(2)
    pn = sp.sqrt(2) * coupling * q * p
    jacobian = sp.Matrix([qn, pn]).jacobian([q, p])
    assert sp.expand(jacobian.det() - 2*coupling**2*(q**2+p**2)) == 0
    dqn, dpn = jacobian * sp.Matrix([dq, dp])
    correction = (pn*dqn - qn*dpn - a*qn**2 - b*pn**2) / 2
    scaled = correction.subs({v: scale*v for v in (q, p, dq, dp)}, simultaneous=True)
    assert sp.expand(scaled - scale**4*correction) == 0

    # Check direct quartic plus normal exchange with a possible extra slow
    # source. Omitting the direct quartic gives a spurious large response.
    v, f, j = sp.symbols("v f j", real=True)
    energy = (a*v**2 + b*(v-coupling*f)**2)/2 + j*v
    stationary, = sp.solve(energy.diff(v), v)
    expected = (a*b*(coupling*f)**2 + 2*b*coupling*f*j - j**2)/(2*(a+b))
    assert sp.factor(energy.subs(v, stationary) - expected) == 0
    remainder = a*b/(a+b)
    assert remainder.is_positive and sp.factor(a-remainder).is_positive
    print("Constraint graph: quartic action; finite-penalty static response bounded by slow stiffness")


def check_constraint_lifts():
    evaluate = symbol_functions(stencil_symbols()[0])
    scalar_row = np.array([0., 0., 0., 1.])
    directions = [[0, 0, 1], [1, 1, 0], [1, -2, 3]]
    worst_density_error = 0.
    for direction in directions:
        unit = np.array(direction) / la.norm(direction)
        for magnitude in [0.5, 0.1, 0.02, 0.004, 0.0008, 0.00016]:
            momentum = magnitude * unit
            ell = np.sum(4 * np.sin(momentum/2)**2)
            _, scalar, constraint, _ = evaluate(momentum)
            inverse = la.pinv(constraint)
            tangent = la.null_space(constraint)
            assert tangent.shape == (6, 2)
            # Check the operator on *all* six components, for every lift.
            normal = np.eye(6) - tangent @ tangent.conj().T
            np.testing.assert_allclose(inverse @ constraint, normal, atol=1e-10, rtol=0)
            assert la.norm(normal, 2) <= 1 + 1e-12

            # The same constraint with an independent scalar-row source
            # has an inverse-Laplacian response. Scale before comparison.
            density_lift = inverse @ scalar_row
            np.testing.assert_allclose(constraint @ density_lift, scalar_row, atol=1e-8)
            np.testing.assert_allclose(ell*density_lift, scalar[0].conj()/(2*ell), atol=1e-7)
            trace = np.exp(-1j*momentum) @ density_lift[:3]
            assert abs(ell*trace + 1) < 1e-7
            error = abs(np.sqrt(2)*ell*la.norm(density_lift) - 1)
            worst_density_error = max(worst_density_error, error)
            assert error < 1e-7
            # Static positive slow energy in the massless, unit-g limit.
            density_energy = ell * np.vdot(density_lift, density_lift).real / 2
            assert abs(ell*density_energy - 0.25) < 1e-7
    _, _, zero, _ = evaluate(np.zeros(3))
    np.testing.assert_array_equal(zero, np.zeros_like(zero))
    print(f"18 lattice transfers: bounded factored lift; scalar density pole, "
          f"maximum relative norm error {worst_density_error:.2g}")


if __name__ == "__main__":
    cubic_terms = load_cubic_table()
    check_stored_vertex(cubic_terms)
    check_finite_transfer(cubic_terms)
    check_source_exchange()
    check_ray_angles()
    check_constraint_action()
    check_constraint_lifts()
