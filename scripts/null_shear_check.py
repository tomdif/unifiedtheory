"""Null shear checks for section 8 of TENSOR_PACKET_SELF_GRAVITY.md."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product

import numpy as np
import sympy as sp
from scipy.integrate import quad, solve_ivp
from scipy.linalg import expm_frechet

from spin_block_wave_parent_audit import collective


def screen_matrix(h):
    return np.array([[h[0], h[1]], [h[1], -h[0]]])


def check_screen():
    h = np.array([0.43, -0.72])
    dh = np.array([0.53, 0.36])
    r = np.linalg.norm(h)
    radial = h @ dh / r
    angular = (h[0]*dh[1] - h[1]*dh[0]) / r**2
    for scale in (1.0, -1.0, 0.01):
        metric, derivative = expm_frechet(scale*screen_matrix(h), scale*screen_matrix(dh))
        logarithmic = np.linalg.solve(metric, derivative)
        forcing = np.trace(logarithmic @ logarithmic)
        polar = 2*((scale*radial)**2 + (np.sinh(scale*r)*angular)**2)
        np.testing.assert_allclose(forcing, polar, atol=2e-14, rtol=0)
    print("the two polarization formula agrees with matrix differentiation for both signs")

    def shear(u):
        x = (u-0.5)/0.4
        return np.exp(-1/(1-x*x)) if abs(x) < 1 else 0.0

    coefficient = quad(lambda u: (1-u)*u*shear(u)**2/4, 0.1, 0.9)[0]
    eps = 0.05
    def radial_equation(u, y):
        return [y[1], -eps**2 * shear(u)**2 * y[0]/4]

    result = solve_ivp(radial_equation, (0.0, 1.0), (0.0, 1.0),
                       rtol=1e-12, atol=1e-14, max_step=0.02)
    assert result.success
    measured = (1-result.y[0, -1])/eps**2
    np.testing.assert_allclose(measured, coefficient, rtol=2e-5, atol=0)
    print(f"affine-radius perturbation from the pulse integral {coefficient:.9f}")


def check_two_blocks():
    states, coordinates, momenta_imag, _ = collective(2)
    lower = ((coordinates[0]+momenta_imag[0])/np.sqrt(2)).toarray()
    psi = np.zeros((len(states), len(states)), dtype=complex)
    for n in range(3):
        i = states.index((n, 0, 0, 0, 0, 0))
        psi[i, i] = 0.5**n
    psi /= np.linalg.norm(psi)
    assert psi.size == 784

    def expectation(left, right):
        return np.vdot(psi, left @ psi @ right.T).real

    identity = np.eye(len(states))
    left, right = lower+lower.T, 1j*(lower.T-lower)
    two = expectation(left, right)
    connected = expectation(left @ left, right @ right)
    connected -= expectation(left @ left, identity)*expectation(identity, right @ right)
    middle = Fraction(4, 21)
    exact = middle*(1-middle)-2*middle
    assert exact == Fraction(-100, 441)
    assert abs(two) < 2e-15 and abs(connected-float(exact)) < 3e-14
    print(f"two-block contraction gives G = {two:.1f} and connected shear-square covariance {exact}")

    number = np.array([sum(n) for n in states])
    weights = np.ones(len(states))
    weights[number > 0] = (1-(number[number > 0]-1)/2)**(-0.5)
    canonical_lower = lower * weights[None, :]
    left = canonical_lower + canonical_lower.T
    right = 1j*(canonical_lower.T-canonical_lower)
    connected = expectation(left @ left, right @ right)
    connected -= expectation(left @ left, identity)*expectation(identity, right @ right)
    assert abs(connected-float(Fraction(-20, 147))) < 3e-14


def check_cutoff_rate():
    amplitude = 0.6
    mean = amplitude**2/(1-amplitude**2)
    coefficient = -4*mean*(1+mean)*(1+2*mean)
    for capacity in (12, 25, 60, 200, 800):
        n = np.arange(capacity+1, dtype=float)
        state = amplitude**n
        state /= np.linalg.norm(state)
        probability = state**2
        for corrected in (False, True):
            lower_squared = n if corrected else n*(1-(n-1)/capacity)
            diagonal = lower_squared + np.r_[lower_squared[1:], 0.]
            variance = probability @ (diagonal-probability @ diagonal)**2
            double = 2*(state[2:]*state[:-2]) @ (lower_squared[2:]*lower_squared[1:-1])
            residual = variance-double
            if corrected:
                assert abs(residual) < 15*(capacity+1)**2*amplitude**(2*capacity) + 5e-14
            elif capacity >= 200:
                assert abs(capacity*residual-coefficient) < 80/capacity
    print("occupation normalization leaves only the geometric tail and the top-state correction")


def ricci_components(metric, coordinates):
    inverse = metric.inv()
    indices = range(4)
    connection = {}
    for a, b, c in product(indices, repeat=3):
        connection[a, b, c] = sp.simplify(sum(
            inverse[a, d] * (metric[d, c].diff(coordinates[b])
                             + metric[d, b].diff(coordinates[c])
                             - metric[b, c].diff(coordinates[d])) / 2 for d in indices))
    for a, b in product(indices, repeat=2):
        differential = sum(connection[c, a, b].diff(coordinates[c])
                           - connection[c, a, c].diff(coordinates[b]) for c in indices)
        quadratic = sum(connection[c, c, d]*connection[d, a, b]
                        - connection[c, b, d]*connection[d, a, c]
                        for c, d in product(indices, repeat=2))
        yield a, b, differential + quadratic


def check_plane_wave():
    u, v, x, y = coordinates = sp.symbols("u v x y")
    rho, pulse = (sp.Function(name)(u) for name in ("rho", "f"))
    metric = sp.diag(0, 0, rho**2 * sp.exp(pulse), rho**2 * sp.exp(-pulse))
    metric[0, 1] = metric[1, 0] = -1
    for a, b, ricci in ricci_components(metric, coordinates):
        expected = -2*rho.diff(u, 2)/rho - pulse.diff(u)**2/2 if a == b == 0 else 0
        assert sp.simplify(ricci - expected) == 0
    print("all 16 plane-wave Ricci components agree with the affine area equation")


def check_colliding_ricci():
    u, v, x, y = coordinates = sp.symbols("u v x y")
    rho, p, w = (sp.Function(name)(u, v) for name in ("rho", "P", "omega"))
    area = rho**2
    metric = sp.diag(0, 0, area*sp.exp(p), area*sp.exp(-p))
    metric[0, 1] = metric[1, 0] = -sp.exp(2*w)/2
    mixed = -2*w.diff(u, v)-2*rho.diff(u, v)/rho-p.diff(u)*p.diff(v)/2
    expected = {(0, 1): mixed, (1, 0): mixed}
    for i, direction in enumerate((u, v)):
        constraint = (rho.diff(direction, 2)-2*w.diff(direction)*rho.diff(direction)
                      + rho*p.diff(direction)**2/4)
        expected[i, i] = -2*constraint/rho
    transport = 2*p.diff(u, v)+(area.diff(u)*p.diff(v)+area.diff(v)*p.diff(u))/area
    for i, sign in ((2, 1), (3, -1)):
        expected[i, i] = metric[i, i]*sp.exp(-2*w)*(2*area.diff(u, v)/area+sign*transport)
    for a, b, ricci in ricci_components(metric, coordinates):
        assert sp.simplify(ricci-expected.get((a, b), 0)) == 0

    ru, rv = rho.diff(u), rho.diff(v)
    ruv = -ru*rv/rho
    replacements = {rho.diff(u, v): ruv, w.diff(u, v): ru*rv/rho**2-p.diff(u)*p.diff(v)/4,
                    p.diff(u, v): -(ru*p.diff(v)+rv*p.diff(u))/rho}
    for i, (first, other) in enumerate(((u, v), (v, u))):
        constraint = -rho*expected[i, i]/2
        derivative = (rho*constraint).diff(other)
        derivative = derivative.subs(rho.diff(first, first, other), ruv.diff(first))
        assert sp.simplify(derivative.xreplace(replacements)) == 0
    print("all collision Ricci components and both null-constraint propagation laws agree")


def check_nine_rays():
    axes = [sp.eye(3).col(i) for i in range(3)]
    directions = [s*e for e in axes for s in (1, -1)]
    directions += [(3*axes[i]+4*axes[j])/5 for i, j in combinations(range(3), 2)]
    entries = list(combinations_with_replacement(range(4), 2))
    rows = []
    for direction in directions:
        assert direction.dot(direction) == 1
        k = [1, *direction]
        rows.append([(1 if i == j else 2)*k[i]*k[j] for i, j in entries])
    matrix = sp.Matrix(rows)
    minkowski = sp.diag(-1, 1, 1, 1)
    assert matrix.nullspace() == [sp.Matrix([minkowski[i, j] for i, j in entries])]
    # Fix S00 = 0 to choose a representative modulo the metric.
    reconstruction = matrix[:, 1:].inv()
    for row, (i, j) in zip(reconstruction.tolist(), entries[1:]):
        sharp_bound = sum(map(abs, row))
        expected = sp.Rational(1, 2) if i == 0 else 1 if i == j else sp.Rational(5, 2)
        assert sharp_bound == expected
    print("nine rational null rays give rank nine and sharp componentwise inverse bounds")


def check_collision_invariants():
    # Integer arrays contain twice the linearized all-lowered Riemann tensor
    # for a unit second derivative of the respective incoming strain.
    def incoming(longitudinal, screen):
        k = np.array([1, 0, 0, longitudinal])
        tensor = np.zeros((4, 4, 4, 4), dtype=int)
        for a, b in product((0, 3), repeat=2):
            for i, j in product((1, 2), repeat=2):
                value = -k[a]*k[b]*screen[i-1][j-1]
                tensor[a, i, b, j] = tensor[i, a, j, b] = value
                tensor[a, i, j, b] = tensor[i, a, b, j] = -value
        return tensor

    eta = np.array([-1, 1, 1, 1])
    orientation = np.zeros((4, 4, 4, 4), dtype=int)
    for indices in permutations(range(4)):
        orientation[indices] = int(sp.LeviCivita(*indices))
    p = [[1, 0], [0, -1]]
    x = [[0, 1], [1, 0]]
    left = incoming(-1, p)
    for screen, target_k, target_p in ((p, 16, 0), (x, 0, 16)):
        right = incoming(1, screen)
        kretschmann = Fraction(int(np.einsum("abcd,abcd,a,b,c,d->", left, right,
                                             eta, eta, eta, eta)), 2)
        pontryagin = Fraction(int(np.einsum("abef,abcd,efcd,c,d->", orientation,
                                            left, right, eta, eta)), 4)
        assert (kretschmann, pontryagin) == (target_k, target_p)
        print(f"mixed curvature invariants of the two incoming waves: {kretschmann}, {pontryagin}")


if __name__ == "__main__":
    check_screen()
    check_two_blocks()
    check_cutoff_rate()
    check_plane_wave()
    check_colliding_ricci()
    check_nine_rays()
    check_collision_invariants()
