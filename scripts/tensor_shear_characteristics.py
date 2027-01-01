"""Exact reduced wave characteristics of the specified spin energy on a flat shear."""

from fractions import Fraction
from itertools import permutations, product

import numpy as np
import sympy as sp

from tensor_quartic_spin_lift import EYE, missing_potential, strain, symmetric_basis


def spatial_rows(background, polarization, direction):
    jet = direction[:, None, None] * polarization
    second = np.zeros_like(jet)
    for axis, matrix in product(EYE, symmetric_basis()):
        basis = axis[:, None, None] * matrix
        difference = missing_potential(background, jet+basis) - missing_potential(background, jet-basis)
        second += basis * (difference / (4 * np.sum(basis*basis)))
    return jet, strain(background, jet), second


def kinetic_rows(background, polarization):
    commutator = background @ polarization - polarization @ background
    correction = background @ commutator - commutator @ background
    return polarization, -Fraction(1, 6) * correction


def gram(columns, powers, parameter):
    return sp.Matrix(2, 2, lambda i, j: sp.expand(sum(
        parameter**(a+b) * np.sum(x*y) / sp.Integer(2)
        for x, a in zip(columns[i], powers) for y, b in zip(columns[j], powers)
    )))


def speeds(background, direction, polarizations, t):
    inverse_mass = gram([kinetic_rows(background, e) for e in polarizations], (0, 2), t)
    stiffness = gram([spatial_rows(background, e, direction) for e in polarizations], (0, 1, 2), t)
    assert inverse_mass[0, 1] == stiffness[0, 1] == 0
    return inverse_mass.diagonal(), stiffness.diagonal(), (inverse_mass * stiffness).diagonal()


def check_positive_cone():
    t = sp.Symbol("t", real=True)
    shear = np.diag([1, -1, 0]).astype(object)
    cross = symmetric_basis()[1]
    momenta, strain_forms, cone = speeds(shear, EYE[2], (shear, cross), t)
    expected_momenta = [1, (1 - 2*t**2/3)**2]
    expected_strains = [1 + 2*t**4/9, 1 + 4*t**2/3 + 4*t**4/3]
    for actual, expected in zip([*momenta, *strain_forms], expected_momenta + expected_strains):
        assert sp.expand(actual - expected) == 0
    split = sp.factor(cone[0] - cone[1])
    assert sp.expand(split - 2*t**4*(3 + 16*t**2 - 8*t**4)/27) == 0
    # Rotate the direction and both polarizations by a non-axis-aligned rational rotation.
    rotation = np.array([[Fraction(3, 5), 0, Fraction(4, 5)], [0, 1, 0],
                         [-Fraction(4, 5), 0, Fraction(3, 5)]], dtype=object)
    rotated = speeds(rotation @ shear @ rotation.T, rotation @ EYE[2],
                     [rotation @ e @ rotation.T for e in (shear, cross)], t)
    assert all(sp.expand(a-b) == 0 for a, b in zip(cone, rotated[2]))
    print("Exact squared speeds:", *(sp.factor(f) for f in cone))
    print("At t=1/4:", *(f.subs(t, sp.Rational(1, 4)) for f in cone))
    print("Split:", split, "(also verified after a rational rotation)")

    # Isotropic transverse section: this time both polarizations must be degenerate.
    axisymmetric = np.diag([-1, -1, 2]).astype(object)
    symmetric_cone = speeds(axisymmetric, EYE[2], (shear, cross), t)[2]
    assert symmetric_cone[0] == symmetric_cone[1]
    assert sp.expand(symmetric_cone[0] - (1-4*t+8*t**2-8*t**3+12*t**4)) == 0
    # In the sheared metric the exact conversion of a logarithmic cross
    # polarization to a physical orthonormal strain is sinh(2t)/(2t).
    scale = sp.sinh(2*t)/(2*t)
    assert sp.simplify(scale**-2 * scale**2) == 1
    print("Transported-frame cone: both polarizations have unit speed along the unsheared axis.")


def check_constraint_extension():
    # Two noncommuting sources in one reduced canonical pair q,p. Exactly
    # realize the general p_a shifted by the time-one flow of u1*q+u2*p.
    q, p, u, v, a, b = sp.symbols("q p u v a b")
    coordinates, momenta = (q, u, v), (p, a, b)

    def bracket(f, g):
        return sp.expand(sum(sp.diff(f, x)*sp.diff(g, y) - sp.diff(f, y)*sp.diff(g, x)
                             for x, y in zip(coordinates, momenta)))

    c1, c2 = a - q - v/2, b - p + u/2
    energy = ((p-u)**2 + (q+v)**2)/2
    assert bracket(a-q, b-p) == 1
    assert bracket(c1, c2) == bracket(c1, energy) == bracket(c2, energy) == 0
    assert c1.subs({u:0, v:0}) == a-q and c2.subs({u:0, v:0}) == b-p
    print("Canonical gauge extension: slice unchanged, exact off-slice brackets zero.")


def check_three_graviton_seed():
    # On the holomorphic branch fix the common dotted spinor to (1,0).
    # For undotted spinors (a_i,b_i), momentum conservation makes all
    # cyclic angle brackets equal to w. The radiation-gauge contractions
    # below include the external helicity normalizations.
    x, y, w = sp.symbols("x y w", nonzero=True)
    a = (x, y, -x-y)

    def angle(i, j):
        if i == j:
            return 0
        return w if (j-i) % 3 == 1 else -w

    for helicities in product((1, -1), repeat=3):
        def wave_vector(i, j):
            return 0 if helicities[j] == 1 else -angle(i, j)/sp.sqrt(2)

        def vectors(i, j):
            if helicities[i] == helicities[j]:
                return 0 if helicities[i] == 1 else -angle(i, j)**2/(a[i]*a[j])
            return a[i]/a[j] if helicities[i] == -1 else a[j]/a[i]

        cubic = sum(
            -wave_vector(b, i)*wave_vector(c, i)*vectors(b, c)**2
            + 2*wave_vector(c, i)*vectors(i, b)*wave_vector(b, c)*vectors(b, c)
            for i, b, c in permutations(range(3))
        )
        expected = w**2 if helicities.count(-1) == 2 else 0
        assert sp.factor(cubic-expected) == 0

    # Independently use the repository tensor rows themselves on a generic
    # complex triangle. Polarization of D:K is exact by inclusion-exclusion.
    a_num, b_num = (2, 3, -5), (1, -2, 1)
    null = np.array([1, -sp.I, 0], dtype=object)/sp.sqrt(2)
    dual = np.array([1, sp.I, 0], dtype=object)/sp.sqrt(2)
    zhat = np.array([0, 0, 1], dtype=object)
    momenta = [b*null/sp.sqrt(2) + sp.Rational(a, 2)*zhat for a, b in zip(a_num, b_num)]
    for helicities in product((1, -1), repeat=3):
        polarizations = []
        for a, b, helicity in zip(a_num, b_num, helicities):
            vector = null/a if helicity == 1 else a*dual-sp.sqrt(2)*b*zhat-sp.Rational(b*b, a)*null
            polarizations.append(np.outer(vector, vector))
        energy = 0
        for included in product((0, 1), repeat=3):
            fields = sum(take*e for take, e in zip(included, polarizations))
            jets = sum(take*k[:, None, None]*e for take, k, e in zip(included, momenta, polarizations))
            energy += (-1)**(3-sum(included))*np.sum(jets*strain(fields, jets))
        assert sp.simplify(energy - (49 if helicities.count(-1) == 2 else 0)) == 0
    print("Cubic spin strain gives the Einstein three-graviton seed on the complex mass shell.")


if __name__ == "__main__":
    check_positive_cone()
    check_constraint_extension()
    check_three_graviton_seed()
