"""Static fourth-order phase response of the symmetric, six-flavor spin block."""

import numpy as np
import mpmath as mp
from scipy.linalg import eigh_tridiagonal
from sympy import Rational, simplify, sqrt


def native_energy(copies, sources):
    # O(6) rotates the source into one flavor. The vacuum branch only visits it.
    n = np.arange(copies+1, dtype=float)
    diagonal = n + (2.5 / copies)*n*(n-1)
    transfer = np.sqrt((n[1:]/2)*(1-n[:-1]/copies))
    return eigh_tridiagonal(diagonal, -np.linalg.norm(sources)*transfer,
                            select="i", select_range=(0, 0), eigvals_only=True)[0]


def vacuum_jet(copies, digits=50):
    # Through degree four the n=0,1,2 principal block gives the exact
    # eigenvalue Taylor coefficients. Check it by differentiating its determinant.
    with mp.workdps(digits):
        R = mp.mpf(copies)
        energy = lambda s: -s**2/2 + 7*s**4/(4*(2*R+5))
        def determinant(s):
            value = energy(s)
            if copies == 1:
                return (-value)*(1-value)-s**2/2
            delta2 = 2+5/R
            return (-value)*((1-value)*(delta2-value)-(1-1/R)*s**2) - s**2*(delta2-value)/2
        for degree in range(5):
            assert abs(mp.diff(determinant, 0, degree)) < mp.mpf("1e-40")


def six_vertex_test():
    """Construct the actual graph and measure the quartic from linear solves."""
    a, b = 1., 2.
    weights = np.zeros((6, 6))
    for i in range(6):
        for j in range(i):
            size = 3*a if i < 3 else (3*b if j >= 3 else a+b)
            weights[i, j] = weights[j, i] = 1/size
    stiffness = np.eye(6) + np.diag(weights.sum(axis=1)) - weights
    mode = np.array([1., -1., 0.])/np.sqrt(2)
    first = np.r_[mode, np.zeros(3)]
    second = np.r_[np.zeros(3), mode]
    base = np.linalg.solve(stiffness, np.ones(6))
    responses = []
    for probe in (first, second):
        resolved = np.linalg.solve(stiffness, probe)
        responses.append(6*np.sum((base*resolved)**2))
    fixed = responses[0]/responses[1]
    geometric = (a/b)*fixed
    np.testing.assert_allclose([fixed, geometric], [25/36, 25/72], atol=1e-14)
    print(f"Six vertices, unit readout {fixed:.8f}, Cartesian {geometric:.8f}, "
          f"Regge {(a/b)**2:.8f}")


def nine_shape_test():
    """Exact incompatibility of the Cartesian gains on nine positive-radius pairs."""
    c = sqrt(2)-1
    d = (1-sqrt(8)*c**3)/(sqrt(8)-1)
    assert simplify(d - (37-24*sqrt(2))/7) == 0
    # On (x, 2x) the equation fixes W(2x)/W(x). On (x, 8x) it
    # fixes W(3x)/W(x), once the first equation has been used three times.
    assert simplify((sqrt(2)-1) - (1-sqrt(2)*c)) == 0
    assert simplify((sqrt(8)-1)*d - (1-sqrt(8)*c**3)) == 0
    # At (1, 3) this would equate sqrt(3) to an element of Q(sqrt(2)).
    # Check nonvanishing using only arithmetic in the latter field.
    obstruction = simplify(3*(c**2+d**2)**2 - (c**2+d)**2)
    rational_term, irrational_term = obstruction.expand().as_coeff_Add()
    sqrt_coefficient = simplify(irrational_term/sqrt(2))
    assert isinstance(rational_term, Rational) and isinstance(sqrt_coefficient, Rational)
    assert (rational_term, sqrt_coefficient) != (0, 0)
    print("Nine-shape Cartesian contradiction verified in Q(sqrt(2)).")


def check():
    six_vertex_test()
    nine_shape_test()
    for copies in (1, 3, 12, 48):
        vacuum_jet(copies)
        target = 14/(2*copies+5)
        approximations = []
        for step in (.12, .06, .03):
            # Central differences in two different directions at a positive step.
            mixed = native_energy(copies, [step, step])
            one = native_energy(copies, [step, 0.])
            base = native_energy(copies, [0., 0.])
            approximations.append(4*(mixed-2*one+base)/step**4)
        extrapolated = (4*approximations[-1]-approximations[-2])/3
        assert abs(extrapolated-target) < 1.2e-4
        print(f"R={copies:2d}, fourth energy derivative {target:.8f}, "
              f"full-block finite differences {extrapolated:.8f}")


if __name__ == "__main__":
    check()
