"""Recover an unknown clock schedule from the two dispersion coefficients."""

import numpy as np
import sympy as sp
from math import factorial
from scipy.integrate import quad
from scipy.special import roots_hermitenorm


def symbolic_coefficients():
    u, t, b, d, c = sp.symbols("u t B D C")
    x = sp.Function("x")(t)
    first = sp.diff(x, t)
    second = sp.diff(x, t, 2)
    f = 1-u*x/2+3*b*(u*x)**2/8-5*d*(u*x)**3/16
    potential = (1/f**2-1)/u - sp.diff(f, t, 2)/(2*f) + (sp.diff(f, t)/(2*f))**2
    series = sp.series(potential, u, 0, 3).removeO().expand()
    assert series.coeff(u, 0) == x
    assert sp.simplify(series.coeff(u, 1) - (second-3*(b-1)*x**2)/4) == 0
    first_integral = {second: 3*(b-1)*x**2, first**2: 2*(b-1)*x**3+c}
    result = sp.expand(series.coeff(u, 2).subs(first_integral))
    expected = (1-6*b)*c/16 + sp.Rational(5, 8)*(d+2*b-3*b*b)*x**3
    assert sp.simplify(result-expected) == 0


def potential(n, x, dx, ddx, product2, odds):
    # Algebraically stable evaluation of n²(1/F²−1) through E[1−1/sqrt(1+v)].
    v = x * product2 / n**2
    root = np.sqrt(1+v)
    f = np.sum(odds/root)
    n2_deficit = np.sum(odds*x*product2/(root*(root+1)))
    fx = -0.5*np.sum(odds*product2/(n**2*root**3))
    fxx = 0.75*np.sum(odds*(product2/n**2)**2/root**5)
    return n2_deficit*(1+f)/f**2 - (fxx*dx**2+fx*ddx)/(2*f) + (fx*dx/(2*f))**2


def verify():
    symbolic_coefficients()
    tags, weights = roots_hermitenorm(112)
    odds = np.multiply.outer(weights, weights)/(2*np.pi)
    product2 = np.multiply.outer(tags, tags)**2
    expected = -159/64
    print("First-integral counterexample. Recovered coefficient of n^-4")
    previous = None
    for n in (12, 24, 48, 96, 192):
        val = (potential(n, 0.25, -1, 1.5, product2, odds)-0.25)*n**4
        error = abs(val-expected)
        if previous is not None:
            assert error < 0.32*previous
        previous = error
        print(f"n={n:2d}  {val:.7f}  exact limit {expected:.7f}")
    assert previous < 0.004
    for signed_time in (-1.25, 0.8, 2.0):
        x = 1/(4*signed_time**2)
        for n in (3, 8, 23):
            v = potential(n, x, -1/(2*signed_time**3), 3/(2*signed_time**4), product2, odds)
            assert abs(v-x) < 2e-8
    print("Shifted and reflected inverse-square branches agree at all tested modes.")
    # Magnitudes uniform on (0,1) after rescaling. Minus log of the product
    # has a gamma law; rescaling at its transition gives this stable quadrature.
    for factors in (1, 2, 3, 4):
        ratios = []
        for log_scale in (25, 80, 240):
            def integrand(y):
                weight = np.exp(-0.5*np.logaddexp(0.0, 2*log_scale*(y-1)))
                return factors*y**(factors-1)*weight
            ratio = quad(integrand, 0, 1)[0]+quad(integrand, 1, np.inf)[0]
            ratios.append(ratio)
        assert abs(ratios[-1]-1) < 0.013
        assert ratios[0] > ratios[1] > ratios[2] > 1
        print(f"{factors} factors: normalized log^{factors}/{factorial(factors)} ratio {ratios[-1]:.8f}")


if __name__ == "__main__":
    verify()
