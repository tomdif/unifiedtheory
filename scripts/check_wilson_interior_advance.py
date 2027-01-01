"""Finite checks for WILSON_INTERIOR_ADVANCE.md. No Monte Carlo simulation."""
from fractions import Fraction as F
from math import exp, log, fsum
import json


def exponents():
    p = F(1, 20)
    powers = [p / 2, F(1, 2) - 9 * p, F(1, 4) - 7 * p / 4, F(1, 2) - 2 * p]
    assert 10 * p <= F(1, 2)
    assert min(powers) == F(1, 40)
    assert powers == [F(1, 40), F(1, 20), F(13, 80), F(2, 5)]
    return [str(x) for x in powers]


def dimensions():
    for length in range(2, 514, 2):
        dim = 3 * (4 * length * (length - 1)**3 - (length - 1)**4)
        faces = 6 * length**2 * (length + 1)**2
        assert 3 * faces // 2 - dim == 42 * length**3 - 9 * length**2 + 3
    return 256


def kernel():
    samples = [[float((-1)**(j // 4)) if i == j % 4 else 0.
                for i in range(4)] for j in range(8)]
    count = 0
    for k in range(1, 9):
        weights = [1 + (j + 1)**k for j in range(8)]
        for g in (0.125, .7453, 1., 3., 10., 50.):
            raw = [(weights[i] * weights[j], [u - v for u, v in zip(x, y)])
                   for i, x in enumerate(samples) for j, y in enumerate(samples)]
            pairs = [(w * exp(-g * fsum(v*v for v in d) / 2), d) for w, d in raw]
            z = fsum(w for w, _ in pairs)
            for i in range(4):
                assert g * fsum(w * d[i]**2 for w, d in pairs) <= z * (1 + 1.e-13)
                for t in (-1., -.1, .05, .73):
                    moment = fsum(w * exp(t*g*d[i]) for w, d in pairs) / z
                    assert moment <= exp(g*t*t/2) * (1 + 1.e-13)
                    count += 1
    return count


def conditional_entropy():
    # Separate endpoint terms disappear for each fixed exterior label.
    count = 0
    for exterior in range(11):
        for g in (0., .03, .7453, 1., 2., 5.):
            c = [[log((exp(g * x * y) + 2 * exp(-g * x * y)) / 3)
                  for y in (-1., -.3, .6, 1.)] for x in (-1., .15, .7)]
            w = [[exp(t + (exterior - 5) * (.33 * i - .13 * j))
                  for j, t in enumerate(row)] for i, row in enumerate(c)]
            total = fsum(sum(row) for row in w)
            p = [[t / total for t in row] for row in w]
            a = [sum(row) for row in p]
            d = [sum(col) for col in zip(*p)]
            terms = [(t, a[i] * d[j], c[i][j])
                     for i, row in enumerate(p) for j, t in enumerate(row)]
            forward = fsum(t * log(t / u) for t, u, _ in terms)
            reverse = fsum(u * log(u / t) for t, u, _ in terms)
            diff = fsum((t-u)*v for t, u, v in terms)
            assert min(forward, reverse) >= -1.e-12
            assert abs(diff - forward - reverse) <= 1.e-12
            count += 1
    return count


if __name__ == "__main__":
    print(json.dumps({
        "variation_powers": exponents(),
        "box_counts": dimensions(),
        "gaussian_kernel_tests": kernel(),
        "conditional_entropy_tests": conditional_entropy(),
        "scope": "Finite algebra and numerical examples only"
    }, indent=2))
