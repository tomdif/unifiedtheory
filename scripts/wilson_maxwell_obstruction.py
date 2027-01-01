#!/usr/bin/env python3
"""Finite and numerical checks of the rectangular compact Maxwell comparison."""

import json
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod

import mpmath as mp
import sympy as sp


def small_complex():
    """Two-tick sides. Distinct positive links have distinct starting sites."""
    n = 16
    directions = tuple(range(4))
    pairs = list(combinations(directions, 2))
    triples = list(combinations(directions, 3))
    gradient = sp.zeros(4*n, n)
    seams = sp.zeros(4*n, 4)
    curl = sp.zeros(6*n, 4*n)
    fluxes = sp.zeros(6*n, 6)
    closure = sp.zeros(4*n, 6*n)
    for x in range(n):
        for i in directions:
            gradient[4*x+i, x] = -1
            gradient[4*x+i, x ^ (1 << i)] = 1
            seams[4*x+i, i] = (x >> i) & 1
        for j, plane in enumerate(pairs):
            fluxes[6*x+j, j] = int(all((x >> i) & 1 for i in plane))
        for matrix, cells, faces in [(curl, pairs, [(i,) for i in directions]),
                                      (closure, triples, pairs)]:
            for j, cell in enumerate(cells):
                for k, i in enumerate(cell):
                    slot = faces.index(cell[:k] + cell[k+1:])
                    row = len(cells)*x+j
                    matrix[row, len(faces)*(x ^ (1 << i))+slot] = (-1)**k
                    matrix[row, len(faces)*x+slot] = -(-1)**k
    basis = gradient[:, 1:].row_join(seams)
    assert (curl*basis).is_zero_matrix
    assert (closure*curl).is_zero_matrix and (closure*fluxes).is_zero_matrix
    pinned = gradient[:, 1:]
    laplace_cofactor = int((pinned.T*pinned).det())
    det_prime = prod((4*j)**count for j, count in [(1, 4), (2, 6), (3, 4), (4, 1)])
    assert det_prime == n*laplace_cofactor
    gram = int((basis.T*basis).det())
    assert gram == n*det_prime
    # On each momentum, the full one-form Laplacian is scalar.
    laplace = gradient.T*gradient
    assert curl.T*curl + gradient*gradient.T == sp.kronecker_product(laplace, sp.eye(4))
    assert curl.rank() == 3*(n-1)
    assert curl.row_join(fluxes).rank() == 3*(n-1)+6
    assert 6*n - closure.rank() == 3*(n-1)+6
    return {"sites": n, "gradient_cofactor": laplace_cofactor,
            "closed_link_gram_determinant": gram,
            "closed_link_dimension": n+3, "curl_rank": 3*(n-1),
            "integer_flux_directions": 6}


def theta(s):
    """Direct sum, independent of the Poisson step in (6)."""
    bound = int(mp.ceil(mp.sqrt(116/s)))
    return 1 + 2*mp.fsum(mp.exp(-s*k*k) for k in range(1, bound+1))


def modes(shape):
    grids = [[4*mp.sin(mp.pi*j/l)**2 for j in range(l)] for l in shape]
    for row in product(*grids):
        if any(row):
            yield sum(row)


def transfer(shape):
    n = prod(shape)
    logdet = mp.fsum(mp.log(x) for x in modes(shape))
    count = 0
    for beta in map(mp.mpf, ["0.013", "0.25", "2.7"]):
        # Subtract the common factor (2 pi beta)^(-3N/2) from the raw logs.
        flux = mp.fsum(mp.log(theta(2*mp.pi**2*beta*n/(x*y)**2))
                       for x, y in combinations(shape, 2))
        direct = 3*mp.log(2*mp.pi*beta)/2 + mp.log(n)/2 - logdet + flux
        for i, m in enumerate(shape):
            spatial = shape[:i] + shape[i+1:]
            volume = prod(spatial)
            freq = [2*mp.asinh(mp.sqrt(x)/2) for x in modes(spatial)]
            rotor = mp.fsum(mp.log(theta(m*x*x/(2*beta*volume)))
                            + mp.log(theta(2*mp.pi**2*beta*m*x*x/volume))
                            for x in spatial)
            split = rotor - mp.fsum(m*w + 2*mp.log1p(-mp.exp(-m*w)) for w in freq)
            assert abs(direct-split) < mp.mpf("1e-32")
            count += 1
    return {"lengths": list(shape), "axis_and_stiffness_comparisons": count,
            "absolute_tolerance": "1e-32"}


def convexity():
    # pi > 3 and exp(3) > 20.
    assert sum(F(3**j, factorial(j)) for j in range(10)) > 20
    q = F(1, 20)
    upper = 2*q*(1+q)/(1-q)**3
    assert upper < F(1, 4) and 3*(1-upper) > 1
    return {"theta_second_moment_upper": str(upper), "strict_convexity": True}


def correction(shape):
    # V=1. Split the heat integral at pi and invert the shorter heat times.
    assert abs(prod(shape)-1) < mp.mpf("1e-35")

    def integrand(t):
        s = mp.pi*t
        high = mp.fprod(theta(s*x*x) for x in shape)-1
        low = mp.fprod(theta(s/(x*x)) for x in shape)-1
        return t*high + low/(t*mp.sqrt(t))

    return mp.mpf("1.5") + mp.quad(integrand, [1, 2, 4, 8, 16, 32, 64, 128])


def shape_samples():
    beta = mp.mpf("0.25")
    samples = []
    for ratio in [mp.mpf(1), mp.mpf("0.75"), mp.mpf("0.5")]:
        shape = [ratio, mp.mpf(1), 1/ratio]
        vacuum = correction(shape)
        if ratio == 1:
            cube = vacuum
            assert abs(cube-mp.mpf("1.67507382139216")) < mp.mpf("2e-13")
        else:
            assert vacuum > cube
        # Illustrative finite momentum grid. Sum nonnegative octant with symmetry.
        frequencies = [(2*mp.pi*mp.sqrt(sum((k/x)**2 for k, x in zip(p, shape))),
                        2**sum(k != 0 for k in p))
                       for p in product(range(13), repeat=3) if any(p)]
        readings = []
        for m in [2, 4, 8]:
            rotor = mp.fsum(mp.log(theta(m*x*x/(2*beta)))
                            + mp.log(theta(2*mp.pi**2*beta*m*x*x)) for x in shape)
            oscillator = -2*mp.fsum(g*mp.log1p(-mp.exp(-m*w)) for w, g in frequencies)
            readings.append(vacuum + (rotor+oscillator)/m)
        if ratio == 1:
            cube_readings = readings
        assert all(x >= y for x, y in zip(readings, cube_readings))
        assert readings[0] > readings[1] > readings[2] > vacuum
        differences = [x-y/16 for x, y in zip(readings, readings[1:])]
        assert min(differences) > 15*vacuum/16
        samples.append({"aspect_x_1_reciprocal": mp.nstr(ratio, 5),
                        "vacuum": mp.nstr(vacuum, 15),
                        "B_at_clocks_2_4_8": [mp.nstr(x, 15) for x in readings],
                        "doubling_differences": [mp.nstr(x, 15) for x in differences]})
    return {"sample_beta": str(beta), "oscillator_component_cutoff": 12,
            "cube_vacuum": mp.nstr(cube, 16),
            "doubling_infimum": mp.nstr(15*cube/16, 16), "samples": samples}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    mp.mp.dps = 42
    print(json.dumps({
        "scope": "Compact U(1) comparison. No Wilson mass estimate.",
        "cochains": small_complex(),
        "finite_transfer": transfer((3, 4, 5, 6)),
        "theta": convexity(),
        "continuum_numerics": shape_samples(),
    }, indent=2, sort_keys=True))
