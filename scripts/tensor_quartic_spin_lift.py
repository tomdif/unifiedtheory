"""Check the local square completion, redundant operator and spin lower symbol."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod, sqrt

import numpy as np

from tensor_quartic_exchange import EYE, contract, curvature_blocks, twice_connection


def strain(h, d):
    k = np.zeros_like(d)
    for m, i in product(range(3), repeat=2):
        term = np.outer(h[i], d[i, m])
        k[m] += -h[m, i]*d[i] + term + term.T
    return k


def missing_potential(h, d):
    # -8 B4 minus the bare-square quartic. These are real-space derivatives.
    g13, g22, hg12, h2g11 = curvature_blocks(h, d)
    geometric = -F(4*g13+3*g22-12*hg12+6*h2g11, 6)
    return geometric - F(np.sum(strain(h, d)**2), 2)


def symmetric_basis():
    basis = []
    for i in range(3):
        for j in range(i, 3):
            unit = np.zeros((3, 3), dtype=object)
            unit[i, j] = unit[j, i] = 1
            basis.append(unit)
    return basis


def check_local_square():
    rng = np.random.default_rng(581)
    basis = symmetric_basis()
    jets = [axis[:, None, None]*v for axis in EYE for v in basis]
    for _ in range(5):
        h = sum(int(rng.integers(-3, 4))*v for v in basis)
        d = sum(int(rng.integers(-3, 4))*v for v in jets)
        p = sum(int(rng.integers(-3, 4))*v for v in basis)
        # The factor 1/4 gives half the directional derivative of an exact
        # quadratic. Orthogonal basis elements have squared norm 1 or 2.
        m = np.zeros_like(d)
        for unit in jets:
            difference = missing_potential(h, d+unit)-missing_potential(h, d-unit)
            m += unit*(difference/(4*np.sum(unit**2)))
        assert np.sum(d*m) == missing_potential(h, d)
        comm = h @ p - p @ h
        assert np.sum(p*(h @ comm-comm @ h)) == np.sum(comm**2)
    print("Positive local squares reproduce the spatial and kinetic quartics")


def polarized_points(basis):
    return [*basis, *(a+b for a, b in combinations(basis, 2))]


def check_redundant_operator():
    basis = symmetric_basis()
    jets = [axis[:, None, None]*v for axis in EYE for v in basis]
    # The residual is quadratic separately in h and d. This product of
    # polarization sets determines *every* coefficient, with no TT restrictions.
    for h, d in product(polarized_points(basis), polarized_points(jets)):
        a, _, c, e = curvature_blocks(h, d)
        d3 = d @ h @ h + h @ d @ h + h @ h @ d
        assert a-3*c+3*e == contract(EYE, twice_connection(d), twice_connection(d3))
    print("Redundant spatial contraction certified on all 3,591 biquadratic coefficients")


def partitions(length):
    if length == 0:
        yield ()
        return
    for blocks in partitions(length-1):
        yield (*blocks, (length-1,))
        for j, block in enumerate(blocks):
            yield (*blocks[:j], (*block, length-1), *blocks[j+1:])


def check_operator_source():
    # Exact cell-index counting for an ordered, noncommuting quadratic
    # source on a two-state slice of the seven-state active spin cell.
    q, p = 1/3, 1/2
    z = (q+1j*p)/sqrt(2)
    matrices = {"q": np.array([[0, 1], [1, 0.]]),
                "p": np.array([[0, -1j], [1j, 0]])}
    weighted_residuals = []
    for capacity in (16, 256, 4096, 65536):
        occupation = sqrt(capacity)
        penalty = sqrt(occupation)
        probability = (2*occupation*abs(z)**2/capacity)/(1+sqrt(1-4*occupation*abs(z)**2/capacity))
        state = np.array([sqrt(1-probability), sqrt(occupation/capacity)*z/sqrt(1-probability)])

        def word(names):
            total = 0j
            for blocks in partitions(len(names)):
                value = prod(capacity-j for j in range(len(blocks)))
                for block in blocks:
                    cell = np.eye(2)
                    for index in block:
                        cell = cell @ matrices[names[index]]
                    value *= np.vdot(state, cell @ state)
                total += value
            return total/(2*capacity*occupation)**(len(names)/2)

        assert abs(word("q")-q) < 1e-12 and abs(word("p")-p) < 1e-12
        source = (word("qp")+word("pq"))/2
        square = sum(word(a+b) for a, b in product(("qp", "pq"), repeat=2))/4
        residual = square - 2*q*p*source + (q*p)**2
        assert abs(residual.imag) < 1e-11 and 0 < residual.real < 1/occupation
        weighted_residuals.append(penalty*residual.real)
    assert all(b < a for a, b in zip(weighted_residuals, weighted_residuals[1:]))
    print("Weighted squared operator-source residual on product spin states:",
          ", ".join(f"{r:.6f}" for r in weighted_residuals))


if __name__ == "__main__":
    check_local_square()
    check_redundant_operator()
    check_operator_source()
