#!/usr/bin/env python3
"""Deterministic finite checks supporting WILSON_SPECTRAL_UPPER.md."""

import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from pathlib import Path
import json

OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_spectral_upper.json"


def step(x, i, direction=1):
    y = list(x)
    y[i] += direction
    return tuple(y)


def boundary(face):
    x, i, j = face
    return [((x, i), 1), ((step(x, i), j), 1),
            ((step(x, j), i), -1), ((x, j), -1)]


def tree_faces(x, i):
    """Move the extra positive i-step through all later coordinate runs."""
    faces = []
    y = x
    for j in reversed(range(i + 1, len(x))):
        for _ in range(x[j]):
            y = step(y, j, -1)
            faces.append((y, i, j))
    return faces


def check_cycles(a, k):
    edges = [(x, i) for x in product(range(k + 1), repeat=a)
             for i in range(a) if x[i] < k]
    chords = {e for e in edges if any(e[0][e[1] + 1:])}
    assert len(chords) == len(edges) - (k + 1)**a + 1
    maximum = 0
    for edge in chords:
        faces = tree_faces(*edge)
        maximum = max(maximum, len(faces))
        signs = Counter()
        for p in faces:
            for e, value in boundary(p):
                if e in chords:
                    signs[e] -= value
        assert {e: v for e, v in signs.items() if v} == {edge: 1}
    assert maximum <= 4 * k
    return {"dimension": a, "side": k, "chord_identities": len(chords),
            "maximum_filling": maximum}


def basis_product(i, j):
    """Signed quaternion basis vectors 1,i,j,k are numbered 1,2,3,4."""
    sign = -1 if i * j < 0 else 1
    i, j = abs(i), abs(j)
    if i == 1:
        return sign * j
    if j == 1:
        return sign * i
    if i == j:
        return -sign
    if (i, j) not in [(2, 3), (3, 4), (4, 2)]:
        sign *= -1
    return sign * (9 - i - j)


def check_colors():
    count = 0
    for a, x in product((2, 3, 4), repeat=2):
        for word in [(a, a, x), (a, x, a), (x, a, a)]:
            for signs in product((-1, 1), repeat=3):
                q = 1
                for i, sign in zip(word, signs):
                    q = basis_product(q, i * sign)
                assert abs(q) != 1
                count += 1
    return count


def check_stein():
    # Gaussian moments through degree four via a rational three-point quadrature
    # on {0, +/-sqrt(3)}, using degree parity to evaluate the product.
    def moment(i, j, k, l):
        powers = Counter([i, j, k, l])
        if any(p % 2 for p in powers.values()):
            return 0
        return 3 if len(powers) == 1 else 1

    examples = []
    for dim in [1, 3, 6]:
        matrix = [[(i + 2*j + i*j + j + 2*i) % 11 - 5
                   for j in range(dim)] for i in range(dim)]
        trace = sum(matrix[i][i] for i in range(dim))
        hs_sq = sum(x*x for row in matrix for x in row)
        second = sum(matrix[i][j] * matrix[k][l] * moment(i, j, k, l)
                     for i, j, k, l in product(range(dim), repeat=4))
        assert second - trace**2 == 2 * hs_sq
        examples.append({"dimension": dim, "centered_second_moment": second - trace**2})
    return examples


def check_powers():
    # Exponents expressed as powers of m. Check endpoints of each affine loss.
    for u in (Q(0), Q(4, 5)):  # s = m^u
        target = Q(5, 2) * u - 2
        assert max(Q(9, 2)*u + 2 - 6, 5*u - 4, 5*u + 1 - 6,
                   5*u - 12, u - 24) <= target
    for a in (3, 4):
        for u in (Q(0), Q(4, a + 2)):  # k = m^u
            target = (1 + Q(a, 2)) * u - 2
            assert max((2+Q(a, 2))*u-4, (a+2)*u-4, (a+2)*u-8,
                       a*u-16) <= target
    assert Q(1, 6) * 2 - Q(1, 2) == -Q(1, 6)
    assert Q(1, 6) / 8 == Q(1, 48)
    return {"direct_link_power": str(Q(4, 5*48)),
            "direct_spatial_side_power": str(Q(4, 5*48)),
            "direct_time_power": str(Q(9, 48)),
            "stronger_pressure_link_power": str(Q(4, 5*12)),
            "stronger_pressure_spatial_side_power": str(Q(4, 5*8))}


def check_aggregate():
    # A non-Wilson example. Given a uniform bit, independent readings report
    # that bit with probability p. Compare one label with a majority vote.
    p = Q(9, 16)
    n = 101
    success = sum(comb(n, j) * p**j * (1-p)**(n-j) for j in range(n//2+1, n+1))
    one = (2*p-1)**2
    aggregate = (2*success-1)**2
    assert one == Q(1, 64) and aggregate > Q(1, 2)
    return {"number_of_labels": n, "single_squared_correlation": str(one),
            "majority_squared_correlation_times_million_floor": int(10**6 * aggregate)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = {
        "scope": "Finite algebra and power checks, not Wilson spectral measurements.",
        "cycle_tests": [check_cycles(a, k) for a in (3, 4) for k in (1, 2, 4)],
        "same_color_linear_cancellations": check_colors(),
        "gaussian_hessian_tests": check_stein(),
        "powers": check_powers(),
        "non_wilson_example": check_aggregate(),
    }
    output = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUTPUT.write_text(output, encoding="utf-8")
    print(output, end="")


if __name__ == "__main__":
    main()
