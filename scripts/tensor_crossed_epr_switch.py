"""Finite tensor restrictions for a four-party coherent switch of Bell matchings."""

from fractions import Fraction
from itertools import product
from math import comb, sqrt

import numpy as np


MATCHINGS = (
    ((0, 1), (2, 3)),
    ((0, 3), (1, 2)),
    ((0, 2), (1, 3)),
)


def check_flag_measurements():
    identity = np.eye(2, dtype=int)
    singlet = np.array([[0, 1], [-1, 0]])
    first = np.einsum("ab,cd->abcd", singlet, singlet)
    second = np.einsum("ad,bc->abcd", identity, identity)
    target = np.einsum("ac,bd->abcd", identity, identity)
    assert np.array_equal(first + second, target)
    success = Fraction(0)
    total = Fraction(0)
    for measurement in product(range(2), repeat=4):
        even = sum(measurement) % 2 == 0
        payload = first + (1 if even else -1) * second
        # Payload Bell pairs each contribute 1/2, flag cat 1/sqrt(2),
        # and four independent Hadamard readouts 1/4.
        probability = Fraction(int(np.sum(payload**2)), 128)
        assert probability == Fraction(1 if even else 3, 32)
        if even:
            assert np.array_equal(payload, target)
            success += probability
        total += probability
    assert total == 1 and success == Fraction(1, 4)
    print(f"Heralded crossed Bell pair probability = {success}")


def check_single_unlinked_branch():
    for dim in range(2, 8):
        identity = np.eye(dim, dtype=int)
        crossed = np.einsum("ac,bd->abcd", identity, identity)
        one_branch = np.einsum("ad,bc->abcd", identity, identity)
        opposite_cut = one_branch.transpose(0, 3, 1, 2).reshape(dim**2, -1)
        assert np.linalg.matrix_rank(opposite_cut) == 1
        correction = (crossed - one_branch).reshape(dim**2, -1)
        assert np.array_equal(correction @ correction, 2 * correction)
        assert np.trace(correction) == dim * (dim - 1)
        assert np.linalg.matrix_rank(correction) == comb(dim, 2)
    print("One unlinked branch: antisymmetric remainder ranks 1, 3, 6, 10, 15, 21")


def cut_count(matching, cut):
    return sum((a in cut) != (b in cut) for a, b in matching)


def check_ranks_and_rates():
    n = 3
    dimension = 2**n
    cut_table = {}
    for bits in product(range(2), repeat=3):
        cut = {0} | {i for i, occupied in enumerate(bits, 1) if occupied}
        if len(cut) == 4:
            continue
        cuts = [cut_count(m, cut) for m in MATCHINGS]
        ranks = [dimension**count for count in cuts]
        source, target = sum(ranks[:2]), ranks[2]
        assert source >= target
        cut_table.setdefault((source, target), 0)
        cut_table[source, target] += 1
        # All four singleton cuts contribute equally to every matching.
        # A compatible family of nontrivial cuts of four parties contains
        # at most this one 2|2 split besides those singletons.
        assert cuts[2] <= max(cuts[:2])
    assert cut_table == {(16, 8): 4, (65, 64): 2, (128, 1): 1}
    print("All seven cut ranks (source, target):", cut_table)
    euclidean_bound = (n + 1) / (n * sqrt(2))
    assert 2 ** (n + 1) < 2 ** (n * sqrt(2))
    print(f"Asymptotic copies of Z^3 per switch: [{Fraction(n+1, 2*n)}, {euclidean_bound:.8f}]")
    for m in (4, 8, 20, 100, 512):
        # Split both diagonals' flows equally between their two length-two
        # paths; every edge has n*m/2 Bell pairs after projecting the flags.
        path_load = n * m // 4
        diagonal_from_paths = 2 * path_load
        assert 2 * path_load <= n * m // 2
        diagonal_from_label = (comb(m, m // 2).bit_length() - 1) // 2
        emitted = diagonal_from_paths + diagonal_from_label
        assert emitted / (n * m) <= (n + 1) / (2 * n)
    print("512-copy balanced type yields", emitted, "individual crossed Bell matchings")


if __name__ == "__main__":
    check_flag_measurements()
    check_single_unlinked_branch()
    check_ranks_and_rates()
