"""Exact sitewise translation-charge test in §205."""

from itertools import combinations
import numpy as np


def comm(a, b):
    return a @ b - b @ a


def two_fermion_lift(op):
    """Restriction of op ⊗ I + I ⊗ op to the antisymmetric sector."""
    size = len(op)
    pairs = list(combinations(range(size), 2))
    out = np.zeros((len(pairs), len(pairs)), dtype=int)
    for row, (i, j) in enumerate(pairs):
        for col, (k, l) in enumerate(pairs):
            out[row, col] = (op[i, k]*(j == l) + op[j, l]*(i == k)
                             - op[i, l]*(j == k) - op[j, k]*(i == l))
    return out


def charges(side):
    identity = np.eye(side**2, dtype=int)
    shifts = [np.roll(identity.reshape(side, side, -1), 1, axis=axis).reshape(identity.shape)
              for axis in (0, 1)]
    derivatives = [s - s.T for s in shifts]
    assert not np.any(comm(*derivatives))
    total_square = np.zeros_like(identity)
    cross_square = np.zeros_like(identity)
    for x in range(side**2):
        projector = np.outer(identity[x], identity[x])
        a, b = [projector @ d + d @ projector for d in derivatives]
        assert np.array_equal(comm(b, comm(b, a)), -2*a)
        assert np.array_equal(comm(a, comm(a, b)), -2*b)
        total_square -= a @ a
        if side >= 5:
            u, v = divmod(x, side)
            y = ((u+1) % side)*side + (v+1) % side
            remote = np.outer(identity[y], identity[y])
            remote_b = remote @ derivatives[1] + derivatives[1] @ remote
            cross = comm(a, remote_b)
            isolated = np.outer(identity[x], identity[y]) - np.outer(identity[y], identity[x])
            assert np.array_equal(cross, isolated) or np.array_equal(cross, -isolated)
            cross_square -= cross @ cross
        if x == 0 and side == 3:
            aa, bb = two_fermion_lift(a), two_fermion_lift(b)
            assert np.array_equal(comm(bb, comm(bb, aa)), -2*aa)
    # -a² contains 2 |x><x| at every center, also when the side is even.
    assert np.linalg.eigvalsh(total_square)[0] >= 2-1e-12
    if side >= 5:
        assert np.array_equal(cross_square, 2*identity)
    return np.linalg.eigvalsh(total_square)[0]


if __name__ == "__main__":
    for side in (3, 4, 5):
        print(f"{side}x{side}: double commutator exact; "
              f"minimum one-particle sum of current squares {charges(side):.8f}")
