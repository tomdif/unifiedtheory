"""Finite examples for the row packing and temporal bounds in WILSON_ODD_GRID.md."""
from fractions import Fraction as Q
from random import Random
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions are required.")


def packing():
    cases = 0
    for d in (2, 4, 6, 8):
        for n in (8*d, 13*d+3, 21*d-1):
            for step in range(4*d, 6*d):
                centers = list(range(0, n-step+1, step))
                for start in centers:
                    occupied = set()
                    for other in centers:
                        if start == other:
                            continue
                        m = (other-start) % n
                        row = set(range(m-2*d+1, m+2*d))
                        assert len(row) == 4*d-1 and not occupied.intersection(row)
                        assert min(row) >= d and max(row) <= n-d
                        occupied.update(row)
                        cases += 1
    return cases


def covariance():
    rng = Random(673235)
    cases = 0
    for d in (2, 4, 6):
        for n in (12*d+1, 24*d, 32*d+3):
            mats = [np.array([[1., 0.], [0., 0.]]), np.array([[1., 1.], [1., 1.]])]
            assert np.linalg.norm(mats[0]@mats[1]-mats[1]@mats[0]) > 1
            H = np.zeros((n, 2, 2))
            for v, p in zip(mats, (0.9, 0.995)):
                for r in range(d, n-d+1):
                    H[r] += v*(p**(r-d)+p**(n-d-r))
            C = -H.copy()
            C[0] = H.sum(axis=0)+np.eye(2)
            assert np.linalg.eigvalsh(np.fft.fft(C, axis=0)).min() >= -1e-8
            for _ in range(12):
                z = [0]
                while True:
                    j = z[-1]+rng.randrange(4*d, 6*d+1)
                    if j > n-4*d:
                        break
                    z.append(j)
                for start in z:
                    total = sum(H[(i-start) % n] for i in z if i != start)
                    assert np.linalg.eigvalsh(C[0]*(2*d-1)/(4*d-1)-total).min() >= -1e-8
                cross = np.block([[C[(j-i) % n] for j in z] for i in z])
                diag = np.kron(np.eye(len(z)), C[0])
                assert np.linalg.eigvalsh(cross-0.5*diag).min() >= -1e-8
                assert np.linalg.eigvalsh(1.5*diag-cross).min() >= -1e-8
                cases += 1
    return cases


def time_filter():
    count = 0
    for j in (1, 2, 3, 8, 17, 60):
        for p in (Q(0), Q(1, 2), Q(3, 4), Q(99, 100), Q(1)):
            a = sum(p**abs(i-k) for i in range(j) for k in range(j))/j**2
            assert p**j <= a <= 1
            if p < 1:
                assert a <= (1+p)/((1-p)*j)
            count += 1
    return count


if __name__ == "__main__":
    print(json.dumps(dict(packed_intervals=packing(), covariance_matrices=covariance(),
                          exact_time_filters=time_filter()), sort_keys=True, indent=2))
