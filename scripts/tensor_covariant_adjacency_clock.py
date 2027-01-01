"""Finite graph orbits, native bond hopping, and holonomy of exchange clocks."""
from itertools import permutations, product
from math import factorial

import numpy as np
from scipy.linalg import eigh, eigvalsh, expm


def edges_on_ring(n):
    return {tuple(sorted((i, (i+1) % n))) for i in range(n)}


def laplacian(edges, basis):
    return sum((np.outer(basis[i]-basis[j], basis[i]-basis[j]) for i, j in edges),
               np.zeros((len(basis), len(basis))))


def orbit_dynamics(n):
    labels = tuple(range(n))
    identity = np.eye(n)
    edges = edges_on_ring(n)
    reference_h = laplacian(edges, identity)
    all_g = list(permutations(labels))
    for marks, expected in [((), 1), ((0,), n//2 + 1), ((0, 1), n)]:
        reps = {}
        stabs = []
        for g in all_g:
            moved = frozenset(tuple(sorted((g[i], g[j]))) for i, j in edges)
            key = (moved, tuple(g[i] for i in marks))
            reps.setdefault(key, identity[:, g])
            if moved == edges and all(g[i] == i for i in marks):
                stabs.append(identity[:, g])
        invariant = sum(stabs)/len(stabs)
        e, v = eigh(invariant)
        encoded = v[:, e > .5]
        assert len(stabs)*len(reps) == factorial(n) and encoded.shape[1] == expected
        error = 0.
        averages = np.zeros_like(reference_h)
        for (moved, _), u in reps.items():
            h = laplacian(moved, identity)
            error = max(error, np.linalg.norm(h @ u @ encoded - u @ reference_h @ encoded))
            averages += u.T @ laplacian(moved & edges, identity) @ u / len(reps)
        assert error < 1e-11
        if len(marks) == 2:
            np.testing.assert_allclose(averages, (2/(n-1))*reference_h, atol=3e-14)
            mark_position = np.array([g[0] for g in all_g])
            amplitude = np.exp(2j*np.pi*mark_position/n)
            residual = np.zeros_like(amplitude)
            for i, j in edges:
                moved_position = np.where(mark_position == i, j,
                                          np.where(mark_position == j, i, mark_position))
                residual += amplitude - np.exp(2j*np.pi*moved_position/n)
            np.testing.assert_allclose(residual, 2*(1-np.cos(2*np.pi/n))*amplitude,
                                       atol=3e-14)
            k = 2*np.pi*np.arange(n)/n
            np.testing.assert_allclose(eigvalsh(reference_h), np.sort(2*(1-np.cos(k))), atol=8e-14)
        print(f"{len(marks)} ordered markers, graph configurations {len(reps)}, "
              f"stabilizer {len(stabs)}, retained modes {expected}, intertwiner error {error:.2g}")


def cycle_ground(n):
    # Enumerate successor maps and marks. Degree squares give permutation maps.
    marks = np.array(list(product(range(n), repeat=n)), dtype=int)
    count, distance_spectrum = 0, set()
    for successor in permutations(range(n)):
        allowed = np.all((marks[:, successor]-marks) % n == 1, axis=1)
        assignments = marks[allowed]
        if len(assignments):
            distance_spectrum.add(len(set(assignments[0])))
            count += len(assignments)
    assert count == factorial(n) and distance_spectrum == {n}
    print(f"orbit selector at n={n}, {count} zero configurations, each with {n} distinct marks")


def lapse_holonomy(n):
    unit = np.eye(n)
    p = unit[:, [1, 0]+list(range(2, n))]
    q = unit[:, [0, 2, 1]+list(range(3, n))]
    for angle in (.2, .65, np.pi/2):
        u, v = expm(-1j*angle*p), expm(-1j*angle*q)
        wilson = (u @ v).conj().T @ (v @ u)
        gamma = np.arccos(1-1.5*np.sin(angle)**4)
        phases = np.sort(np.angle(np.linalg.eigvals(wilson)))
        np.testing.assert_allclose(phases, [-gamma]+[0]*(n-2)+[gamma], atol=1e-12)
        # Clock corners 0,1,2,3 have clockwise transports U,V,U*,V*.
        incidence = np.zeros((4*n, 4*n), dtype=complex)
        for i, transport in enumerate([u, v, u.conj().T, v.conj().T]):
            r = slice(i*n, (i+1)*n)
            j = (i+1) % 4
            incidence[r, r] = -transport
            incidence[r, j*n:(j+1)*n] = unit
        values = eigvalsh(incidence.conj().T @ incidence)
        assert np.count_nonzero(abs(values) < 1e-11) == n-2
        np.testing.assert_allclose(values[n-2], 2-2*np.cos(gamma/4), atol=2e-13)
        np.testing.assert_allclose((v @ u @ v.conj().T) @ v, v @ u, atol=1e-13)
        print(f"pulse {angle:.4f}, holonomy {gamma:.8f}, surviving {n-2}, "
              f"soft energy {values[n-2]:.9g}")
    # Every adjacent square acts on three consecutive positions.
    defects = []
    for i in range(n-2):
        a = unit.copy()
        b = unit.copy()
        a[:, [i, i+1]] = a[:, [i+1, i]]
        b[:, [i+1, i+2]] = b[:, [i+2, i+1]]
        defects.append(a@b - b@a)
    assert n - np.linalg.matrix_rank(np.vstack(defects)) == 1


if __name__ == "__main__":
    orbit_dynamics(6)
    cycle_ground(5)
    lapse_holonomy(6)
