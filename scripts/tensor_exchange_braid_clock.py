"""Positive asynchronous clock, its exchange braid, and conditional one-magnon motion."""

from itertools import permutations

import numpy as np
from scipy.linalg import eigvalsh


def interchange(items, i):
    result = list(items)
    result[i:i+2] = result[i:i+2][::-1]
    return tuple(result)


def physical_swaps(n):
    eye = np.eye(2**n)
    return [eye.reshape((2,)*(2*n)).swapaxes(i, i+1).reshape(eye.shape) for i in range(n-1)]


def exchange(swap, pulse):
    # Fix the phase on two aligned spins.
    return (np.eye(len(swap))+1j*pulse*swap)/(1+1j*pulse)


def history(labels, rapidities, mistune=0):
    sites = len(labels)
    configurations = sorted(set(permutations(labels)))
    dim = 2**sites
    swaps = physical_swaps(sites)
    parent = np.zeros((len(configurations)*dim,)*2, complex)
    for i in range(sites-1):
        step = np.zeros_like(parent)
        for col, old in enumerate(configurations):
            row = configurations.index(interchange(old, i))
            x, y = old[i:i+2]
            f = rapidities[x]-rapidities[y]
            f += mistune*((x, y) == (0, 2)) - mistune*((x, y) == (2, 0))
            gate = exchange(swaps[i], f)
            step[row*dim:(row+1)*dim, col*dim:(col+1)*dim] = gate
        np.testing.assert_allclose(step, step.conj().T, atol=1e-14)
        np.testing.assert_allclose(step@step, np.eye(len(step)), atol=1e-14)
        parent += (np.eye(len(step))-step)/2
    energy = eigvalsh(parent)
    return np.count_nonzero(abs(energy)<1e-10), energy[energy>1e-10][0]


def braid():
    p, q = physical_swaps(3)
    x, y, z = .41, -.73, .29
    left = exchange(p, x) @ exchange(q, y) @ exchange(p, z)
    right = exchange(q, z) @ exchange(p, y) @ exchange(q, x)
    pred = 1j*(x+z-y)*(p-q)/((1+1j*x)*(1+1j*y)*(1+1j*z))
    np.testing.assert_allclose(left-right, pred, atol=1e-14)
    assert np.linalg.matrix_rank(p-q) == 4
    assert np.linalg.norm(exchange(p, x)@exchange(q, z)-exchange(q, z)@exchange(p, x)) > .15
    for word, expected, defect in [((0,1,2),8,0), ((0,1,2),4,.18), ((0,1,0,1),16,0)]:
        number, gap = history(word, [-.32,.57,1.21], defect)
        assert number == expected
        print(f"Labels {word}, pulse defect {defect:g}: dimension {number}, first gap {gap:.8f}")


def local_counters():
    initial = [(0,3), (2,1), (1,8)]
    def follow(gates):
        readings = initial.copy()
        for i in gates:
            (a, x), (b, y) = readings[i:i+2]
            inc = int(np.sign(a-b))
            readings[i:i+2] = [(b,(y+inc)%17), (a,(x+inc)%17)]
        return readings
    assert follow([0,1,0]) == follow([1,0,1])
    assert follow([0,1,0,1,0,1]) == initial


def transport():
    cells, rounds = 450, 41
    theta = .68
    f = np.tan(theta)
    c, s = np.cos(theta), np.sin(theta)
    k = np.pi-.22
    odd = np.array([[0, np.exp(-1j*k)], [np.exp(1j*k), 0]])
    even = np.array([[0, 1], [1, 0]])
    symbol = np.exp(-2j*theta)*(c*np.eye(2)+1j*s*odd)@(c*np.eye(2)+1j*s*even)
    eps = np.arccos(c*c-s*s*np.cos(k))
    phases, modes = np.linalg.eig(symbol)
    idx = np.argmin(abs(phases-np.exp(-2j*theta+1j*eps)))
    assert abs(phases[idx]-np.exp(-2j*theta+1j*eps)) < 1e-12
    expected_speed = s*s*np.sin(k)/np.sin(eps)
    j = np.arange(cells)
    for band in (1, -1):
        vec = modes[:, idx if band==1 else 1-idx]
        env = np.exp(-((j-cells/2)/30)**2/2+1j*k*j)
        amp = (env[:,None]*vec).ravel()
        amp /= np.linalg.norm(amp)
        def center(w):
            return np.dot(j, np.sum(abs(w.reshape(cells, 2))**2, axis=1))
        start = center(amp)
        tags = np.tile([1, 0], cells)
        counts = np.zeros(len(tags), dtype=int)
        home = tags.copy()
        period = 2*rounds+1
        for _ in range(rounds):
            for parity in (0,1):
                left = np.arange(parity,len(amp)-1,2)
                gain = f*(tags[left]-tags[left+1])
                x, y = amp[left].copy(), amp[left+1].copy()
                amp[left], amp[left+1] = (x+1j*gain*y)/(1+1j*gain), (y+1j*gain*x)/(1+1j*gain)
                inc = np.sign(gain).astype(int)
                counts[left], counts[left+1] = (counts[left+1]+inc)%period, (counts[left]+inc)%period
                tags[left], tags[left+1] = tags[left+1].copy(), tags[left].copy()
        bulk = slice(2*rounds, -2*rounds)
        np.testing.assert_array_equal(tags[bulk], home[bulk])
        assert np.all(counts[bulk] == 2*rounds)
        actual = (center(amp)-start)/rounds
        assert abs(actual-band*expected_speed) < .001
        np.testing.assert_allclose(np.linalg.norm(amp), 1., atol=2e-13)
        print(f"Band {band:+d}: measured velocity {actual:.6f}, predicted {band*expected_speed:.6f} cells/round.")


if __name__ == "__main__":
    braid()
    local_counters()
    transport()
