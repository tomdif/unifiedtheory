"""Finite tests of the orientation and curvature bounds, independent of continuum assumptions."""
from itertools import combinations, product
from fractions import Fraction as Q
from math import cos, gcd, pi, sin
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions are required.")


def periods():
    # A unimodular column elimination gives a basis of the height kernel.
    n = 128
    basis = np.eye(4, dtype=np.int64)
    skew = basis*n
    skew[0, :2], skew[1, :2] = (n//2, n//2), (n, -n)

    def strip(torus, axis):
        lattice = torus.copy()
        heights = lattice @ axis
        while np.count_nonzero(heights) > 1:
            indices = sorted(np.nonzero(heights)[0], key=lambda i: abs(heights[i]))
            i, j = indices[:2]
            lattice[j] -= (heights[j]//heights[i])*lattice[i]
            heights = lattice @ axis
        m = np.nonzero(heights)[0][0]
        height = abs(heights[m])
        assert height == gcd(*(int(x) for x in torus @ axis))
        unit = int(axis @ axis)
        assert height % unit == 0
        lattice[m] = (height//unit)*axis
        assert round(abs(np.linalg.det(lattice))) == n**4
        return lattice

    checked = 0
    for torus in [basis*n, skew]:
        directions = list(basis)+[a+sign*b for a, b in combinations(basis, 2)
                                  for sign in (-1, 1)]
        for v in directions:
            new = strip(torus, v)
            assert np.all(new % (n//4) == 0)
            for axis in basis:
                new = strip(new, axis)
            assert np.all(new % (n//4) == 0)
            assert np.max((new != 0).sum(axis=1)) == 1
            checked += 1
    return checked


def fourier():
    count = 0
    for n in (8, 12, 32, 76, 128):
        for r in (0, .125, .47, .93, .99993, 1):
            terms = [r**(m-1)+r**(n-1-m) for m in range(1, n)]
            def kernel(a):
                return sum(cos(a*m)*t for m, t in enumerate(terms, 1))
            for j in range(1, n):
                p = 2*pi*j/n
                v = kernel(p)-kernel(pi)
                formula = 2*(1+cos(p))*(1-r**n)*(1-r*r)/((1-2*r*cos(p)+r*r)*(1+r)**2)
                assert abs(v-formula) <= 2e-10
                assert v*sin(p/2)**2 <= 2*(kernel(pi/2)-kernel(pi))+1e-10
                count += 1
    return count


def twist():
    # A nonnegative symmetric row kernel and an involutive transverse shift.
    # The derivative of each antisymmetric insertion has zero diagonal.
    rng = np.random.default_rng(43651)
    swap = np.eye(6)[[3, 4, 5, 0, 1, 2]]
    tests = 0
    for length in (8, 11, 14, 43):
        for _ in range(14):
            x = rng.random((6, 6))
            k = x @ x.T
            k += swap @ k @ swap
            k /= np.linalg.eigvalsh(k)[-1]
            phi = rng.uniform(-1, 1, (6, 6))
            phi -= phi.T
            phi = (phi+swap @ phi @ swap)/4
            op = k*phi
            contact = k*phi**2
            kp = [np.linalg.matrix_power(k, j) for j in range(length+1)]
            hs = []
            for u in (swap, np.eye(6)):
                seq = [np.trace(contact @ kp[length-1] @ u)]
                seq += [np.trace(op @ kp[m-1] @ op @ kp[length-1-m] @ u)
                        for m in range(1, length)]
                hs.append(np.array(seq))
            h, g = hs
            assert np.all(abs(h[1:]) <= -g[1:]+1e-11)
            assert sum(-g[1:]) <= g[0]+1e-11
            for row in hs:
                spectrum = np.fft.fft(row).real/length
                assert min(spectrum) >= -1e-11
                multiplier = abs(1-np.exp(4j*pi*np.arange(length)/length))**32
                cost = spectrum @ multiplier
                assert (2*(row[0]-row[2]))**16 <= cost*row[0]**15+1e-12
            tests += 1
    return tests


def indices():
    seen = 0
    for n in [20, 24]:
        def dist(x):
            return min(x % (n//2), -x % (n//2))
        for x in product(range(n//2), repeat=4):
            r = max(map(dist, x))
            z = max(x, key=dist)
            for y in x:
                if dist(y)*2 < r:
                    assert 2*min(dist(z+y), dist(z-y)) >= r
                    seen += 1
    return seen


def mixture():
    checks = 0
    for n in range(4, 32):
        for r in (Q(1, 3), Q(1), Q(7, 6), Q(3, 2)):
            for k in (2, 4, 8, 16):
                u = 2*k+n
                # The binomial coefficient of order k in (1+(t-1))^u.
                assert (abs(r-1)*u/(2*k))**k <= r**u+r**(-u)
                checks += 1
    return checks


if __name__ == "__main__":
    print(json.dumps(dict(period_tests=periods(), angular_tests=fourier(),
                          shifted_traces=twist(), transverse_cases=indices(),
                          gap_inequalities=mixture()), sort_keys=True, indent=2))
