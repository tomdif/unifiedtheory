"""Finite path, Fourier and sphere checks for the two Wilson cut arguments."""
import json
from math import cosh, exp, pi, sqrt
from itertools import product as cartesian, combinations
import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O for the checks")


def quat(x):
    a, b, c, d = x
    return np.array([[a+1j*b, c+1j*d], [-c+1j*d, a-1j*b]])


def rotate(path, t):
    ang = pi*t/len(path)
    r = np.diag([np.exp(1j*ang), np.exp(-1j*ang)])
    p = np.eye(2)
    result = []
    for u in path:
        result.append(p.conj().T @ r @ p @ u)
        p = p @ u
    return result


def product(path):
    return np.linalg.multi_dot(path)


def path_checks():
    rng = np.random.default_rng(6117)
    count = 0
    for m in [3, 6, 9, 15, 38]:
        for _ in range(8):
            x = rng.normal(size=(m, 4))
            path = list(map(quat, x/np.linalg.norm(x, axis=1)[:, None]))
            v = rng.uniform(-5, 5)
            assert np.allclose(rotate(rotate(path, v), 1), rotate(path, v+1),
                               atol=1e-10, rtol=0)
            assert np.allclose(product(rotate(path, 1)), -product(path), atol=1e-10, rtol=0)
            # An internal reading, odd under one step but using only the first link.
            internal = lambda p: p[0][0, 0]**m
            assert abs(internal(rotate(path, 1))+internal(path)) < 1e-11
            # A plaquette with four moving factors, including inverse factors.
            signs = (1, -1, 1, -1)
            def plaq(t):
                r = rotate(path, t)
                a = [r[j % m] if s == 1 else rotate(path, t.conjugate())[j % m].conj().T
                     for j, s in enumerate(signs)]
                return np.trace(product(a))/2
            s = m/(18*pi)
            bound = (4*pi*s/m)**2*cosh(4*pi*s/m)/2
            assert abs((plaq(v+1j*s)-plaq(v)).real) <= bound+1e-10
            count += 1
    return count


def orbit_checks():
    rows = []
    # Conditional Wilson weight on an aligned straight periodic row.
    for b in [1, 2, 5]:
        for u in [16, 52, 64, 100, 200]:
            m = u*b
            s = m/(18*pi*b)
            assert 4*pi*s/m <= 0.25 and cosh(4*pi*s/m) <= 32/31
            cap = 2*exp(9*pi*pi/(4*u)-u/38)/(1-exp(-u/9))
            assert min(cap, 1) <= 4*exp(-u/38)
            peak = 0
            for off in [0, 0.07, 0.32, 0.5, 0.75]:
                k = np.arange(2*m)
                logw = 6*b*m*np.cos(pi*(k+off)/m)
                w = np.exp(logw-logw.max())
                ratio = abs(w[::2].sum()-w[1::2].sum())/w.sum()
                assert ratio <= cap+1e-10
                peak = max(peak, ratio)
            rows.append(dict(b=b, m=m, observed=float(f"{peak:.7g}"),
                             upper=float(f"{min(1, cap):.7g}")))
    return rows


def sphere_checks():
    # S^3 marginal t=x_0, q=Q e_0 and J proportional to exp(c*t).
    # Integrate by Gauss-Chebyshev quadrature of the second kind.
    u = pi*np.arange(1, 401)/401
    t = np.cos(u)
    count = 0
    for b in [1, 2, 10, 100]:
        for c in [0, -1.4*b, 2*b, 5*b]:
            for q in [0.15, 1, 2]:
                w = np.sin(u)**2*np.exp(c*t-abs(c))
                w /= w.sum()
                v2 = q*q*(1-t*t)
                A = q*(-3*t+c*(1-t*t))
                assert abs(w@A) < 1e-10
                rhs = 3*(q*t)**2+(2+c*t)*v2
                assert abs(w@(A*A-rhs)) < 1e-9
                assert w@(A*A) <= (3+18*b)*q*q
                count += 1
    return count


def rectangles():
    counts = []
    for dims in [(5, 6, 7), (3, 4, 5, 6)]:
        seen = set()
        for x in cartesian(*(range(n) for n in dims)):
            for i, j in combinations(range(len(dims)), 2):
                for l in range(1, (dims[i]+1)//2):
                    for k in range(1, (dims[j]+1)//2):
                        lines = set()
                        for direction, side, length in [(i, j, k), (j, i, l)]:
                            for step in [0, length]:
                                p = list(x)
                                p[direction] = None
                                p[side] = (p[side]+step) % dims[side]
                                lines.add(tuple(p))
                        key = frozenset(lines)
                        assert len(key) == 4 and key not in seen
                        seen.add(key)
        counts.append(len(seen))
    for m in (1, 2, 14, 567, 10**8):
        for j in range(1, 101):
            d = j/(400*m)
            cost = d+(m-1)*d*sqrt(1+d)+m*d*d
            assert cost <= 2*m*d <= 0.5+1e-15
    return dict(line_sets=counts, variance_tests=500)


if __name__ == "__main__":
    print(json.dumps(dict(paths=path_checks(), orbits=orbit_checks(),
                          spheres=sphere_checks(), rectangles=rectangles()), indent=2, sort_keys=True))
