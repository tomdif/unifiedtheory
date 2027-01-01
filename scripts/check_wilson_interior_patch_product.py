"""Finite checks of the channel and geometry identities, with no Wilson sampling."""
from fractions import Fraction as F
from itertools import product, permutations
from math import factorial, ceil, log2
import json
import numpy as np


def exp_upper(x, count=30):
    # Geometric majorant after term count at the first omitted term.
    assert 0 <= x < count + 2
    terms = [x**j / factorial(j) for j in range(count + 2)]
    return sum(terms[:-1]) + terms[-1] / (1 - x / (count + 2))


def scalar_costs():
    assert exp_upper(F(1, 4)) * ((1 - F(5, 64))**(-4) - 1) < F(1, 2)
    assert exp_upper(F(64, 100)) < 2
    assert exp_upper(F(3, 4)) * (exp_upper(F(1, 4)) + F(1, 4)) < 4
    # Bound each side of the dyadic noise allocation by the infinite series
    # using 1/sqrt(2) < 3/4, with an extra 1/16 for the duplicate level.
    assert 2 * F(1, 16) / (1 - F(3, 4)) + F(1, 16) < 1
    assert 4 * (16 * 4**2)**2 // 2 == 131072
    assert F(7, 2) - 3 == F(1, 2)
    assert F(9, 2) - 4 == F(1, 2)
    assert 3 * F(1, 4) == 1 - F(1, 4)
    assert 1 - 5 * F(1, 6) == F(1, 6)
    return 9


def prediction_gram(prior, likelihood):
    # Matrix of E[(E[f|output])^2] on f in the raw state basis.
    joint = prior[:, None] * likelihood
    den = joint.sum(axis=0)
    keep = den > 0
    return (joint[:, keep] / den[keep]) @ joint[:, keep].T


def gauss_gram(prior, means):
    # Observation along coordinate one with the other three coordinates zero.
    nodes, w = np.polynomial.hermite.hermgauss(96)
    z = np.sqrt(2) * nodes
    values = np.exp(means[:, None] * z - 0.5 * means[:, None]**2)
    channel = values * (w / np.sqrt(np.pi))
    assert np.max(np.abs(channel.sum(axis=1) - 1)) < 1e-12
    return prediction_gram(prior, channel)


def sign_probs(u):
    return np.column_stack(((1 + u) / 2, (1 - u) / 2))


def check_order(big, small):
    assert np.min(np.linalg.eigvalsh(big - small)) >= -1.e-12


def gauss_checks():
    count = 0
    for power in range(6):
        prior = np.arange(1., 7.)**power
        prior /= prior.sum()
        pattern = np.array([-1., -.45, 0., .012, .6, .97])
        for scale in (.001, .02, .05, .19, .5, 1., 2.):
            means = scale * pattern
            gauss = gauss_gram(prior, means)
            p = np.minimum(1., 4 * means**2)
            erasure = np.column_stack((1 - p, np.diag(p)))
            check_order(prediction_gram(prior, erasure), gauss)
            count += 1
            if scale <= .05:
                radius = 2 * scale
                # Merge untested labels into a pure erasure. This further
                # reduces prediction in these one-dimensional examples.
                probs = [(16 * radius**2)**d / factorial(d) for d in range(1, 11)]
                labels = [(1 - sum(probs)) * np.ones((6, 1))]
                for d, p0 in enumerate(probs, 1):
                    labels.append(p0 * sign_probs((means / radius)**d))
                sign = np.column_stack(labels)
                check_order(prediction_gram(prior, sign), gauss)
                count += 1
    return count


def conditional_checks():
    count = 0
    for i in range(1, 10):
        p = np.array([i / 10., 1 - i / 10.])
        q = np.array([(i + 1) / 13., (12 - i) / 13.])
        r = np.array([[.75, .25], [.19, .81]])
        t = np.array([[.2, .8], [.67, .33]])
        def rho2(x, y):
            c = prediction_gram(x, y) - np.outer(x, x)
            return np.linalg.eigvalsh(c / np.sqrt(np.outer(x, x)))[-1]
        joint = rho2(np.kron(p, q), np.kron(r, t))
        assert abs(joint - max(rho2(p, r), rho2(q, t))) < 1.e-12
        count += 1
        for tilt in range(-5, 6):
            w = np.array([-1., -.83, .07, .5, .8, .991])
            h = np.column_stack((np.cos(i*w), np.sin(i*w)))
            prior = np.exp(tilt*w)
            prior /= prior.sum()
            m = (1 + w) / 32
            signal = sign_probs(m)
            gain = prediction_gram(prior, signal) - np.outer(prior, prior)
            lhs = np.trace(h.T @ gain @ h)
            cov = h.T @ (prior * (m - prior @ m))
            rhs = (cov @ cov) / (1 - (prior @ m)**2)
            assert abs(lhs - rhs) < 1.e-13
            count += 1
    return count


def mult(a, b):
    # Signed integers 1,2,3,4 stand for the quaternion basis.
    table = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))
    return (1 if a*b > 0 else -1) * table[abs(a)-1][abs(b)-1]


def inverse(a):
    return a if abs(a) == 1 else -a


def hierarchy(n):
    m = ceil(log2(n))
    last = m - 2
    parts = [sorted(set(i*n // (2**(m-j)) for i in range(2**(m-j)+1)))
             for j in range(last+1)]
    roots = []
    for j, positions in enumerate(parts):
        mapping = []
        for l, u in zip(positions, positions[1:]):
            assert 2**j <= 2*(u-l) <= 2**(j+1)
            mapping.extend([l]*(u-l))
        roots.append(mapping)
    def root(v, j):
        return tuple(roots[j][t] for t in v)
    def link(v, axis):
        return 1 + (3*v[0] + v[1]**2 + 7*v[2] + axis*(2 + v[2])) % 4
    def path(v, w):
        result = 1
        cur = list(v)
        for axis in range(3):
            while cur[axis] != w[axis]:
                result = mult(result, link(cur, axis))
                cur[axis] = (cur[axis]+1) % n
        return result
    verts = list(product(range(n), repeat=3))
    frames = {}
    for v in verts:
        a = 1
        for j in range(last, 0, -1):
            a = mult(a, path(root(v, j), root(v, j-1)))
        frames[v] = a
    def observed(l, u):
        return mult(mult(frames[l], path(l, u)), inverse(frames[u]))
    def vec(x):
        return np.array([int(abs(x) == j) * (1 if x > 0 else -1) for j in range(1, 5)])
    counts = [dict() for _ in parts]
    for v in verts:
        for axis in range(3):
            w = tuple((t + int(k == axis)) % n for k, t in enumerate(v))
            total = np.zeros(4, dtype=int)
            for j in range(last+1):
                x, y = root(v, j), root(w, j)
                if x == y:
                    break
                key = (x, y)
                counts[j][key] = counts[j].get(key, 0) + 1
                term = vec(observed(x, y))
                if j < last:
                    l, u = root(v, j+1), root(w, j+1)
                    term -= vec(observed(l, u))
                    if l == u:
                        total += vec(1)
                total += term
            assert np.array_equal(total, vec(observed(v, w)))
    for j, sizes in enumerate(counts):
        assert max(sizes.values()) <= 4**j
        assert len(sizes) == 3*(len(parts[j])-1)**3
    return 3*len(verts)


def greedy_checks():
    # Three neighboring squares, including histories with overlap vetoes.
    squares = [(0, 1, 2, 3), (3, 4, 5, 6), (6, 7, 8, 9)]
    count = 0
    for order in permutations(squares):
        for a, d in ((1, 3), (1, 2), (4, 5)):
            stats = {}
            for bits in product((0, 1), repeat=10):
                weight = a**sum(bits) * (d-a)**(10-sum(bits))
                used = set()
                history = ()
                for square in order:
                    accept = int(used.isdisjoint(square) and all(bits[i] for i in square))
                    stats.setdefault(history, [0, 0])[accept] += weight
                    if accept:
                        used.update(square)
                    history += (accept,)
            for reject, accept in stats.values():
                assert accept*d**4 <= (reject + accept)*a**4
                count += 1
    return count


if __name__ == "__main__":
    print(json.dumps({
        "rational_budget_checks": scalar_costs(),
        "gaussian_prediction_comparisons": gauss_checks(),
        "product_and_sign_updates": conditional_checks(),
        "greedy_design_histories": greedy_checks(),
        "nested_lift_edges": sum(hierarchy(n) for n in (8, 10, 15, 16, 18, 24)),
        "scope": "Finite arithmetic, Gaussian quadrature and signed quaternion examples only"
    }, indent=2))
