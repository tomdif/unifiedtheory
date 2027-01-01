"""Independent finite checks for WILSON_SPREAD_RECTANGLES.md.

Run with Python and NumPy. No Wilson partition functions are approximated.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, factorial, prod

import numpy as np


def polynomial_kernel(rng):
    """Compute the derivative kernel without creation/annihilation operators."""
    margin = 1.0
    worst = 0.0
    checks = 0
    for dim, b in product([1, 2, 3], [0.2, 0.7, 1.0, 5.0, 11.0]):
        for _ in range(3):
            points = rng.uniform(-1, 1, (24, dim))
            G = np.exp(-b * ((points[:, None] - points[None, :]) ** 2).sum(axis=-1) / 2)
            degree = 5
            words = [
                alpha for alpha in product(range(degree + 1), repeat=dim) if sum(alpha) <= degree
            ]
            poly = {a: rng.normal() for a in words}
            deriv = np.zeros_like(G)
            for alpha in words:
                vals = np.zeros(len(points))
                for mu, c in poly.items():
                    if any(m < a for m, a in zip(mu, alpha)):
                        continue
                    coef = prod(comb(m, a) * factorial(a) for m, a in zip(mu, alpha))
                    vals += c * coef * (points ** np.subtract(mu, alpha)).prod(axis=1)
                if sum(alpha) == 0:
                    B = vals
                else:
                    deriv += np.outer(vals, vals) / (b ** sum(alpha) * prod(map(factorial, alpha)))
            residual = (deriv - (B[:, None] - B[None, :]) ** 2) * G
            # Include a nondiagonal positive semidefinite remainder H.
            H = rng.uniform(0.1, 2, (len(points), 6))
            H = H @ H.T
            for K in (residual, residual * H):
                vals = np.linalg.eigvalsh(K)
                ratio = vals[0] / vals[-1]
                assert ratio >= -2.0e-14
                worst = max(worst, -ratio)
                checks += 1
            increment = (((B[:, None] - B[None, :]) ** 2) * G * H).sum()
            bound = (deriv * G * H).sum()
            assert increment <= bound
            margin = min(margin, 1 - increment / bound)
    return dict(gram_checks=checks, max_negative_relative=worst, min_relative_slack=margin)


def paths():
    out = []
    for R in range(1, 9):
        # Descending recursion for the unconditional path flows. At a site
        # v the last step comes from v-e_i with probability v_i / |v|_1.
        loads = defaultdict(Q)
        for v in product(range(R, 2 * R), repeat=3):
            loads[v] = Q(1, R**3)
        square = Q(0)
        total = Q(0)
        for v in sorted(product(range(2 * R), repeat=3), key=sum, reverse=True):
            n = sum(v)
            if n == 0:
                break
            for i in range(3):
                if v[i]:
                    u = list(v)
                    u[i] -= 1
                    p = loads[v] * Q(v[i], n)
                    loads[tuple(u)] += p
                    square += p * p
                    total += p
        assert loads[0, 0, 0] == 1 and total == Q(3 * (3 * R - 1), 2)
        assert square <= 168
        edges = Counter()
        for x, y, z in product(range(R, 2 * R), repeat=3):
            for d, t in product((0, 6 * R), range(6 * R)):
                edges[0, x + t, y + d, z] += 1
                edges[1, x + d, y + t, z] += 1
        assert sum(edges.values()) == 24 * R**4 and max(edges.values()) <= 2 * R
        assert sum(q * q for q in edges.values()) <= 48 * R**5
        out.append(
            dict(
                R=R,
                path_sum_sq=float(square),
                square_R_sum_sq=float(Q(sum(q * q for q in edges.values()), R**5)),
            )
        )
    return out


def unit(x):
    return x / np.linalg.norm(x)


def conj(x):
    return x * np.array([1, -1, -1, -1])


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return np.array(
        [
            a * e - b * f - c * g - d * h,
            a * f + b * e + c * h - d * g,
            a * g - b * h + c * e + d * f,
            a * h + b * g - c * f + d * e,
        ]
    )


one = np.array([1.0, 0.0, 0.0, 0.0])


def chain(*u):
    z = one
    for x in u:
        z = mul(z, x)
    return z


def exp(c, x):
    return np.cos(x) * one + np.sin(x) * c


def invrot(h, a):
    return chain(conj(h), a, h)


def rotations(rng):
    # A noncommuting plaquette, with independent frames at the two x-link tails.
    err = 0.0
    for _ in range(1000):
        x, y, X, E, A, B = [unit(rng.normal(size=4)) for _ in range(6)]
        a = unit(np.r_[0.0, rng.normal(size=3)])
        u, v = rng.uniform(0, 0.3, size=2)
        Q0 = chain(x, y, conj(X), conj(E))
        c = invrot(A, a)
        d = invrot(mul(B, conj(E)), a)
        vals = []
        for sign in [-1, 1]:
            xp = mul(invrot(A, exp(a, sign * u)), x)
            Xp = mul(invrot(B, exp(a, sign * v)), X)
            lhs = chain(xp, y, conj(Xp), conj(E))[0]
            rhs = chain(exp(d, -sign * v), exp(c, sign * u), Q0)[0]
            vals.append(lhs)
            err = max(err, abs(lhs - rhs))
        z = np.linalg.norm(c - d)
        bound = (u - v) ** 2 / 2 + max(u, v) ** 2 * (z * z / 2 + z * np.linalg.norm(one - Q0))
        assert abs(Q0[0] - np.mean(vals)) <= bound + 1e-13
    assert err < 1e-13
    return dict(plaquettes=1000, max_error=err)


def lower_side(rng):
    # Compare the actual altered word with the product of rotations in
    # the root frame. The return uses the unmodified connecting path.
    err = 0.0
    for R in range(1, 13):
        a = unit(np.r_[0.0, rng.normal(size=3)])
        angle = 0.13 / R
        legs = [unit(rng.normal(size=4)) for _ in range(2 * R)]
        frames = [unit(rng.normal(size=4)) for _ in legs]
        path, start, end = [unit(rng.normal(size=4)) for _ in range(3)]
        left = chain(path, start)
        orig = left
        rotations = one
        for x, h in zip(legs, frames):
            left = chain(left, invrot(h, exp(a, angle)), x)
            C = mul(orig, conj(h))
            rotations = chain(rotations, C, exp(a, angle), conj(C))
            orig = mul(orig, x)
        lhs = chain(left, end, conj(path))
        rhs = chain(rotations, orig, end, conj(path))
        err = max(err, np.linalg.norm(lhs - rhs))
    assert err < 1e-12
    return dict(words=12, max_error=float(err))


def information(rng):
    """Test the chain rule and spectral step on a correlated reversible kernel.

    Coordinates are non-independent phases on the states of a bit cube.
    """
    worst, smallest = 0.0, 1.0
    checks = 0
    for m in [3, 4, 5]:
        states = np.array(list(product(range(2), repeat=m)))
        r = len(states)
        norm2 = (states**2).sum(1)
        dist = norm2[:, None] + norm2 - 2 * states @ states.T
        for scale in (2.0, 3.0, 4.0):
            h = rng.uniform(0.5, 2.0, size=r)
            J = np.outer(h, h) * np.exp(-scale * dist)
            J /= J.sum()
            pi = J.sum(1)
            K = J / pi[:, None]
            vals, U = np.linalg.eigh(J / np.sqrt(np.outer(pi, pi)))
            assert vals[0] > 0 and abs(vals[-1] - 1) < 1e-13
            for n in [1, 2, 4, 8, 16]:
                Jn = pi[:, None] * np.linalg.matrix_power(K, n)
                base = np.outer(pi, pi)
                I = (Jn * np.log(Jn / base)).sum()
                z = (vals ** (2 * n)).sum()
                err = abs(z - (Jn**2 / base).sum())
                B = 0.0
                total = 0.0
                for i in range(m):
                    f = np.exp(1j * np.pi * 0.88 * states[:, i])
                    g = f.copy()
                    info = 0.0
                    stride = 2 ** (m - i)
                    for a in range(0, r, stride):
                        s = slice(a, a + stride)
                        g[s] -= pi[s] @ f[s] / pi[s].sum()
                        q = Jn[s].reshape((2, -1, r)).sum(1)
                        p = np.outer(q.sum(1), q.sum(0)) / q.sum()
                        info += (q * np.log(q / p)).sum()
                    cov = (g.conj() @ Jn @ g).real
                    assert cov**2 <= 32 * info + 1e-13
                    total += info
                    B += cov**2 / 32
                    t = pi @ (abs(g) ** 2)
                    d = 1.0 - (f.conj() @ J @ f).real
                    # A nonvacuous transfer on the slower kernels.
                    if 4 * d / t < 1.0:
                        high = vals >= 1.0 - 4 * d / t
                        mass = (abs(U[:, high].T @ (g * np.sqrt(pi))) ** 2).sum()
                        assert mass >= t * t / 4 - 1e-13
                        assert cov >= t * t / 4 * (1 - 4 * d / t) ** n - 1e-13
                        checks += 1
                err = max(err, abs(I - total))
                assert err < 1e-11 and B <= I + 1e-12 and I <= np.log(z) + 1e-12
                worst = max(worst, float(err))
                smallest = min(smallest, float(1 - B / np.log(z)))
    assert checks > 0
    return dict(
        chain_tests=45, spectral_checks=checks, max_identity_error=worst, min_relative_slack=smallest
    )


def constants():
    w = Q(1, 10**10)
    u = 432 * w
    assert 4 / (1 - 24 * w) <= 5
    assert (2 * 432**2) / (1 - u) <= 400000
    assert 8 * (48 + 4 * 180 * 168 * w) + 400000 * w <= 400
    assert 2 * 216 * Q(1, 4) * (Q(1, 2) + 50 * w) <= 55
    assert Q(55, 160**2) < Q(2, 24**2)
    assert (2 * 32 + 14 + 1) ** 2 * w <= Q(1, 1000**2)
    A = 200 * 160**2
    d = Q(1, 3072)
    B = 63 * 10**9
    assert 4 * A <= B * d
    return dict(A=A, d=str(d), B=B, slope=2 * B, log_trace_amplitude=str(d**4 / 512))


if __name__ == "__main__":
    rng = np.random.default_rng(122425)
    print(
        json.dumps(
            dict(
                constants=constants(),
                gaussian=polynomial_kernel(rng),
                paths=paths(),
                plaquettes=rotations(rng),
                words=lower_side(rng),
                entropy=information(rng),
            ),
            indent=2,
        )
    )
