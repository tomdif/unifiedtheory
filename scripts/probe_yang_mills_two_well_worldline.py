"""Numerical checks of the quaternion geometry and open-period normalization."""

from math import atan2, cos, exp, pi, sin, sqrt
from random import Random


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def scaled(vector, scale):
    return tuple(scale * x for x in vector)


def minus(left, right):
    return tuple(a - b for a, b in zip(left, right))


def plus(left, right):
    return tuple(a + b for a, b in zip(left, right))


def squared(vector):
    return dot(vector, vector)


def unit(vector):
    return scaled(vector, 1 / sqrt(squared(vector)))


def adjoint(spin, staple):
    return 4 * dot(spin, staple) ** 2 - 1


def profile():
    i = (0, 1, 0, 0)
    v2 = unit((0, 1, .1, 0))
    v3 = unit((0, 1, 0, .1))
    axes = [i, i, v2, v3, i, v3, v2, i]
    z = [scaled(axis, .99 * (-1) ** t) for t, axis in enumerate(axes)]
    h = [minus(scaled(point, 2), plus(z[t - 1], z[(t + 1) % 8]))
         for t, point in enumerate(z)]
    return z, h


def check_period():
    z, h = profile()
    c_plus, c_minus = [], []
    for t, field in enumerate(h):
        quarter = scaled(field, .25)
        real = (sqrt(1 - squared(quarter)), 0, 0, 0)
        positive, negative = plus(quarter, real), minus(quarter, real)
        assert 3.94 < sqrt(squared(field)) < 3.961
        assert abs(squared(positive) - 1) < 1e-14
        assert abs(squared(negative) - 1) < 1e-14
        assert squared(minus(field, scaled(plus(positive, negative), 2))) < 1e-26
        assert z[t] == z[-t % 8] and h[t] == h[-t % 8]
        c_plus.append(positive)
        c_minus.append(negative)

    offset = 32 - sum(squared(minus(z[(t + 1) % 8], z[t])) for t in range(8)) / 2
    assert offset >= 16.3184 - 1e-13
    rng = Random(687)
    trials = [[unit(tuple(rng.gauss(0, 1) for _ in range(4))) for _ in range(9)]
              for _ in range(256)]
    for sign in (-1, 1):
        well = [plus(z[t % 8], (sign * sqrt(1 - .99 ** 2), 0, 0, 0))
                for t in range(9)]
        trials.append(well)
        for t, s in enumerate(well[:8]):
            assert abs(squared(s) - 1) < 1e-14
            assert sign * (adjoint(s, c_plus[t]) - adjoint(s, c_minus[t])) > 0.2

    for path in trials:
        u = [minus(s, z[t % 8]) for t, s in enumerate(path)]
        action = sum(squared(minus(b, a)) for a, b in zip(u, u[1:])) / 2
        price = sum(1 - dot(a, b) for a, b in zip(path, path[1:]))
        for t, s in enumerate(path):
            weight = .5 if t in (0, 8) else 1
            p, m = c_plus[t % 8], c_minus[t % 8]
            price += weight * (4 - 2 * dot(s, p) - 2 * dot(s, m))
            formula = 16 * p[0] * dot(s, scaled(h[t % 8], .25)) * s[0]
            assert abs(adjoint(s, p) - adjoint(s, m) - formula) < 2e-14
        assert abs(price - offset - action) < 8e-14
    print(f"{len(trials)} open-period checks, original price offset {offset:.8f}")


def check_free_pair():
    # Direct Haar integration of the neutral character, independent of the Bessel formula.
    for beta in (1., 4., 32., 256.):
        normalization = fundamental = adj = 0.
        for j in range(12000):
            angle = pi * (j + .5) / 12000
            c = cos(angle)
            weight = sin(angle) ** 2 * exp(beta * (c - 1))
            normalization += weight
            fundamental += c * weight
            adj += (4 * c * c - 1) * weight / 3
        r1, r2 = fundamental / normalization, adj / normalization
        assert abs(r2 - (1 - 4 * r1 / beta)) < 4e-14
        assert 1 - r1 * r1 >= 1 / (1 + 16 * min(beta * beta / 4, beta))
        print(f"beta={beta:g}, beta times free adjoint decorrelation {beta * (1-r2):.7f}")


def check_aligned_extension(m, beta):
    delta = .01
    h_aligned = 4 - 1 / beta
    theta = [delta] * (2 * m + 1)
    for _ in range(400):
        interior = [
            atan2(sin(left) + sin(right), h_aligned + cos(left) + cos(right))
            for left, right in zip(theta, theta[2:])
        ]
        theta = [delta, *interior, delta]
    i = (0, 1, 0, 0)
    j_tilt = unit((0, 1, .1, 0))
    k_tilt = unit((0, 1, 0, .1))
    axes = [i, j_tilt, k_tilt, scaled(i, -1), k_tilt, j_tilt]
    c = [sin(t) for t in theta[:-1]] + [sin(delta)] * len(axes)
    z = [scaled(i, cos(t)) for t in theta[:-1]] + [scaled(v, cos(delta)) for v in axes]
    p = len(z)
    h = []
    for t, point in enumerate(z):
        prev, following = (t - 1) % p, (t + 1) % p
        d = (c[prev] + c[following]) / c[t]
        field = minus(scaled(point, d), plus(z[prev], z[following]))
        h.append(field)
        assert 1 / 7 < c[t] / c[prev] < 7
        assert squared(field) <= 16
        if 0 < t < 2 * m:
            assert sqrt(squared(minus(field, scaled(i, h_aligned)))) < 5e-13
    assert min(c) >= sin(delta) * 7 ** (-m)
    rng = Random(m)
    random_path = [unit(tuple(rng.gauss(0, 1) for _ in range(4))) for _ in c]
    shifts = []
    for sign in (-1, 1, 0):
        if sign:
            path = [plus(zt, (sign * ct, 0, 0, 0)) for zt, ct in zip(z, c)]
        else:
            path = random_path
        displacement = [minus(spin, point) for spin, point in zip(path, z)]
        shifted = raw = aligned_price = 0.
        for t in range(p):
            j = (t + 1) % p
            # Adjacent ratios stay bounded even where c[t] is small.
            ratio = sqrt(c[j] / c[t])
            first = scaled(displacement[t], ratio)
            second = scaled(displacement[j], 1 / ratio)
            shifted += squared(minus(first, second)) / 2
            price = 5 - dot(path[t], path[j]) - dot(path[t], h[t])
            raw += price
            if 0 < t < 2 * m:
                aligned_price += price
        if sign:
            assert abs(shifted) < 1e-25
            assert aligned_price < 2 * m / beta + .001
        shifts.append(raw - shifted)
    assert max(shifts) - min(shifts) < 1e-11
    print(f"{2*m-1} aligned sites at beta={beta:g}: verified fields and shifted action")


if __name__ == "__main__":
    check_period()
    check_free_pair()
    for half_length, strength in ((3, 100.), (8, 1e6), (20, 1e10)):
        check_aligned_extension(half_length, strength)
