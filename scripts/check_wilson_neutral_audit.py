"""Exact finite checks for the neutral reflected-form audit."""

from fractions import Fraction as F
from itertools import combinations, product
import json


def bit(g, axis):
    assert 1 <= axis <= 3
    return (g >> (axis - 1)) & 1


def check_seams(length):
    """Read the same Z/2 plaquette background in all four clocks."""
    sites = tuple(product(range(length), repeat=4))
    planes = tuple(combinations(range(4), 2))
    last = length - 1

    def plus(x, i):
        return x[:i] + ((x[i] + 1) % length,) + x[i + 1:]

    def curl(alpha, x, i, j):
        return (alpha(x, i) ^ alpha(plus(x, i), j)
                ^ alpha(plus(x, j), i) ^ alpha(x, j))

    def background(x, i, j, g):
        return int(i == 0 and x[i] == last and x[j] == last and bit(g, j))

    checks = slides = coboundaries = 0
    for g in range(8):
        for clock in range(4):
            # Static spatial plaquettes and the one closing identification.
            for x, (i, j) in product(sites, planes):
                if clock not in (i, j):
                    sign = int(i == 0 and x[0] == last and x[j] == last
                               and bit(g, j))
                    assert sign == background(plus(x, clock), i, j, g)
                else:
                    transverse = i + j - clock
                    flip = (bit(g, transverse) if clock == 0
                            else (bit(g, clock) if transverse == 0 else 0))
                    sign = int(flip and x[clock] == last and x[transverse] == last)
                assert sign == background(x, i, j, g)
                checks += 1
    changes = []
    for axis in (1, 2, 3):
        def seam(x, i):
            return int(i == axis and x[axis] == last)

        def layer(x, i):
            return int(x[0] == 0 and seam(x, i))

        changed = 0
        for x, (i, j) in product(sites, planes):
            # A full seam preserves the untwisted plaquettes. A move of
            # the twist by one layer changes local marks on two stacks.
            assert curl(seam, x, i, j) == 0
            before = background(x, i, j, 1 << (axis - 1))
            after = int((i, j) == (0, axis) and x[axis] == last and x[0] == 0)
            change = curl(layer, x, i, j)
            assert change == before ^ after
            changed += change
            slides += 1
        assert changed == 2 * length ** 2
        changes.append(2 * changed)
        for x, i in product(sites, range(4)):
            # Moving the entire seam on an open slice is a vertex gauge.
            other = int(i == axis and x[i] == 0)
            gauge = int(x[axis] == 0) ^ int(plus(x, i)[axis] == 0)
            assert seam(x, i) ^ other == gauge
            coboundaries += 1
    return dict(side=length, four_clock_plaquettes=checks, layer_moves=slides,
                gauge_edges=coboundaries, full_plaquette_sum_losses=changes)


def check_characters():
    valid = equality = 0
    for weights in product(range(4), repeat=8):
        # The in-place Walsh transform gives the eight twisted forms.
        v = list(weights)
        for mask in (1, 2, 4):
            for g in range(8):
                if g & mask == 0:
                    i, j = v[g], v[g | mask]
                    v[g], v[g | mask] = i + j, i - j
        assert sum(v) == 8 * weights[0]
        if any(v[g] < abs(v[g | mask]) for mask in (1, 2, 4)
               for g in range(8) if g & mask == 0):
            continue
        valid += 1
        assert 0 <= weights[0] <= v[0] <= 8 * weights[0]
        equality += int(v[0] > 0 and v[0] == 8 * weights[0])
    assert (valid, equality) == (182, 3)
    return dict(arrays=4 ** 8, valid=valid, nonzero_equality=equality)


def finite_counterexample():
    # Two orbits of eight points. Character 0 has eigenvalues 1, eta.
    # Character 1 has two eigenvalues rho, and all others vanish.
    eta, rho = F(1, 100), F(1, 2)
    sites = tuple(product(range(2), range(8)))

    def mark(s):
        return 1 - 2 * s[0]

    def transfer(x, y):
        base = (1 + eta * mark(x) * mark(y)) / 2
        odd = (1 - 2 * ((x[1] ^ y[1]) & 1)) * rho * int(x[0] == y[0])
        return (base + odd) / 8

    q = {(x, y): transfer(x, y) for x in sites for y in sites}
    assert min(q.values()) > 0
    for x in sites:
        assert sum(q[x, y] for y in sites) == 1
    q2 = {(x, y): sum(q[x, t] * q[t, y] for t in sites)
          for x in sites for y in sites}
    z = sum(q2[x, y] ** 2 for x in sites for y in sites)
    assert z == 1 + eta ** 4 + 2 * rho ** 4
    forms = []
    for g in range(8):
        value = sum(mark(x) * mark(y) * q2[x, y] * q2[y, (x[0], x[1] ^ g)]
                    for x in sites for y in sites)
        assert value == 2 * eta ** 2 + 2 * (1 - 2 * (g & 1)) * rho ** 4
        forms.append(value)
    neutral = sum(forms) / 8
    assert neutral > 0 and forms[0] > 8 * neutral
    return dict(transfer="abstract two-orbit model, outside Wilson theory",
                ordinary_to_neutral_ratio=str(forms[0] / neutral),
                negative_twists=sum(x < 0 for x in forms))


def check_norms():
    # All vectors here already belong to the centered subspace.
    spectrum = (F(3, 4), F(2, 5), F(1, 7))
    p = max(spectrum)
    checked = residuals = translates = 0
    for weights in product((F(1, 8), F(1, 3), F(1)), repeat=3):
        ratios = []
        for v in product(range(-2, 3), repeat=3):
            ordinary = sum(x ** 2 for x in v)
            if not ordinary:
                continue
            masses = [sum(x ** 2 * w * r ** (2 * n)
                          for x, w, r in zip(v, weights, spectrum)) for n in range(6)]
            base, once = masses[:2]
            assert base <= ordinary <= 8 * base
            for n in range(1, 6):
                assert once ** n <= masses[n] * base ** (n - 1)
                assert masses[n] <= 8 * base * p ** (2 * n)
                checked += 1
            ratios.append(once / base)
            for s in (F(1, 2), F(2, 3)):
                if once <= s ** 2 * base:
                    residual = sum(x ** 2 * (p - r) ** 2 for x, r in zip(v, spectrum))
                    assert residual >= (p - s) ** 2 * ordinary / 8
                    residuals += 1
        assert max(ratios) == p ** 2
        for v in ((1, 2, 3), (0, 2, -1), (0, 0, 1)):
            top = max(r for r, x in zip(spectrum, v) if x)
            for j in (0, 1, 3, 8, 20):
                mass = [x ** 2 * r ** (2 * j) for x, r in zip(v, spectrum)]
                den = sum(m * w for m, w in zip(mass, weights))
                ratio = sum(m * w * r ** 2 for m, w, r
                            in zip(mass, weights, spectrum)) / den
                error2 = 8 * sum(m * (r - top) ** 2
                                 for m, r in zip(mass, spectrum)) / sum(mass)
                # Square the positive side only, keeping exact rational arithmetic.
                assert max(0, top ** 2 + ratio - error2) ** 2 <= 4 * top ** 2 * ratio
                translates += 1
    assert residuals > 0
    return dict(delayed_norms=checked, residuals=residuals,
                translates=translates, best_ratio=str(p ** 2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(dict(seams=check_seams(4), signs=check_characters(),
                          counterexample=finite_counterexample(), norms=check_norms(),
                          scope="Finite examples only"), indent=2, sort_keys=True))
