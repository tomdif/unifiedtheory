"""Exact finite regression tests for WILSON_CONTINUUM_ADVANCE.md."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json


def diag(v):
    return tuple(tuple(x if i == j else F(0) for j in range(len(v)))
                 for i, x in enumerate(v))


def adj(a):
    # All examples are real. They need not be symmetric.
    return tuple(zip(*a))


def mul(*matrices):
    a = matrices[0]
    for b in matrices[1:]:
        a = tuple(tuple(sum(x * y for x, y in zip(row, col))
                        for col in adj(b)) for row in a)
    return a


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def combine(terms):
    terms = tuple(terms)
    ix = range(len(terms[0][1]))
    return tuple(tuple(sum(w * m[i][j] for w, m in terms) for j in ix)
                 for i in ix)


def check_columns(lam, mark, w, ticks, length, delay):
    q = lambda n: diag(tuple(x ** n for x in lam))
    z = tr(q(length))
    t = delay * ticks
    d = 2 * w + t
    assert length > 2 * d + ticks
    p = tuple(a ** length / z for a in lam)
    eps = 1 - p[0]
    a = tr(mul(q(length - w), mark)) / z
    centered = combine(((1, mark), (-a, q(w))))
    assert tr(mul(q(length - w), centered)) == 0
    block = mul(adj(centered), q(t), centered)
    c = tr(mul(block, q(length - d))) / z
    c0 = tr(mul(adj(centered), centered, q(length - 2 * w))) / z
    assert c == tr(mul(adj(mark), q(t), mark, q(length - d))) / z - a * a
    fourth = tr(mul(block, q(ticks), block, q(length - 2 * d - ticks))) / z
    col = tuple(block[j][j] / x ** d for j, x in enumerate(lam))
    assert sum(m * v for m, v in zip(p, col)) == c
    assert sum(m * v * v for m, v in zip(p, col)) <= fourth
    y = sum(m * v for m, v in zip(p[1:], col[1:]))
    x = p[0] * centered[0][0] ** 2
    l1 = lam[1] if len(lam) > 1 else F(0)
    assert y ** 2 <= eps * fourth
    assert p[0] * x <= eps * y
    assert 0 <= c - x - y <= l1 ** t * c0
    assert (max(F(0), c - l1 ** t * c0) * p[0]) ** 2 <= eps * fourth


@lru_cache(None)
def spin(n):
    # Positive symmetric two-state transfer with eigenvalues 1 and 1/2.
    h = F(1, 2) ** n
    return (((1 + h) / 2, (1 - h) / 2), ((1 - h) / 2, (1 + h) / 2))


def check_quadrature(ticks, delay):
    """Compare the slab product with a direct sum over independent sites."""
    width, length, t = 6 * ticks, 64 * ticks, delay * ticks
    d = 2 * width + t
    assert 2 * d + ticks < length
    z = tr(spin(length))
    first, second = diag((F(2), F(-1))), diag((F(-2), F(3)))
    # Two disjoint bands, two possible positions in each. Both factors
    # include a four-dimensional lattice weight. Only time is varied.
    choices = [(x * y / ticks ** 8, ((i, first), (j, second)))
               for i, x in ((ticks, F(2)), (2 * ticks, F(-1)))
               for j, y in ((4 * ticks, F(-1)), (5 * ticks, F(3)))]
    op = combine((coef, mul(spin(i), m, spin(j - i), n, spin(width - j)))
                 for coef, ((i, m), (j, n)) in choices)
    assert op != adj(op)
    a = tr(mul(op, spin(length - width))) / z
    fc = combine(((1, op), (-a, spin(width))))
    block = mul(adj(fc), spin(t), fc)
    c = tr(mul(block, spin(length - d))) / z
    fourth = tr(mul(block, spin(ticks), block, spin(length - 2 * d - ticks))) / z
    choices.append((-a, ()))

    def direct(indices):
        sites = []
        coeff = F(1)
        for index, (base, orient) in zip(indices, (
                (0, -1), (t, 1), (d + ticks, -1), (d + ticks + t, 1))):
            factor, points = choices[index]
            coeff *= factor
            sites.extend((base + orient * pos, matrix) for pos, matrix in points)
        if not sites:
            return coeff
        sites.sort(key=lambda item: item[0])
        path = spin(0)
        for (pos, mark), (end, _) in zip(sites, sites[1:] + sites[:1]):
            gap = (end - pos) % length
            assert gap > 0
            path = mul(path, mark, spin(gap))
        return coeff * tr(path) / z

    ix = range(len(choices))
    assert sum(direct(ind) for ind in product(ix, repeat=2)) == c
    assert sum(direct(ind) for ind in product(ix, repeat=4)) == fourth
    # The diagonal terms of the same sum omit independent occurrences.
    assert sum(direct((i,) * 4) for i in ix) != fourth
    return len(ix) ** 2 + len(ix) ** 4


def check_defects(spectrum, k):
    """The spectrum lists eigenvalues of Q^L with multiplicity."""
    assert spectrum[0] == (F(1), 1)
    first = spectrum[1][0] if len(spectrum) > 1 else F(0)
    z = lambda n: sum(c * x ** n for x, c in spectrum)
    u = z(k) - 1
    defect = 1 - z(2 * k) / z(k) ** 2
    assert first ** k / (1 + first ** k) <= u / (1 + u) <= defect <= 2 * u
    assert u <= first ** (k - 1) * (z(1) - 1)
    assert defect >= 0 and defect < 1
    return defect


def run():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    counts = dict(centered_column_checks=0, independent_placements=0,
                  smeared_spin_cases=0, defect_checks=0, slow_decay_spectra=0)
    for lam in ((F(1),), (F(1), F(1, 2)), (F(1), F(5, 6), F(1, 3)),
                (F(1), F(7, 8), F(7, 8), F(2, 5))):
        ix = range(len(lam))
        for seed, ticks, w, delay in product(range(3), (1, 3), (2, 5), range(5)):
            mark = tuple(tuple(F((i * 7 + j * 2 + seed * (i + 1)) % 11 - 5,
                                 seed + 2) for j in ix) for i in ix)
            check_columns(lam, mark, w, ticks, 40 * ticks, delay)
            counts["centered_column_checks"] += 1
        for k in (1, 2, 3, 9):
            check_defects(tuple((x, 1) for x in lam), k)
            counts["defect_checks"] += 1
    for ticks, delay in product((1, 3), (0, 2)):
        counts["independent_placements"] += check_quadrature(ticks, delay)
        counts["smeared_spin_cases"] += 1
    for p in range(4, 101, 4):
        levels = ((F(1), 1), (F(1, 2 ** p), 2 ** p // p))
        short = check_defects(levels, 1)
        long = check_defects(levels, p)
        assert F(1, 2 * p + 1) <= short <= F(2, p)
        assert 0 < long <= F(2, p * 2 ** (p * (p - 1)))
        counts["defect_checks"] += 2
        counts["slow_decay_spectra"] += 1
    return {"checks": counts, "scope": "Exact finite examples only",
            "theorem": "WILSON_CONTINUUM_ADVANCE.md"}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
