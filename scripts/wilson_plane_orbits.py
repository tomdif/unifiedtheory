"""Exact checks of finite steps in WILSON_PLANE_ORBITS.md."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement as multisets, product
import json
from pathlib import Path


def fejer():
    size, degree = 16, 24
    coeff = Counter(i - j for i in range(degree) for j in range(degree))
    for k in range(1 - degree, degree):
        assert F(coeff[k], degree) == 1 - F(abs(k), degree)
    loss = 8 * sum(F(coeff[k], degree) * k**2 for k in range(1, degree))
    direct = loss / (F(degree, size) - 1)
    assert loss == 9200 and direct == 18400

    # Independent exact pair identity on phases from (3+4i)/5.
    def mul(z, w):
        return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]

    def mag2(z):
        return z[0] ** 2 + z[1] ** 2

    def sums(z):
        return tuple(map(sum, zip(*z)))

    unit = [(F(1), F(0))]
    for _ in range(361):
        unit.append(mul(unit[-1], (F(3, 5), F(4, 5))))
    weights = [(i**2 + 13 * i) % 23 for i in range(size)]

    def energy(k):
        return mag2(sums(mul((a, 0), unit[i * k]) for i, a in enumerate(weights)))

    combined = energy(0) + 2 * sum(F(degree - k, degree) * energy(k) for k in range(1, degree))
    paired = sum(
        a * b * mag2(sums(unit[abs(i - j) * k] for k in range(degree))) / degree
        for i, a in enumerate(weights)
        for j, b in enumerate(weights)
    )
    assert paired == combined >= degree * sum(a * a for a in weights)
    return dict(
        size=size,
        degree=degree,
        coefficients=len(coeff),
        energy_loss=str(loss),
        direct_cost=str(direct),
        pairs=size**2,
    )


def overlap(h):
    # All unordered pairs of nondecreasing arrays. Both sides are permutation invariant.
    rows = list(multisets(range(4), h))
    count = equal = 0
    for a, b in multisets(rows, 2):
        pair = sum(min(x, y) for x in a for y in b)
        target = min(sum(a), sum(b))
        assert pair >= target
        count += 1
        equal += int(pair == target)
    rho, root = F(1, 600000), F(1, 750)
    assert rho < root**2
    margin = 1 - 2 * root - 4 * 18400 * h * rho
    assert margin > 0
    return dict(
        h=h,
        unordered_arrays=len(rows),
        comparisons=count,
        equal=equal,
        rho=str(rho),
        sqrt_upper=str(root),
        lower_margin=str(margin),
    )


def momenta(h, limit=7):
    signs = [s for s in product((-1, 1), repeat=3) if h == 8 or s[0] == s[1]]
    pairs = Counter((a * y, b * x, c * z) for (a, b, c), (x, y, z) in product(signs, repeat=2))
    assert sorted(pairs) == sorted(signs)
    assert set(pairs.values()) == {h}
    chars = [
        s
        for s in product((-1, 1), repeat=3)
        if all(sum(1 for i in range(3) if g[i] == s[i] == -1) % 2 == 0 for g in signs)
    ]
    assert chars == ([(-1, -1, 1), (1, 1, 1)] if h == 4 else [(1, 1, 1)])
    cases = Counter()
    for p in product(range(-limit, limit + 1), repeat=3):
        a, b, c = p
        if p == (0, 0, 0):
            continue
        if abs(a) == abs(b) or (h == 8 and c == 0):
            cases["direct"] += 1
            continue
        for x, y, z in signs:
            q = (a - z * x * b, b - z * y * a, c - z * z * c)
            assert q[2] == 0
            assert abs(q[0]) and abs(q[1])
            assert h == 8 or abs(q[0]) == abs(q[1])
            assert max(map(abs, q)) <= 2 * limit
            cases["exchange"] += 1
    # Compatible even periods large enough for all the tested products.
    for ell in (1, 2, 7):
        n = 2 * ell * (46 * limit + 1)
        assert n > 2 * 23 * ell * 2 * limit
    return dict(h=h, label_limit=limit, characters=chars, products=len(signs) ** 2, **cases)


def main():
    return dict(fejer=fejer(), overlap=list(map(overlap, (4, 8))), momenta=list(map(momenta, (4, 8))))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    text = json.dumps(main(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        (Path(__file__).resolve().parents[1] / "data" / "wilson_plane_orbits.json").write_text(text)
    print(text, end="")
