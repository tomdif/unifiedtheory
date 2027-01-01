"""Finite checks for WILSON_GAUSSIAN_CONTACT, including all labeled trees through size 7."""

from fractions import Fraction
from math import comb, factorial, prod
from itertools import product
from pathlib import Path
import argparse
import json
from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Assertions required")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_gaussian_contact.json"


def prufer():
    out = []
    for m in range(2, 8):
        s = sum(
            prod(factorial(1 + seq.count(u)) for u in range(m))
            for seq in product(range(m), repeat=m - 2)
        )
        ratio = Fraction(s, factorial(m - 1))
        assert ratio == Fraction(comb(3 * m - 3, m - 2), m - 1)
        assert ratio <= Fraction(27, 4) ** (m - 1)
        assert ratio.denominator == 1
        out.append(ratio.numerator)
    return out


def tree_cell():
    # Directed half-size cells, roots at all-even sites. Check the geometry on
    # an 8^4 periodic lattice so even the external outgoing cuts are distinct.
    L = 8
    dirs = range(4)

    def step(x, d):
        return tuple((a + (j == d)) % L for j, a in enumerate(x))

    def dist(x, y):
        return max(min(abs(a - b), L - abs(a - b)) for a, b in zip(x, y))

    def route(x):
        t = []
        x = list(x)
        while any(a % 2 for a in x):
            d = next(j for j in dirs if x[j] % 2)
            x[d] -= 1
            t.append((tuple(x), d))
        return t

    edges = [(x, d) for x in product(range(L), repeat=4) for d in dirs]
    tree = set(e for x, d in edges if d == 0 for e in route(x))
    assert 64 * len(tree) == 15 * len(edges)
    deps = {e: [] for e in edges}
    for e in set(edges) - tree:
        x, d = e
        deps[e].append(e)
        for t in route(x) + route(step(x, d)):
            deps[t].append(e)
    support = {e: set(v) for e, v in deps.items()}
    hits = {e: 0 for e in set(edges) - tree}
    row = max(map(len, deps.values()))
    for adj in deps.values():
        for f in adj:
            hits[f] += 1
    col = max(hits.values())
    assert row <= 64 and col <= 9
    assert max(dist(x[0], f[0]) for x, adj in deps.items() for f in adj) <= 2
    uses = {f: 0 for f in hits}
    peak = 0
    for e in edges:
        x, d = e
        for f in support[e]:
            uses[f] += 1
        for j in range(d):
            links = [e, (step(x, d), j), (step(x, j), d), (x, j)]
            sup = set().union(*(support[a] for a in links))
            peak = max(peak, len(sup))
            for f in sup:
                assert dist(x, f[0]) <= 3
                uses[f] += 1
    assert peak <= 256 and max(uses.values()) <= 63
    return dict(
        row_multiplicity=row,
        column_multiplicity=col,
        largest_face=peak,
        largest_incidence=max(uses.values()),
    )


def ceiling(x, n=0):
    return int((x * 10**n).ceil().unique_fmpz())


def proof(bits):
    ctx.prec = bits
    a, M, c = arb(22) / 100, arb(461) / 100, arb(5) / 4
    r, mu, gamma, g = 38, arb(2) / 100, arb(1) / 2, arb(1) / 10**8
    C = 10 * (2 * r + 1) ** 4
    S = C * (mu * r).exp() + 9 * 256 * 63 * 27 / g * (6 * gamma - (gamma - mu) * r).exp()
    T = arb(27) / 4 * S * arb(".25").exp()
    assert S < 846000000 and T < 7333000000
    assert g * 576 < arb(1) / 100000
    assert arb(".20").exp() < c
    assert arb(2).sqrt() ** 3 < 3
    assert 1 + (arb(2).log() * 3 / 4).exp() < 3
    assert 20 * a < M < 21 * a
    base = 4 * c / 3
    rows = []
    for original, L, cap in [(False, 26, 8 * 10**15), (True, 230, 25 * 10**206)]:
        b = arb(10) ** L
        R = (8 * (a if original else M) * b.log()).sqrt()
        eps = base * R**3 / b.sqrt()
        assert b.log() > 4 and R < 2 * b.sqrt() and eps < arb(".05")
        assert R**2 / (12 * b) < 1 / b.sqrt()
        assert 10 * c * a**2 + eps.exp() / 2 * base**2 * 105 * a**3 < 4
        assert a / 4 + 3 / b < 4
        assert base * eps.exp() * (3 * a + 9 * M) ** arb("1.5") < 500
        ratio = 500 * T / b.sqrt()
        assert ratio < arb(".367")
        anchor = 4 + 500**2 * T / (1 - ratio)
        hard = arb(0)
        if original:
            alpha = a / M
            assert eps * eps.exp() < b ** (-alpha)
            hard = 3 * T * b ** (-alpha)
            assert hard < arb(".233")
            anchor += 3 * sum((3 * T) ** (m - 1) for m in range(2, 21))
            anchor += 3 * (3 * T) ** 20 * b ** (1 - 21 * alpha) / (1 - hard)
        anchor *= (mu * r + arb(".25")).exp()
        assert anchor < cap
        assert cap * C / b < arb(".25")
        rows.append(
            dict(
                log10_b=L,
                wide=not original,
                tree_ratio_e9=ceiling(ratio, 9),
                tail_ratio_e9=ceiling(hard, 9),
                log10_anchor_e9=ceiling(anchor.log() / arb(10).log(), 9),
                kp_e18=ceiling(C * anchor / b, 18),
            )
        )
    return dict(near=C, row=ceiling(S), ratio_constant=ceiling(T), cutoffs=rows)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    opts = p.parse_args()
    a = proof(160)
    assert a == proof(256)
    blob = json.dumps(dict(prufer=prufer(), cell=tree_cell(), **a), indent=2) + "\n"
    if opts.write:
        OUT.write_text(blob)
    assert OUT.read_text() == blob
    print(blob, end="")


if __name__ == "__main__":
    main()
