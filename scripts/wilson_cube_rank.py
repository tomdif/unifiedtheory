"""Exact finite controls for WILSON_CUBE_RANK.md. No Wilson sampling or pressure estimate."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from math import isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_cube_rank.json"


def outer():
    """Gaussian integer 2-vectors with integer norms, including the zero vector."""
    table = []
    for v in product(range(-2, 3), repeat=4):
        r2 = sum(x * x for x in v)
        r = isqrt(r2)
        if r * r != r2:
            continue
        a, b, c, d = v
        mat = (a * a + b * b, c * c + d * d, a * c + b * d, b * c - a * d)
        table.append((v, tuple(F(x, r or 1) for x in mat)))
    worst, off = F(0), F(0)
    for (v, x), (u, y) in combinations(table, 2):
        s = sum((a - b) ** 2 for a, b in zip(v, u))
        p, q, a, b = (j - k for j, k in zip(x, y))
        L = (p * p + q * q + 2 * a * a + 2 * b * b) / s
        D = (a * a + b * b) / s
        assert L <= 2 and D <= 1
        worst = max(worst, L)
        off = max(off, D)
    return dict(
        vectors=len(table), pairs=len(table) * (len(table) - 1) // 2, HS2=str(worst), entry2=str(off)
    )


def columns():
    """Use orthogonal Walsh functions with complex phases and a change of density.
    The point masses are rational squares. The common factor in the Bessel sum
    is squared only after summing, with rational arithmetic throughout.
    """
    n = 16

    def walsh(i, x):
        return (-1) ** (bin(i & x).count("1"))

    count = 0
    peak = F(0)
    for base in (1, 10, 10**6):
        d = [base ** (x % 4) for x in range(n)]
        # pi=d^2/sum(d^2), f_i=walsh_i*sqrt(sum(d^2)/n)/d.
        # psi(x)=g(x)*sqrt(sum(d^2)/sum(d^2*g^2)).
        for y in range(n):
            g = [walsh(y, x) * (1 + x % 5) for x in range(n)]
            norm = sum(a * a * b * b for a, b in zip(g, d))
            for r in (1, 2, 3, 4, 7, 8, 13, 15, 16):
                total = 0
                for i in range(r):
                    for j in range(r):
                        # The character phases i^(i-j) are constant in x and have norm 1.
                        total += (
                            sum(a * b * walsh(i ^ j, x) for x, (a, b) in enumerate(zip(d, g))) ** 2
                        )
                q = F(total, n * r * norm)
                assert q <= 1
                if r == n:
                    assert q == 1
                peak = max(peak, q)
                count += 1
    return dict(checks=count, max_sum=str(peak), density_ratio=str(10**36))


def tree():
    """Split by congruence, skipping all common low bits, and verify each charge."""
    d = 144

    def difference(p, q):
        return tuple(x - y for x, y in zip(p, q))

    def level(v):
        if any(x % d for x in v):
            return -1
        return min(((abs(x // d) & -abs(x // d)).bit_length() - 1) for x in v if x)

    cases = []
    for stride in (1, 73, 419):
        for pattern in range(3):
            size = 96
            if pattern == 0:
                momenta = [(d << (stride * (i // 2)), 0, 0) for i in range(size)]
            elif pattern == 1:
                momenta = [
                    tuple(
                        d * ((-1) ** j) * sum(((i >> k) & 1) << (stride * k) for k in range(j, 7, 3))
                        for j in range(3)
                    )
                    for i in range(size)
                ]
            else:
                momenta = [
                    ((i % 4) + d * (i // 3) * (1 << stride), -(d << (stride * (i % 7))), d * i)
                    for i in range(size)
                ]
            for stop in (2, 3, 6, 12):
                stack = [list(range(size))]
                leaf = 0
                counts = [0] * size
                cross = 0
                top = -1
                while stack:
                    node = stack.pop()
                    if len(node) <= stop:
                        leaf += len(node) ** 2
                        continue
                    p = momenta[node[0]]
                    a = min(level(difference(momenta[i], p)) for i in node if momenta[i] != p)
                    top = max(top, a)
                    mod = d << (a + 1)
                    groups = defaultdict(list)
                    for i in node:
                        groups[tuple(x % mod for x in momenta[i])].append(i)
                    children = sorted(groups.values(), key=len, reverse=True)
                    assert len(children) >= 2
                    stack.extend(children)
                    for k, child in enumerate(children[1:], 1):
                        assert len(child) * 2 <= len(node)
                        for i in child:
                            counts[i] += 1
                            for other in children[:k]:
                                for j in other:
                                    assert level(difference(momenta[i], momenta[j])) == a
                                    cross += 2
                assert leaf + cross == size * size
                assert leaf <= stop * size
                assert 2 ** (max(counts) - 1) * stop < size
                cases.append((cross, max(counts), top))
    return dict(
        trees=len(cases),
        ordered_charges=sum(t[0] for t in cases),
        max_cost=max(t[1] for t in cases),
        max_split=max(t[2] for t in cases),
    )


def run():
    return dict(
        sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        outer=outer(),
        columns=columns(),
        tree=tree(),
    )


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--write", action="store_true")
    text = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().write:
        OUT.write_text(text)
    print(text, end="")
