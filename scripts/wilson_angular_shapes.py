"""Finite support prices for every collection through 12 traversals.

Run as part of wilson_angular_transfer.py. No floating-point price enters.
"""

from collections import Counter
from itertools import permutations, product
from math import factorial


class ShortShapes:
    def __init__(self, links, arms, neighbors, table, scale, high=369000, fallback=537730, gap_milli=630):
        assert 0 < gap_milli < 1000
        self.gap = gap_milli
        self.high = high
        self.fallback = fallback
        self.links = links
        self.scale = scale
        self.key = key = {e: i for i, e in enumerate(links)}
        self.single = Counter()
        self.shapes = {i: Counter() for i in range(4, 9)}
        self.trans = {}
        for x in product(range(5), repeat=3):
            self.trans[x] = tuple(key[tuple((a + b) % 5 for a, b in zip(x, y)), d] for y, d in links)
        self.table = [table[tuple((q >> (3 * j)) & 7 for j in range(4))] for q in range(4096)]
        adjacency = [frozenset(key[u] for u in neighbors[e]) for e in links]
        self.slot = [[0] * 375 for _ in links]
        self.extra = [[0] * 375 for _ in links]
        for i, e in enumerate(links):
            for j, u in enumerate(sum(arms[e], ())):
                self.slot[i][key[u]] = 1 << j
            assert sum(self.slot[i]) == 4095
            for j, S in enumerate(adjacency):
                self.extra[i][j] = sum(self.slot[i][l] for l in S)
        self.cases = 0

    def price(self, path):
        """Angular upper bound on a support with possible high degrees."""
        self.cases += 1
        deg = Counter(path)
        m = len(deg)
        assert 4 <= m <= 12
        scale = self.scale
        rows = []
        for i, n in deg.items():
            s = self.slot[i]
            a = sum(s[j] for j in deg)
            if n == 1:
                fill = self.extra[i]
                t = self.table
                total = scale + sum(scale if s[j] else t[a | fill[j]] for j in deg if i != j)
                r = t[a]
            else:
                r = self.high
                total = scale + sum(scale if s[j] else r for j in deg if i != j)
            rows.append((r, total))
        best = self.fallback
        for q in (0, 5, 10, 15, 20, 25, 30, 35):
            if (100 - q) * m < 400:
                break
            w = q * m * 10000
            v = w * w + sum(r * (t - 2 * w) for r, t in rows if t > 2 * w)
            p = (4000 - self.gap)**2 * v
            d = 16 * scale * (10 * (100 - q) * m - self.gap) ** 2
            best = min(best, -(-p // d))
        return best

    def observe(self, path, axes, f, r, k):
        """Restore rotations for the short loops used in collections."""
        n = len(path)
        if n == 4:
            return
        if n > 4:
            ids = tuple(self.key[e] for e in path)
            self.single[n, r, k, bin(f).count("1")] += 125 * (1, 6, 24, 48)[axes] * self.price(ids)
        if n <= 8:
            self.expand(path, axes, f, r, k)

    def expand(self, path, axes, f, r, k):
        n = len(path)
        for perm in permutations(range(3), axes):
            parity = sum(((f >> i) & 1) << a for i, a in enumerate(perm))
            for signs in product((1, -1), repeat=axes):
                image = []
                for x, d in path:
                    y = [0, 0, 0]
                    for i, a in enumerate(perm):
                        y[a] = (x[i] * signs[i] - (d == i and signs[i] < 0)) % 5
                    image.append((tuple(y), perm[d]))
                # Normalize translation by putting some link base at the origin.
                ids = tuple(self.key[e] for e in image)

                def shifted(x):
                    w = self.trans[tuple(-a % 5 for a in x)]
                    return tuple(sorted(w[l] for l in ids))

                rep = min(shifted(x) for x, d in image)
                self.shapes[n][rep, r, k, parity] += 1

    def finish(self, loops):
        # All length-four and length-five words are known explicitly.
        k0 = self.key
        base = (0, 0, 0)
        square = tuple(k0[e] for e in ((base, 0), (base, 1), ((0, 1, 0), 0), ((1, 0, 0), 1)))
        self.shapes[4][square, 0, 1, 0] = 8
        # Three planes are needed when length four is a spectator.
        for a, b in ((0, 2), (1, 2)):
            w = tuple(int(i == a) for i in range(3))
            v = tuple(int(i == b) for i in range(3))
            p = tuple(k0[e] for e in ((base, a), (base, b), (v, a), (w, b)))
            self.shapes[4][p, 0, 1, 0] = 8
        line = tuple(k0[((j, 0, 0), 0)] for j in range(5))
        full = {}
        for n, sh in self.shapes.items():
            check = Counter()
            complete = Counter()
            for (p, r, k, f), a in sh.items():
                check[n, r, k, bin(f).count("1")] += 125 * a
                for trans in self.trans.values():
                    complete[tuple(sorted(trans[j] for j in p)), r, k, f] += a
            assert check == Counter({key: w for key, w in loops.items() if key[0] == n})
            full[n] = complete
        pairs = Counter()
        for n in range(4, 7):
            if n == 4:
                first = {(square, 0, 1, 0): 3000}
            elif n == 5:
                first = {(line, 0, 3, 1): 750}
            else:
                first = {j: a * 125 for j, a in self.shapes[n].items()}
            for l in range(n, 13 - n):
                for (p, r, k, f), a in first.items():
                    for (s, t, h, g), b in full[l].items():
                        # Ordered words before division by 2n,2l and
                        # the permutation factor for coinciding lengths.
                        j = (n, r, k, l, t, h, bin(f ^ g).count("1"))
                        pairs[j] += a * b * self.price(p + s)
        triple = 0
        rest = list(full[4].items())
        for i, ((p, _, _, _), a) in enumerate(rest):
            for j in range(i + 1):
                (s, _, _, _), b = rest[j]
                triple += 3000 * a * b * (1 + (j < i)) * self.price(square + p + s)
        return self.single, pairs, triple, self.cases


def exact_totals(short, Q, rho, co, u, scale):
    from flint import arb as A

    single, pairs, triple, _ = short

    def weight(n, r, k):
        return u**n * (Q if n == 4 else co[k] * rho**r) / (2 * n)

    totals = [[A(0) for j in range(13)] for _ in range(4)]
    for (n, r, k, j), cost in single.items():
        totals[j][n] += cost * weight(n, r, k)
    for (n, r, k, l, t, h, j), cost in pairs.items():
        totals[j][n + l] += cost * weight(n, r, k) * weight(l, t, h) / (1 + (n == l))
    totals[0][12] += triple * weight(4, 0, 1) ** 3 / factorial(3)
    return [[v / (scale * m) for v in row] for m, row in zip((1, 3, 3, 1), totals)]
