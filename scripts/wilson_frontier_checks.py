#!/usr/bin/env python3
"""Two implementations of bounded-depth checks from WILSON_FRONTIER.md.

The reference uses an explicit dictionary of square -> type. It reconstructs
all incidences, forbidden faces, the queue, flatness and vertex counts on
each visit, using no packed coordinates, mutable rollbacks or encoded edges.
The two paths share the analytic price function and the rounding order.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

sys.dont_write_bytecode = True
import wilson_frontier as f

if not __debug__:
    raise RuntimeError("Assertions required")

D = f.rows.DEN
ROOT = ((0, 0, 0, 0), 0)
OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_frontier_checks.json"


def scaled(x):
    return -(-x // D)


def mul(values):
    v = D
    for x in values:
        v = scaled(v * x)
    return v


def shift(x, d, m=1):
    return (*x[:d], x[d] + m, *x[d + 1 :])


@lru_cache(None)
def incident(edge):
    x, i = edge
    return tuple((shift(x, j, n), *sorted((i, j))) for j in range(4) if i != j for n in [0, -1])


@lru_cache(None)
def boundary(square):
    x, i, j = square
    return (x, i), (shift(x, j), i), (x, j), (shift(x, i), j)


@lru_cache(None)
def others(square, edge):
    a = [x for x in boundary(square) if x != edge]
    a.sort(key=lambda x: (x[1] == edge[1], x[0]))
    assert len(a) == 3 and all(square in incident(e) for e in a)
    return tuple(a)


def types(board, edge):
    return tuple(board.get(k, -1) for k in incident(edge))


@lru_cache(None)
def state(s):
    nonempty = [i for i, x in enumerate(s) if x > 0]
    n = len(nonempty)
    h = s.count(2) + s.count(3)
    p = (s.count(1) + s.count(3)) % 2
    g = int(n == 2 and not h and nonempty[0] // 2 == nonempty[1] // 2)
    return n, s.count(0), h, p, g


def orbit(word):
    pairs = [tuple(sorted(word[j : j + 2])) for j in (0, 2, 4)]
    return sum(sorted(pairs, key=lambda t: t[::-1]), ())


def code(word):
    return sum(x * 4**i for i, x in enumerate(word))


class Reference:
    def __init__(self, tab, j):
        self.tab = tab
        self.tau = f.rows.up(f.rows.arb(j[6]) / 1000 * tab.lam / tab.ell)
        self.depth, self.cut, self.mode = j[7:]
        self.stats = [[i, 0, 0, 0, 0, 0, 0] for i in range(self.depth + 1)]
        self.moves = lru_cache(None)(self.moves)
        self.future = lru_cache(None)(self.future)
        self.cost = lru_cache(None)(self.cost)

    def cost(self, n, h, p, i, j, k, flat):
        exact = self.tab.value(n, h, p, i, j, k, flat)
        return 0 if exact is None else f.rows.up(exact * self.tab.lam)

    def moves(self, prior):
        n, _, h, p, _ = state(prior)
        assert n or prior == (-1,) * 6
        vals = defaultdict(int)
        for word in product(range(4), repeat=prior.count(-1)):
            it = iter(word)
            final = tuple(next(it) if x < 0 else x for x in prior)
            flat = state(final)[4]
            weight = self.cost(n, h, p, word.count(1), word.count(2), word.count(3), flat)
            if weight:
                vals[word if n else orbit(word)] += weight
        return sorted(vals.items(), key=lambda t: (-t[1], code(t[0])))

    def future(self, row):
        u, f0, h, p, g = row
        if not u:
            return D
        allowed = []
        for (v, f1, k, r, t), cost in self.tab.raw.items():
            if f1 < f0 or v < u or k < h or v - k < u - h:
                continue
            if v == u and (r, t) != (p, g):
                continue
            allowed.append(f.rows.up(cost * self.tab.lam))
        return min(self.tau, max(allowed))

    def cap(self, board, edge):
        return self.future(state(types(board, edge)))

    def run(self, board, done, order, mass, factor):
        d = len(done)
        s = self.stats[d]
        s[1] += 1
        q = {e for face, label in board.items() if label > 0 for e in boundary(face) if e not in done}
        if d == 0:
            q = {ROOT}
        assert len(order) == len(q) and set(order) == q
        if not q:
            return mass
        initial = scaled(mass * factor)
        if d and (d >= self.depth or initial <= self.cut):
            s[4] += 1
            return initial
        levels = Counter(z for x, i in done for z in (x, shift(x, i)))

        def key(e):
            x, i = e
            n, z, *_ = state(types(board, e))
            a, b = sorted((levels[x], levels[shift(x, i)]), reverse=True)
            score = (6 - n - z, -a, -b, -n) if self.mode == 2 else (6 - n - z, -n, -a, -b)
            return (*score, x[::-1], i)

        e = min(q, key=key)
        order = order.copy()
        k = order.index(e)
        order[k] = order[-1]
        order.pop()
        free = tuple(sq for sq in incident(e) if sq not in board)
        affected = {l for sq in free for l in others(sq, e)}
        assert len(affected) == 3 * len(free) and not affected.intersection(done)
        fixed = mul(self.cap(board, l) for l in order if l not in affected)
        slot = []
        for sq in free:
            lookup = []
            for x in range(4):
                new = {**board, sq: x}
                lookup.append(mul(self.cap(new, l) for l in others(sq, e)))
            slot.append(lookup)
        rough = total = 0
        if fixed:
            for word, price in self.moves(types(board, e)):
                nxt = scaled(mass * price)
                v = mul([fixed] + [table[x] for x, table in zip(word, slot)])
                if not v:
                    continue
                if d + 1 == self.depth or scaled(nxt * v) <= self.cut:
                    s[2] += 1
                    rough += price * v
                    continue
                newq = order + [
                    l for sq, x in zip(free, word) if x for l in others(sq, e) if l not in q
                ]
                total += self.run({**board, **dict(zip(free, word))}, done | {e}, newq, nxt, v)
                if d and total >= initial:
                    s[3] += 1
                    break
        total += scaled(mass * scaled(rough))
        s[5] += initial
        s[6] += total
        return min(total, initial) if d else total


def replay(sanitize=False):
    result = []
    with TemporaryDirectory() as td:
        binary = Path(td) / "frontier"
        cmd = ["c++", "-std=c++17", "-O1", str(f.ENGINE), "-o", str(binary)]
        if sanitize:
            cmd += [
                "-fsanitize=address,undefined",
                "-fno-omit-frame-pointer",
                "-fno-sanitize-recover=all",
            ]
        subprocess.run(cmd, check=True)
        for j in f.JOBS:
            tab = f.rows.Rows(*j[:6])
            for depth, cut, mode in ((7, D // 25000, 2), (13, D // 6000, 1)):
                trial = (*j[:7], depth, cut, mode)
                raw = tab.encode(*trial[6:])
                out = subprocess.run(
                    [binary], input=raw, text=True, check=True, stdout=subprocess.PIPE
                )
                numerator, *records = out.stdout.splitlines()
                rows = [list(map(int, s.split())) for s in records]
                py = Reference(tab, trial)
                answer = py.run({}, set(), [ROOT], D, D)
                assert int(numerator) == answer and rows == py.stats, (
                    trial,
                    answer,
                    numerator,
                    py.stats,
                    rows,
                )
                result.append({"job": trial, "root": answer, "by_depth": rows})
                print(trial[0], depth, answer, sum(r[1] for r in rows), file=sys.stderr, flush=True)
    return result


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--sanitize", action="store_true")
    args = ap.parse_args()
    data = json.dumps(replay(args.sanitize), indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(data)
    print(data, end="")
