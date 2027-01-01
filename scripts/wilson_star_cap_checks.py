"""Small independent square-dictionary search with explicit graph keys.
The local recursion uses incident square sets, no integer coordinate packing.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

sys.dont_write_bytecode = True
import wilson_star_caps as cert
from wilson_frontier_checks import (
    D,
    ROOT,
    Reference,
    boundary,
    incident,
    mul,
    others,
    scaled,
    shift,
    state,
    types,
    code,
)

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_star_cap_checks.json"


@lru_cache(None)
def vertex_links(x):
    return tuple((shift(x, i, j), i) for i in range(4) for j in (0, -1))


@lru_cache(None)
def vertex_faces(x):
    links = vertex_links(x)
    return tuple(
        (a, i, j)
        for i, e in enumerate(links)
        for j, h in enumerate(links[:i])
        for a in set(incident(e)).intersection(incident(h))
    )


def enlarge(q, t):
    u, h, p = q
    return u + (t != 0), h + (t > 1), (p + t) % 2


class StarReference(Reference):
    def __init__(self, tab, job):
        super().__init__(tab, job)
        self.mem = {}
        self.words = lru_cache(None)(self.words)
        self.usage = Counter()

    def words(self, q, n):
        terms = []
        for seq in product(range(4), repeat=n):
            w = self.cost(*q, seq.count(1), seq.count(2), seq.count(3), 0)
            if w:
                terms.append((seq, w))
        return sorted(terms, key=lambda a: (-a[1], code(a[0])))

    def blocks(self, tokens, edges):
        adj = [[] for t in tokens]
        for i, j in edges:
            adj[i].append(j)
            adj[j].append(i)
        nonempty = []
        isolate = []
        order = []
        for i, (u, h, p) in enumerate(tokens):
            count = len(adj[i])
            if count:
                order.append((not u, count, p, h, u, i))
            if u:
                cap = self.future((u, 6 - u - count, h, p, 0))
                (nonempty if count else isolate).append(cap)
        b = mul(isolate)
        best = mul(nonempty)
        if not nonempty or not best or not b:
            return scaled(b * best)
        labels = [x[-1] for x in sorted(order)]
        rank = {x: i for i, x in enumerate(labels)}
        key = (
            tuple(tokens[i] for i in labels),
            tuple(sorted(tuple(sorted((rank[i], rank[j]))) for i, j in edges)),
        )
        if key not in self.mem:
            v = labels[0]
            rest = tuple(ij for ij in edges if v not in ij)
            survive = {u for ij in edges for u in ij}
            current = [t if i in survive and i != v else (0, 0, 0) for i, t in enumerate(tokens)]
            nb = sorted(adj[v])
            a = 0
            for seq, w in self.words(tokens[v], len(nb)):
                for j, x in zip(nb, seq):
                    current[j] = enlarge(tokens[j], x)
                a += scaled(w * self.blocks(current, rest))
                if a >= best:
                    break
            self.mem[key] = min(a, best)
        return scaled(b * self.mem[key])

    def stars(self, board, done, e, levels):
        options = []
        links = set()
        faces = set()
        for x in levels:
            squares = [(a, i, j) for a, i, j in vertex_faces(x) if a not in board]
            assert len(vertex_faces(x)) == 24
            free_indices = {i for _, j, k in squares for i in (j, k)}
            assert len(free_indices) <= 7
            lo = D
            incident_edges = vertex_links(x)
            tokens = [(0, 0, 0)] * 8
            for i, l in enumerate(incident_edges):
                if i not in free_indices:
                    assert all(sq in board for sq in incident(l))
                    continue
                assert l not in done
                u, _, h, p, _ = state(types(board, l))
                tokens[i] = (u, h, p)
                if u:
                    lo = lo * self.cap(board, l) // D
            if not lo or not any(u for u, h, p in tokens):
                continue
            local = self.blocks(tokens, tuple((i, j) for a, i, j in squares))
            if local >= lo:
                continue
            ratio = (local * D + lo - 1) // lo
            star = {incident_edges[j] for j in free_indices}
            slots = {a for a, i, j in squares}
            options.append((ratio, x[::-1], star, slots))
        gain = []
        outside = []
        new_squares = set(incident(e)).difference(board)
        changed = {l for sq in new_squares for l in boundary(sq)} | {e}
        for ratio, rev, star, slots in sorted(options):
            if links.intersection(star) or faces.intersection(slots):
                self.usage["conflicts"] += 1
                continue
            links.update(star)
            faces.update(slots)
            gain.append(ratio)
            if not (changed.intersection(star) or slots.intersection(new_squares)):
                # C++ also excludes both endpoints of e when e has no free face.
                x = rev[::-1]
                if e not in vertex_links(x):
                    outside.append(ratio)
        if gain:
            self.usage["improved"] += 1
        if outside:
            self.usage["unchanged"] += 1
        if len(gain) > 1:
            self.usage["joint"] += 1
        return mul(gain), mul(outside)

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
        gain, outside = self.stars(board, done, e, levels)
        initial = scaled(initial * gain)
        if d and initial <= self.cut:
            s[4] += 1
            return initial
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
        total += scaled(outside * scaled(mass * scaled(rough)))
        s[5] += initial
        s[6] += total
        return min(total, initial) if d else total


def replay(sanitize=False):
    result = []
    with cert.prices(), TemporaryDirectory() as td:
        binary = Path(td) / "frontier"
        cmd = ["c++", "-std=c++17", "-O1", str(cert.ENGINE), "-o", str(binary)]
        if sanitize:
            cmd += [
                "-fsanitize=address,undefined",
                "-fno-omit-frame-pointer",
                "-fno-sanitize-recover=all",
            ]
        subprocess.run(cmd, check=True)
        for j in cert.JOBS:
            tab = cert.rows.Rows(*j[:6])
            for depth, cut, mode in ((7, D // 6500, 2), (12, D // 3000, 1)):
                trial = (*j[:7], depth, cut, mode)
                raw = tab.encode(*trial[6:])
                out = subprocess.run(
                    [binary], input=raw, text=True, check=True, stdout=subprocess.PIPE
                )
                numerator, *records = out.stdout.splitlines()
                rows = [list(map(int, s.split())) for s in records]
                py = StarReference(tab, trial)
                answer = py.run({}, set(), [ROOT], D, D)
                assert int(numerator) == answer and rows == py.stats, (
                    trial,
                    answer,
                    numerator,
                    py.stats,
                    rows,
                )
                result.append(
                    {
                        "job": trial,
                        "root": answer,
                        "by_depth": rows,
                        "stars": dict(py.usage),
                        "graphs": len(py.mem),
                    }
                )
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
