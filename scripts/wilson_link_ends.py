"""Two-vertex extension of the finite Wilson continuation check.
All acceptance tests here use integer upper bounds or Arb enclosures.
"""

from hashlib import sha256
from itertools import combinations
from collections import Counter
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

sys.dont_write_bytecode = True

import wilson_vertex_closure as vc
import wilson_frontier_rows as rows
from flint import arb

DEN = vc.DEN
END = Path(__file__).with_suffix(".cpp")
G = [p for p in vc.GROUP if p[0] == 0]
assert len(G) == 48


def ceil(x, y):
    assert x >= 0 and y > 0
    return (x + y - 1) // y


def compile_cpp(source, dest):
    subprocess.run(
        ["c++", "-O3", "-Wall", "-Wextra", "-Werror", "-std=c++17", str(source), "-o", str(dest)],
        check=True,
    )


def local_input(params, shapes):
    x = rows.Rows(*params)
    x.reset()
    lines = []
    for state in rows.states():
        u, f, h, p, flat = state
        if flat:
            continue
        opts = sorted(
            (sum(t << (2 * i) for i, t in enumerate(w)), rows.up(v * x.ell, DEN))
            for w, v in x.actions(state)
        )
        lines.append([u, f, h, p, len(opts), *(x for pair in opts for x in pair)])
    data = [[len(lines)], *lines, [len(shapes)], *(vc.encode(s) for s in shapes)]
    return "".join(" ".join(map(str, a)) + "\n" for a in data)


def process(binary, params, shapes):
    stream = local_input(params, shapes)
    out = subprocess.run([binary], input=stream, text=True, stdout=subprocess.PIPE, check=True).stdout
    lines = out.splitlines()
    assert len(lines) == len(shapes)
    return lines, sha256(stream.encode()).hexdigest(), sha256(out.encode()).hexdigest()


def single(binary, shapes, params, tau):
    q = rows.Rows(*params)
    ordinary = max(rows.up(v, 10**12) for s, v in q.R.items() if rows.ordinary(s))
    assert ordinary < tau * 10**9, (ordinary, tau)
    lines, x, y = process(binary, params, shapes)
    bad = {}
    best = skip = 0
    totals = [0, 0]
    for i, (shape, v) in enumerate(zip(shapes, lines)):
        a, n1, t1, b, n2, t2 = map(int, v.split())
        assert min(n1, n2, t1, t2) >= 0
        totals[0] += t1
        totals[1] += t2
        m = len(shape[1])
        r = ceil(max(a, b) * 1000**m * 10**12, DEN * tau**m)
        if r >= 10**12:
            bad[i] = shape
        else:
            best = max(best, r)
        skip = max(skip, abs(a - b))
    return (
        dict(
            ordinary_e12=ordinary,
            single_pass_e12=best,
            needs_joint=list(bad),
            transitions=totals,
            order_diff=skip,
            input_sha256=x,
            output_sha256=y,
        ),
        bad,
    )


def corner(i):
    return 1 << (i - 2) if i > 1 else 0


def center(sh, e):
    # Relabel the selected queued link as 0 and the opposite direction as 1.
    s, t, h, d = sh
    p = next(v for v in vc.GROUP if v[e] == 0)
    u = {p[j]: n for j, n in zip(t, d)}
    ss, tt, hh = vc.image(p, s), vc.image(p, t), vc.image_edges(p, h)
    return ss, tt, hh, tuple(u[j] for j in tt)


def masks(sh):
    s, t, h, d = sh
    assert t[0] == 0
    active_queued = sum(corner(j) for i, j in h if i == 0)
    near = [i for i in s if i > 1]
    for from_s in combinations(near, d[0] - bin(active_queued).count("1")):
        yield (
            active_queued + sum(corner(i) for i in from_s),
            sum(corner(i) for i in near if i not in from_s),
            active_queued,
        )


def empty_all():
    # No active contact with S. Erase S and allow every former forbidden
    # slot. The old graph consists just of H with degrees 1 or 2 on T.
    deg = [0] * 8
    edges = []

    def rec(i):
        if i == 7:
            yield tuple(edges)
            return
        ns = [j for j in range(i + 1, 8) if vc.adjacent(i, j) and deg[j] < 2]
        for num in range(int(i == 0), 3 - deg[i]):
            for q in combinations(ns, num):
                for j in q:
                    deg[j] += 1
                    edges.append((i, j))
                yield from rec(i + 1)
                for j in q:
                    deg[j] -= 1
                    edges.pop()

    seen = set()
    all_count = reps = 0
    for h in rec(0):
        all_count += 1
        if h in seen:
            continue
        orbit = {vc.image_edges(g, h) for g in G}
        assert h in orbit and not orbit.intersection(seen)
        seen.update(orbit)
        reps += 1
        dg = Counter(i for e in h for i in e)
        t = tuple(sorted(dg))
        yield (), t, h, tuple(dg[j] for j in t)
    assert len(seen) == all_count == 55962 and reps == 1356


def starts(bad):
    a = []
    for i, shape in bad.items():
        # For the tests here H is empty or a single edge joining all of T.
        # In the latter case select an endpoint whose other end has a
        # finalized link on that active face. At least one such end exists.
        if shape[2]:
            assert shape[2] == (shape[1],) and len(shape[1]) == 2
        for e in shape[1]:
            z = center(shape, e)
            if (i, z) not in a:
                a.append((i, z))
    return a


def tables(lines, cases, tau):
    out = []
    largest = 0
    for (i, sh), line in zip(cases, lines):
        n, *items = map(int, line.split())
        assert len(items) == 5 * n
        m = len(sh[1]) - 1
        costs = {}
        for j in range(n):
            code, new, w, u = items[4 * j : 4 * j + 4]
            v = items[4 * n + j]
            assert code not in costs and 0 <= code < 4096 and min(u, v) >= 0
            assert new == sum(
                i not in sh[1] and ((code >> (2 * (i - 2))) & 3) != 0 for i in range(2, 8)
            )
            largest = max(largest, abs(u - v))
            # Cap relative to tau^m for the other old links on this end.
            # Either stop immediately, or resolve all incident active links.
            r = min(ceil(DEN * tau**new, 1000**new), ceil(max(u, v) * 1000**m, tau**m))
            costs[code] = w, r
        out.append((i, sh, list(masks(sh)), costs))
        assert out[-1][2]
    return out, largest


@lru_cache(None)
def flip(p, m):
    return sum(corner(p[i]) for i in range(2, 8) if m & corner(i))


@lru_cache(None)
def permute(p, code):
    return sum(((code >> (2 * (p[i] - 2))) & 3) << (2 * (i - 2)) for i in range(2, 8))


def joint(binary, bad, params, tau):
    cases = starts(bad) + [(-1, s) for s in empty_all()]
    lines, x, y = process(binary, params, [s for _, s in cases])
    table, diff = tables(lines, cases, tau)
    stats = []
    for i, sh, allowed, left in table:
        if i < 0:
            break
        maximum = 0
        tested = 0
        for u, uf, uh in allowed:
            counted = 0
            for j, right_sh, others, right in table:
                if right_sh[3][0] != sh[3][0] or (j < 0 and uh):
                    continue
                for v, vf, vh in others:
                    for g in G:
                        # g carries the second local frame to the first.
                        if flip(g, v) != u or bin(flip(g, vf) | uf).count("1") > 1:
                            continue
                        if uh & ~flip(g, v ^ vh):
                            continue
                        counted += 1
                        total = 0
                        for code, (w, r1) in left.items():
                            item = right.get(permute(g, code))
                            if item is None:
                                continue
                            w2, r2 = item
                            assert w2 == w
                            total += w * r1 * r2
                        maximum = max(maximum, total)
            assert counted > 0
            tested += counted
        u = ceil(maximum * 1000 * 10**12, DEN**3 * tau)
        assert 0 < u < 10**12, (i, sh, tested, u)
        stats.append(dict(index=i, centered=sh, pairings=tested, joint_ratio_e12=u))
    assert {s["index"] for s in stats} == set(bad)
    return dict(
        no_contact_orbits=1356,
        no_contact_labelled=55962,
        order_diff=diff,
        checked=stats,
        input_sha256=x,
        output_sha256=y,
    )


def verify(jobs):
    shapes, counts = vc.checked_shapes()
    assert len(shapes) == 1418 and sum(counts.values()) == 398720
    with TemporaryDirectory() as td:
        star, ends = Path(td) / "star", Path(td) / "ends"
        compile_cpp(vc.ENGINE, star)
        compile_cpp(END, ends)
        out = []
        for job in jobs:
            params, tau = job[:6], job[6]
            q, bad = single(star, shapes, params, tau)
            if bad:
                q["joint"] = joint(ends, bad, params, tau)
            q["prices_milli"] = job[:7]
            out.append(q)
            print("local", params, "joint", sorted(bad), file=sys.stderr, flush=True)
        return out
