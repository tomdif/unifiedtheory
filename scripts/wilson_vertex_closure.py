#!/usr/bin/env python3
"""Finish all open links at a vertex, with a bound per incoming link.

See WILSON_VERTEX_CLOSURE.md for the charging argument and the two
independent counts of local boundary data. Requires python-flint and C++17.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

from flint import arb, ctx

sys.dont_write_bytecode = True
import wilson_spinfoam_pairs as pairs

if not __debug__:
    raise RuntimeError("Assertions required")

DEN = pairs.DEN
ROOT = pairs.ROOT
ENGINE = Path(__file__).with_suffix(".cpp")
AXES = tuple(range(8))
GROUP = [tuple(2*perm[i//2]+((i&1)^m[i//2]) for i in AXES)
         for perm in permutations(range(4)) for m in product(range(2), repeat=4)]


def adjacent(i, j):
    return i//2 != j//2


def image(p, labels):
    return tuple(sorted(p[i] for i in labels))


def image_edges(p, edges):
    return tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in edges))


def reps():
    """S, T, active T-T edges, total initial active counts on T.

    Take a representative at each of four stages, then restrict the group
    to the stabilizer of the representative taken. A known T-S count
    determines the number of forbidden slots contributed by S.
    """
    for n in range(1, 5):
        for S in combinations(AXES, n):
            if min(image(p, S) for p in GROUP) != S:
                continue
            fix_s = [p for p in GROUP if image(p, S) == S]
            available = [i for i in AXES if i not in S]
            for bits in product(range(2), repeat=len(available)):
                T = tuple(i for i, bit in zip(available, bits) if bit)
                if not T or min(image(p, T) for p in fix_s) != T:
                    continue
                fix_t = [p for p in fix_s if image(p, T) == T]
                counts = [sum(adjacent(i, j) for j in S) for i in T]
                options = [range(max(0, d-1), min(d, 2)+1) for d in counts]
                for pattern in product(*options):
                    if not sum(pattern) or sum(pattern) % 2:
                        continue
                    deg = dict(zip(T, pattern))
                    if min(tuple(deg[p[i]] for i in T) for p in fix_t) != pattern:
                        continue
                    fix = [p for p in fix_t if tuple(deg[p[i]] for i in T) == pattern]
                    candidates = [(i, j) for i, j in combinations(T, 2)
                                  if adjacent(i, j) and deg[i] < 2 and deg[j] < 2]

                    def generate(h, start):
                        if (all(deg[i] for i in T)
                                and all(image_edges(p, h) >= h for p in fix)):
                            stabilizer = sum(image_edges(p, h) == h for p in fix)
                            assert stabilizer and 384 % stabilizer == 0
                            yield (S, T, h, tuple(deg[i] for i in T)), 384//stabilizer
                        for r in range(start, len(candidates)):
                            i, j = candidates[r]
                            if deg[i] == 2 or deg[j] == 2:
                                continue
                            deg[i] += 1
                            deg[j] += 1
                            yield from generate(h+(candidates[r],), r+1)
                            deg[i] -= 1
                            deg[j] -= 1

                    yield from generate((), 0)


@lru_cache(None)
def degree_count(match, residual):
    """Labelled simple graphs with prescribed degrees and forbidden pairs.

    Delete the first node. Pick its exact neighbors among the later nodes
    and reduce each of their remaining degrees. No group action is used.
    """
    if not residual:
        return 1
    d, tail = residual[0], residual[1:]
    choices = [j for j, x in enumerate(tail) if x and match[0] != j+1]
    nxt = tuple(max(-1, j-1) for j in match[1:])
    if not d:
        return degree_count(nxt, tail)
    return sum(degree_count(nxt, tuple(x-int(j in picked) for j, x in enumerate(tail)))
               for picked in combinations(choices, d))


@lru_cache(None)
def count_graphs(match, capacity):
    # Pin the final degree (1 or 2), then infer the cross degree from
    # the exact internal degree. Count all final degrees with multiplicity.
    ans = 0
    options = [[(u-c, c) for u in (1, 2) for c in range(max(0, m-1), min(m, u)+1)]
               for m in capacity]
    for labels in product(*options):
        cross = sum(c for _, c in labels)
        if cross > 0 and not (cross % 2):
            ans += degree_count(match, tuple(d for d, _ in labels))
    return ans


def checked_shapes():
    assert len(set(GROUP)) == 384
    totals = Counter()
    for colors in product(range(3), repeat=8):
        S = [i for i, c in enumerate(colors) if c == 1]
        T = [i for i, c in enumerate(colors) if c == 2]
        if not (1 <= len(S) <= 4 and T):
            continue
        match = tuple(T.index(i ^ 1) if i ^ 1 in T else -1 for i in T)
        capacity = tuple(len(S) - int(i ^ 1 in S) for i in T)
        totals[len(S), len(T)] += count_graphs(match, capacity)
    orbit_counts = Counter()
    shapes = []
    for q, size in reps():
        S, T, H, deg = q
        orbit_counts[len(S), len(T)] += size
        shapes.append(q)
    assert len(set(shapes)) == len(shapes)
    for k in set(totals) | set(orbit_counts):
        assert totals[k] == orbit_counts[k], (k, totals[k], orbit_counts[k])
    return sorted(shapes), {f"{n},{m}": v for (n, m), v in totals.items() if v}


def encode(shape):
    S, T, edges, deg = shape
    mask = sum(1 << i for i in AXES if i not in S)
    free = [sum(1 << j for j in AXES if i not in S and j not in S and adjacent(i, j)
                and tuple(sorted((i, j))) not in edges) for i in AXES]
    counts = [deg[T.index(i)] if i in T else 0 for i in AXES]
    for i in AXES:
        assert 0 <= counts[i] + bin(free[i]).count("1") <= 6
    return [mask, *free, *counts]


def ordinary(s):
    u, f, h, p, _ = s
    return not (f <= 1 and ((u == 1 and h == 0) or (u == 2 and p == 0)))


def vertex_input(params, shapes):
    # Work on a fresh instance so the original table stays unchanged.
    t = pairs.Rows(*params)
    assert t.z > t.a*(arb(1)/50).exp()
    for d in (2, 4, 6):
        t.g[d, 0] = pairs.bound([t.g[d, 0]] + [
            t.hi[d, h]*(t.a/t.z)**h for h in (1, 2)])
    t.g[2, 1] = t.g[2, 0]
    lines = []
    for s in pairs.states():
        u, f, h, p, flat = s
        if flat:
            continue
        words = []
        for code, v in t.actions(s):
            # Apply the monochromatic degree-two rule also when both
            # faces have been inserted before this node is processed.
            # The exceptional old high pair was reset to two pure slots.
            if u == 2 and h == 1 and not any(code):
                continue
            num = sum(c << (2*i) for i, c in enumerate(code))
            words.append((num, pairs.up(v*t.ell)))
        words.sort()
        row = [u, f, h, p, len(words), *(a for pair in words for a in pair)]
        lines.append(" ".join(map(str, row)))
    lines = [str(len(lines)), *lines, str(len(shapes))]
    lines.extend(" ".join(map(str, encode(s))) for s in shapes)
    return "\n".join(lines) + "\n"


def sha(s):
    return sha256(s.encode()).hexdigest()


def local_check(binary, shapes, params, tau):
    t = pairs.Rows(*params)
    r = pairs.bound(v for q, v in t.R.items() if ordinary(q))
    assert r < tau
    data = vertex_input(params, shapes)
    out = subprocess.run([binary], input=data, text=True, stdout=subprocess.PIPE,
                         check=True).stdout
    totals = [list(map(int, line.split())) for line in out.splitlines()]
    assert len(totals) == len(shapes)
    costs = []
    for row, shape in zip(totals, shapes):
        assert len(row) == 6
        assert abs(row[0]-row[3]) <= 128
        m = len(shape[1])
        a, b = row[0], row[3]
        # Both processing orders must certify this bound.
        ratio = (arb(max(a, b))/DEN)/(tau**m)
        assert ratio < 1, (params, shape, ratio)
        costs.append(pairs.up(ratio))
    i = costs.index(max(costs))
    return {"ordinary_upper_e12": pairs.up(r, 10**12),
            "max_normalized_upper_e12": pairs.up(arb(costs[i])/DEN, 10**12),
            "max_shape": shapes[i], "max_shape_numerators": totals[i][::3],
            "transitions": [sum(row[i] for row in totals) for i in (2, 5)],
            "max_difference": max(abs(row[0]-row[3]) for row in totals),
            "input_sha256": sha(data), "results_sha256": sha(out)}


JOBS = [
    ("HK", 720, 1250, 1300, 1030, 1029, 880, 13, 110000),
    ("W", 450, 1250, 1300, 1030, 1029, 880, 12, 80000),
]


def replay(star, dag, shapes, job):
    params = job[:6]
    cap, depth, keep = job[6:]
    tau = arb(cap)/1000
    local = local_check(star, shapes, params, tau)
    t = pairs.Rows(*params)
    raw = t.stdin(depth, keep, tau)
    result = {"parameters_milli": list(job[:7]), "depth": depth, "keep": keep,
              "local": local, "dag_input_sha256": sha(raw)}
    if dag is not None:
        out = json.loads(subprocess.run([dag], input=raw, text=True, stdout=subprocess.PIPE,
                                        check=True).stdout)
        assert out["mode"] == 0 and out["scale_bits"] == 50 and out["last_D"] == depth
        assert 1 <= out["best_D"] <= depth
        assert out["N_F"] == (out["N_act"] + out["N_cl"] + out["N_pru"]
                              + pairs.up(t.cube*t.lam**12))
        mu = arb(out["N_F"])/DEN
        assert mu < t.lam - 1, (job, out, mu)
        gap = 8*(t.lam/(1+mu)).log()
        assert pairs.down(gap) > 0
        result.update(dag=out, F_upper_e12=pairs.up(mu, 10**12),
                      rate_lower_e12=pairs.down(gap))
    return result


def main():
    parser = ArgumentParser()
    parser.add_argument("--local", action="store_true", help="Skip the deep prefix DAG")
    parser.add_argument("--write", action="store_true", help="Save the full certificate")
    args = parser.parse_args()
    assert not (args.write and args.local)
    shapes, counts = checked_shapes()
    assert len(shapes) == 1418 and sum(counts.values()) == 398720
    result = {"representatives": len(shapes), "labelled": sum(counts.values()),
              "labelled_by_size": counts, "precision_bits": ctx.prec,
              "C_sha256": sha256(pairs.C.read_bytes()).hexdigest(),
              "cpp_sha256": sha256(ENGINE.read_bytes()).hexdigest(), "cases": []}
    with TemporaryDirectory() as td:
        star = Path(td) / "star"
        subprocess.run(["c++", "-O3", "-Wall", "-Wextra", "-Werror", "-std=c++17",
                        str(ENGINE), "-o", str(star)], check=True)
        dag = None
        if not args.local:
            dag = Path(td) / "dag"
            pairs.compile_c(dag)
        for job in JOBS:
            r = replay(star, dag, shapes, job)
            print(job, r.get("rate_lower_e12"), file=sys.stderr, flush=True)
            result["cases"].append(r)
    s = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        (ROOT / "data" / "wilson_vertex_closure.json").write_text(s)
    print(s, end="")


if __name__ == "__main__":
    main()
