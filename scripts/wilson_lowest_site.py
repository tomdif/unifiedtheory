#!/usr/bin/env python3
"""Replay WILSON_LOWEST_SITE.md with python-flint and C++17."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

from flint import arb

sys.dont_write_bytecode = True
import wilson_star_caps as stars
from wilson_star_caps import ends, rows
from wilson_link_ends import vc

if not __debug__:
    raise RuntimeError("Assertions required")
HERE = Path(__file__).resolve()
SOURCE = HERE.with_suffix(".cpp")
OUT = HERE.parents[1] / "data" / "wilson_lowest_site.json"
JOBS = (
    ("HK", 822, 1193, 1199, 1020, 1020, 1000, 24, 4503599, 2),
    ("W", 610, 1216, 1216, 1019, 1019, 1000, 24, 4503599, 2),
)
AX = tuple(range(8))
D = rows.DEN
E = ends.DEN
SCALE = 10**12


def log(*args):
    print(*args, file=sys.stderr, flush=True)


def digest(s):
    return sha256(s.encode()).hexdigest()


def build(td, local=False, sanitize=False):
    td = Path(td)
    assert stars.ENGINE.name == "wilson_star_caps.cpp"
    before, main = stars.ENGINE.read_text().split("\nint main() {")
    assert "U out = run(0, 1, one, one)" in main
    (td / "lowest_star_engine.h").write_text(before + "\n")
    path = td / ("vertex" if local else "prefix")
    cmd = [
        "c++",
        "-O1" if sanitize else "-O3",
        "-std=c++17",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-I",
        str(td),
    ]
    if local:
        cmd.append("-DLOWEST_LOCAL")
    if sanitize:
        cmd.extend(
            ["-fsanitize=address,undefined", "-fno-omit-frame-pointer", "-fno-sanitize-recover=all"]
        )
    subprocess.run(cmd + [str(SOURCE), "-o", str(path)], check=True)
    return path


def bits(n):
    return bin(n).count("1")


def representatives():
    # Fix S, then T and the vector of cross counts. The old graph H on T
    # contributes the remaining occupancies. Discard cross counts zero and one.
    for n in range(1, 5):
        for S in combinations(AX, n):
            if min(vc.image(p, S) for p in vc.GROUP) != S:
                continue
            fix_s = [p for p in vc.GROUP if vc.image(p, S) == S]
            avail = [i for i in AX if i not in S]
            for m in range(1, len(avail) + 1):
                for T in combinations(avail, m):
                    if min(vc.image(p, T) for p in fix_s) != T:
                        continue
                    fix_t = [p for p in fix_s if vc.image(p, T) == T]
                    capacity = [n - int((i ^ 1) in S) for i in T]
                    choices = [range(max(0, c - 1), min(2, c) + 1) for c in capacity]
                    for pattern in product(*choices):
                        if sum(pattern) < 2:
                            continue
                        deg = dict(zip(T, pattern))
                        orbit = {p: tuple(deg[p[i]] for i in T) for p in fix_t}
                        if min(orbit.values()) != pattern:
                            continue
                        fix = [p for p, v in orbit.items() if v == pattern]
                        candidates = [(i, j) for i, j in combinations(T, 2) if vc.adjacent(i, j)]

                        def generate(H, start):
                            if all(deg.values()) and min(vc.image_edges(p, H) for p in fix) == H:
                                yield (
                                    (S, T, H, tuple(deg[i] for i in T)),
                                    [p for p in fix if vc.image_edges(p, H) == H],
                                )
                            for k in range(start, len(candidates)):
                                i, j = candidates[k]
                                if max(deg[i], deg[j]) == 2:
                                    continue
                                deg[i] += 1
                                deg[j] += 1
                                yield from generate(H + ((i, j),), k + 1)
                                deg[i] -= 1
                                deg[j] -= 1

                        yield from generate((), 0)


def parity_options(shape, fix):
    # Change parity only at an old link whose local forbidden count is zero.
    S, T, H, d = shape
    free = vc.encode(shape)[1:9]
    eligible = [i for i, u in zip(T, d) if 6 - u - bits(free[i]) == 0]
    for flag in product((0, 1), repeat=len(eligible)):
        if (sum(d) + sum(flag)) % 2:
            continue
        marked = tuple(i for i, x in zip(eligible, flag) if x)
        orbit = [vc.image(p, marked) for p in fix]
        if min(orbit) == marked:
            stab = orbit.count(marked)
            assert 384 % stab == 0
            yield sum(1 << i for i in marked), 384 // stab


@lru_cache(None)
def count_patterns(match, capacity):
    # Independent labelled count. Keep the total degree and cross count first.
    # The remaining degree prescribes the graph count without using any orbits.
    opts = [[(u, v) for u in (1, 2) for v in range(max(0, n - 1), min(u, n) + 1)] for n in capacity]
    raw = colored = 0
    for labels in product(*opts):
        if sum(v for u, v in labels) < 2:
            continue
        num = vc.degree_count(match, tuple(u - v for u, v in labels))
        free = sum(n == v for n, (u, v) in zip(capacity, labels))
        raw += num
        colored += num * (2 ** (free - 1) if free else int(sum(u for u, v in labels) % 2 == 0))
    return raw, colored


def classes():
    raw = Counter()
    colored = Counter()
    for lab in product(range(3), repeat=8):
        S = [i for i, x in enumerate(lab) if x == 1]
        T = [i for i, x in enumerate(lab) if x == 2]
        if not (1 <= len(S) <= 4 and T):
            continue
        match = tuple(T.index(i ^ 1) if (i ^ 1) in T else -1 for i in T)
        capacity = tuple(len(S) - int((i ^ 1) in S) for i in T)
        r, c = count_patterns(match, capacity)
        raw[len(S), len(T)] += r
        colored[len(S), len(T)] += c
    shapes = []
    seen = Counter()
    flags = Counter()
    num = 0
    for shape, fix in representatives():
        S, T, _, _ = shape
        key = len(S), len(T)
        num += 1
        assert 384 % len(fix) == 0
        seen[key] += 384 // len(fix)
        choices = list(parity_options(shape, fix))
        if choices:
            flags[key] += sum(s for k, s in choices)
            shapes.append((shape, [k for k, s in choices]))
    assert all(seen[k] == raw[k] for k in seen.keys() | raw.keys())
    assert all(flags[k] == colored[k] for k in flags.keys() | colored.keys())
    cases = sum(len(ff) for sh, ff in shapes)
    assert (num, len(shapes), cases) == (2334, 2294, 14322)
    assert len(set(sh for sh, ff in shapes)) == len(shapes)
    counts = dict(
        uncolored_reps=num,
        base_with_flags=len(shapes),
        parity_reps=cases,
        labelled_base=sum(raw.values()),
        labelled_parity=sum(colored.values()),
    )
    return sorted(shapes), counts


def ordinary(s, kind):
    u, f, h, p, g = s
    if kind == "HK":
        return rows.ordinary(s)
    return u >= 3 or f >= 2 or (u == 1 and h == 1 and (f or p)) or (u == 2 and f == 1 and p == 1)


def local_input(job, entries):
    # Same relaxed prices as the two-end check. Keep an additional
    # explicit mask for each parity choice.
    prefix = ends.local_input(job[:6], []).splitlines()
    assert prefix.pop() == "0"
    prefix.append(str(len(entries)))
    for sh, ff in entries:
        S, T, H, u = sh
        tips = int(len(S) == 1 and len(T) == 2 and not H and u == (1, 1))
        prefix.append(" ".join(map(str, vc.encode(sh) + [tips, len(ff), *ff])))
    return "\n".join(prefix) + "\n"


def local_check(job, tab, program, joint, entries):
    assert E == 2**50
    for k, n in [(6, 1003062783760422), (12, 1062708000719465)]:
        assert 2 * (n - 1) ** k < E**k <= 2 * n**k
    assert job[2] <= job[3] and job[4] == job[5] and job[6] == 1000
    o = max(rows.up(v, SCALE) for st, v in tab.R.items() if ordinary(st, job[0]))
    assert o < SCALE
    raw = local_input(job, entries)
    output = subprocess.run(
        [program], input=raw, text=True, stdout=subprocess.PIPE, check=True
    ).stdout
    assert len(output.splitlines()) == len(entries)
    passing = 0
    top = None
    bad = {}
    for j, ((shape, ff), line) in enumerate(zip(entries, output.splitlines())):
        values = list(map(int, line.split()))
        assert len(ff) == len(values)
        for mask, v in zip(ff, values):
            assert v >= 0
            if v < E:
                if v > passing:
                    passing = v
                    top = (j, shape, mask)
                continue
            assert mask == 0 and j not in bad
            bad[j] = shape
    triangle = ((0,), (2, 4), ((2, 4),), (2, 2))
    pair = ((0, 2), (4,), (), (2,))
    assert set(bad.values()) == ({triangle, pair} if job[0] == "HK" else {triangle})
    both = ends.joint(joint, bad, job[:6], job[6])
    return dict(
        ordinary_e12=o,
        passing_numerator=passing,
        passing_denominator=E,
        top=top,
        cases=sum(len(ff) for sh, ff in entries),
        exceptions=list(bad),
        joint=both,
        input_sha256=digest(raw),
        output_sha256=digest(output),
    )


def prefix_input(tab, depth, cut, mode):
    # The analytic tau is exactly one. Arb's upper endpoint after a
    # cancellable division can be slightly larger. Cap exactly at one
    # in the heading and in the future bound, never in move prices.
    raw = tab.encode(1000, depth, cut, mode).splitlines()
    heading = list(map(int, raw[0].split()))
    assert tab.ell.contains(tab.lam) and heading[2] in (D, D + 1)
    heading[2] = D
    raw[0] = " ".join(map(str, heading))
    k = heading[-1] + 2
    assert k + int(raw[k - 1]) == len(raw)
    for i in range(k, len(raw)):
        t, f, g, v = map(int, raw[i].split())
        raw[i] = f"{t} {f} {g} {min(v,D)}"
    return "\n".join(raw) + "\n"


def search(cmd, tab, depth, cut, mode):
    raw = prefix_input(tab, depth, cut, mode)
    out = subprocess.run(cmd, input=raw, text=True, stdout=subprocess.PIPE, check=True).stdout
    n, *rest = out.splitlines()
    n = int(n)
    levels = [list(map(int, s.split())) for s in rest]
    assert 0 < n < D and len(levels) == depth + 1
    assert levels[0][5:] == [D, n] and levels[0][1] == 1
    assert all(i == q[0] and len(q) == 7 and min(q) >= 0 for i, q in enumerate(levels))
    log("prefix", cmd[0].name, *cmd[1:], n, sum(q[1] for q in levels))
    return dict(
        numerator=n,
        cut=cut,
        depth=depth,
        mode=mode,
        nodes=sum(q[1] for q in levels),
        grouped=sum(q[2] for q in levels),
        by_depth=levels,
        input_sha256=digest(raw),
        output_sha256=digest(out),
    )


# All three coarse numbers are in millionths.
# A upper, C lower, U upper, then lambda in ten-thousandths for the six sizes.
BOUNDS = {
    "HK": (1834, 1070, 803000, (10056, 10077, 10110, 10127, 10149, 10150)),
    "W": (1186, 690, 669000, (10050, 10071, 10104, 10121, 10146, 10150)),
}
SIDES = (52, 64, 96, 128, 256, 512)


def conversion(L, a, c, u, m, l):
    # q = l / L. Maximize n q^n over all positive integer n.
    assert 10000 < l < L and 0 < c < a and 0 < u
    k = ends.ceil(l, L - l)
    assert (k - 1) * (L - l) < l <= k * (L - l)
    assert 12 <= k <= 8 * m and k * l**k >= 12 * l**12 * L ** (k - 12)
    # All three contributions at a common denominator.
    n = 8 * m
    numer = k * l**k * L ** (n - k) * (a - c) + 12 * l**12 * L ** (n - 12) * c + 12 * l**n * u
    denom = 12 * 10**6 * L**n
    mu = ends.ceil(numer * SCALE, denom)
    assert 0 < mu < (l - 10000) * (SCALE // 10000)
    x = l * (SCALE // 10000)
    y = SCALE + mu
    rate = 16 * (x - y) * SCALE // (x + y)
    assert rate > 0 and 16 * (x - y) * SCALE >= rate * (x + y)
    # Independent direct real log comparison.
    assert 8 * (arb(x) / y).log() > arb(rate) / SCALE
    return dict(side=m, lambda_e4=l, k=k, mu_e12=mu, rate_e12=rate)


def model(job, entries, vertex, joint, base, lowest):
    tab = rows.Rows(*job[:6])
    log("local", job[:2])
    local = local_check(job, tab, vertex, joint, entries)
    unrestricted = search([base], tab, 24, 9007199254, 2)
    anchored = [search([lowest, str(i)], tab, *job[7:]) for i in range(4)]
    A = sum(r["numerator"] for r in anchored)
    U = unrestricted["numerator"]
    C = 48 * tab.w[1] ** 6 * tab.lam**12
    a, c, u, clocks = BOUNDS[job[0]]
    assert 10**6 * A <= D * a and 10**6 * U <= D * u
    assert arb(c) / 10**6 < C < arb(A) / D
    rates = [conversion(job[5] * 10, a, c, u, m, l) for m, l in zip(SIDES, clocks)]
    log(job[0], rates[0], rates[-1])
    return dict(
        job=job,
        local=local,
        unrestricted=unrestricted,
        anchored=anchored,
        A_num=A,
        U_num=U,
        scale=D,
        C_lower_e12=rows.down(C),
        comparison_e6=dict(A_upper=a, C_lower=c, U_upper=u),
        rates=rates,
    )


def replay():
    counts = stars.bundles.run()
    pure, original = vc.checked_shapes()
    assert len(pure) == 1418 and sum(original.values()) == 398720
    extended, colors = classes()
    assert sorted(sh for sh, ff in extended if 0 in ff) == pure
    with stars.prices(), TemporaryDirectory() as td:
        vertex = build(td, local=True)
        lowest = build(td)
        joint = Path(td) / "joint"
        base = Path(td) / "base"
        ends.compile_cpp(ends.END, joint)
        ends.compile_cpp(stars.ENGINE, base)
        models = [
            model(
                j,
                [(sh, [0]) for sh in pure] if j[0] == "HK" else extended,
                vertex,
                joint,
                base,
                lowest,
            )
            for j in JOBS
        ]
    paths = [HERE, SOURCE, stars.ENGINE, ends.END, vc.ENGINE]
    paths += [
        Path(mod.__file__)
        for mod in (stars, ends, vc, rows, rows.forest, stars.bundles, stars.bundles.p)
    ]
    return dict(
        precision=rows.ctx.prec,
        local_spin=counts,
        colors=colors,
        depth_columns=["level", "nodes", "grouped", "stopped", "cut", "prior", "expanded"],
        models=models,
        sources={p.name: sha256(p.read_bytes()).hexdigest() for p in paths},
    )


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    record = json.dumps(replay(), indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(record)
    print(record, end="")
