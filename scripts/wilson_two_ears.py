"""Check the two-ear geometry and the scalar estimates in WILSON_TWO_EARS.md."""

from collections import Counter
from itertools import combinations, product
from math import factorial, comb
from pathlib import Path
import json
import argparse
from flint import arb, ctx

import wilson_two_slice_square as z
from wilson_rectangle_paths import ROWS, amp
from wilson_square_products import a, down
from wilson_dressed_rectangles import magnetic
from wilson_bent_paths import endpoint, large_field, radial, gauss_eighth, ENDS, eval_poly
from wilson_joint_polygons import record
from wilson_eigenvalue_budget import extraction

DATA = Path(__file__).resolve().parents[1] / "data/wilson_two_ears.json"

if not __debug__:
    raise RuntimeError("Assertions required.")


def geometry():
    def move(x, i):
        return tuple((a + int(j == i)) % 6 for j, a in enumerate(x))

    def face(x, i, j):
        return frozenset([(x, i), (x, j), (move(x, i), j), (move(x, j), i)])

    def vertices(p):
        return {x for x, i in p} | {move(x, i) for x, i in p}

    def plane(p):
        return {i for x, i in p}

    def cycle(p):
        v = vertices(p)
        if len(v) != len(p):
            return False
        adj = {x: set() for x in v}
        for x, i in p:
            y = move(x, i)
            adj[x].add(y)
            adj[y].add(x)
        if any(len(u) != 2 for u in adj.values()):
            return False
        s = {min(v)}
        for _ in range(len(p)):
            s |= set().union(*(adj[x] for x in s))
        return v == s

    faces = [face(x, i, j) for x in product(range(6), repeat=3) for i, j in combinations(range(3), 2)]
    ref = faces[0]
    choices = [p for p in faces if p != ref and p & ref]
    assert len(choices) == 12
    hist = Counter()
    for p, q in combinations(choices, 2):
        gamma = p ^ q ^ ref
        if len(gamma) != 8 or not cycle(gamma):
            continue
        hit = [f for f in faces if len(f & gamma) >= 3]
        if len(hit) != 2:
            continue
        assert set(hit) == {p, q}
        assert gamma ^ p ^ q == ref and not p & q
        assert len(p & gamma) == len(q & gamma) == 3
        for f in (p, q):
            assert cycle(gamma ^ f) and len(gamma ^ f) == 6
            assert len((gamma ^ f) - gamma) == 1
            assert len(f & ref) == 1
            (e,) = f & ref
            assert sum(e in g and not g & gamma for g in faces) <= 3
        bridges = ref & gamma
        assert len(bridges) == 2
        assert all(any(e in f for e in gamma) for f in (ref, p, q))
        coplanar = sum(plane(f) == plane(ref) for f in (p, q))
        remaining = [f for f in faces if f not in (p, q)]

        def good(S):
            return (
                len(S) == 6
                and all(len(S & f) <= 1 for f in remaining)
                and all(sum(e in f for f in remaining) == 3 + int(e in bridges) for e in S)
            )

        both = (p | q) & gamma
        if good(both):
            tag = 3
        else:
            assert any(good((both - {e}) | {f}) for e, f in product(both, bridges))
            tag = 2
        hist[tag, coplanar] += len(faces)
    assert hist == {(3, 0): 7776, (3, 1): 5184, (3, 2): 1296, (2, 1): 10368, (2, 2): 2592}
    return hist


def paths():
    b = z.B
    s, t, v = magnetic(3)
    S, T, V, W, X = endpoint(s, t, v, a(".22530"))
    p = 2 * large_field()
    M, F = radial()
    assert X < 25
    high = M * (gauss_eighth(0) + (gauss_eighth(25) - gauss_eighth(0)) * X / 25)

    def cost(q, y):
        total = arb(0)
        for j, k in product(range(1, 13), repeat=2):
            D = arb((j + 1) * (k + 1))
            i = max(j, k)
            r = (min(j, k), i)
            sixth = arb(1) / 6
            d = D**sixth
            if i <= 2:
                mid = eval_poly(ROWS[r], s, t, v) ** sixth + d * 4 / 10**6
                side = ((eval_poly(ENDS[r], S, T, V) ** sixth + d * 4 / 10**6) ** 6 + D * p) ** sixth
            else:
                mid = d * min(z.char(i, 4 * b), (F * W) ** sixth)
                side = d * high**sixth
            total += amp(j) * amp(k) * d ** (3 - q) * mid ** (q - y) * side**y
        i = 13
        tail = 8 * (i + 1) ** 2 * (b / 2) ** (i - 1) / factorial(i)
        partial = sum(amp(j) * arb(j + 1).sqrt() for j in range(1, i))
        return total + tail * (2 * partial + tail)

    P, Q = cost(3, 0), cost(3, 2)
    E, F2 = cost(2, 0), max(cost(2, i) for i in range(3))
    return P, Q, E, F2


def linear(sig):
    u = z.char(1)
    w = u**4
    t = 2 * u**3
    c = 1 + t**2
    v = [arb(0), arb(1), a(".54"), a(".585"), a(".53"), a(".26")] + [a(".04")] * 646
    arc = [t, arb(1), 2 * t + t**3, 3 * t * t + 2 * t**4]
    gains = [arb(0)] * 649
    for n, mult, scalar in [
        (2, 3888, w / c**2 * (1 + (sig[0] + 2 * sig[1]) / 3)),
        (3, 27216, w**2 / c**3 * (1 + sig[2])),
    ]:
        cnt = n * mult // 648
        assert cnt * 648 == n * mult
        for m in range(649):
            row = [t * arb(mult).sqrt()] + [
                arc[j] * (arb(comb(n, j) * cnt * (m + j)) / j).sqrt() for j in range(1, n + 1)
            ]
            d = sum(k * v[m + j] for j, k in enumerate(row))
            for j, k in enumerate(row):
                if 1 <= m + j <= 648:
                    gains[m + j] += scalar * d * k / v[m + j]
    return [1 + x for x in gains]


def rotation():
    from flint import fmpz_poly as poly

    t = poly([0, 1])
    U = [[1, t], [-t, 1]]
    a0 = [t, poly([1]), -2 * t - t**3, 3 * t**2 + 2 * t**4]
    for j in product(range(2), repeat=3):
        coef = -2 * t * U[j[0]][0] * U[j[1]][0] * U[j[2]][0]
        for k in range(3):
            i = [U[h][int(d == k)] for d, h in enumerate(j)]
            coef += i[0] * i[1] * i[2]
        assert coef == a0[sum(j)]


def run(bits, hist):
    ctx.prec = bits
    z.B = a("1.020")
    z.Fields.coeffs.cache_clear()
    u = z.char(1)
    w = u**4
    c = 1 + 4 * u**6
    mult = a("1.080704") / a(".967086")
    P, Q, E, F = paths()
    AA = (P**2 + 12 * w * P * E).sqrt()
    BB = (Q**2 + 12 * w * Q * F).sqrt()
    out = dict(paths=[z.up(v) for v in [P, Q, E, F, AA, BB]])
    assert P < a(".08826") and Q < a(".195089")
    # One undeleted four-staple pair is used in case 2.
    h4 = a(".013742") ** (arb(1) / 6)
    costs = {3: P, 2: E * h4}
    full = arb(0)
    terms = []
    for (q, r), n in sorted(hist.items()):
        pure = P * costs[q]
        extra = u * (r * AA + (2 - r) * BB)
        bound = n * w * w * mult / c**2 * (pure.sqrt() + extra) ** 2
        terms.append(
            dict(
                free=q, planar=r, number=n, pure=z.up(pure), amplitude=z.up(extra), charge=z.up(bound)
            )
        )
        full += bound
    out.update(classes=terms, residual=z.up(full))
    sig = [a("1.18"), a("2.56"), arb(7)]
    eps = [a(".011"), a(".013")]
    for i in (0, 1):
        extraction(sig[i], eps[i])
    J = linear(sig)
    prior = record("eigenvalue_budget")
    caps = [arb(b) / 10**10 for b in prior["caps"]]
    h = a(".31858")
    e = a(".00595")
    m = a(".1485")
    f = lambda i: e * i * (1 << (i - 1))
    assert all(f(i) * J[i + 1] < f(i + 1) * J[i] for i in range(1, 648))
    X = Y = arb(0)
    vertices = []
    for i, d in enumerate(caps, 1):
        X += d * J[i]
        Y += d * f(i)
        assert X < h and Y > X**3 and Y + m * (h - X) > h**3
        vertices.append([z.up(X), down(Y)])
    assert f(5) / J[5] < a(".18") < f(6) / J[6]
    assert Y + a(".18") * (h - X) > h**3
    vertices.append([3185800000, down(Y + a(".18") * (h - X))])
    rounded = [
        (48710928, 201623),
        (70731716, 440517),
        (96280262, 1204189),
        (119240743, 2834134),
        (136876377, 5447568),
        (318580000, 38154220),
    ]
    for (x, y), (r, s) in zip(vertices, rounded):
        assert x <= 10 * r and 10 * s <= y
    out.update(gains=[z.up(v) for v in J[1:8]], vertices=vertices)
    base = (
        1296
        * u**6
        * mult
        / c**2
        * sum(k * (1 + 1 / sig[i] + eps[i]) * d**2 for i, k, d in [(0, 1, P), (1, 2, Q)])
    )
    other = arb(prior["all_spin"] + prior["figure"]) / 10**10
    cost = base + other + (1 + 1 / sig[2]) * full
    allowance = (a(".01029999") - e * a(".191773") - a(".004532") ** 2 / 3) / m - cost
    cap = allowance * a("1.67219")
    out.update(
        base=z.up(base),
        cost=z.up(cost),
        allowance_low=down(cap),
        window_low=down(cap - a(".00087455")),
    )
    assert (
        out["cost"] <= 538814940
        and out["allowance_low"] > 129500000
        and out["window_low"] > 120700000
    )
    return out


def main():
    arg = argparse.ArgumentParser()
    arg.add_argument("--write", action="store_true")
    opts = arg.parse_args()
    hist = geometry()
    rotation()
    out = run(160, hist)
    assert out == run(256, hist)
    data = json.dumps(out, sort_keys=True, indent=2) + "\n"
    if opts.write:
        DATA.write_text(data)
    assert data == DATA.read_text()
    print(data, end="")


if __name__ == "__main__":
    main()
