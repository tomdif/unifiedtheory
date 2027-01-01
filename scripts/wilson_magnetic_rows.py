"""Finite row estimate in a single magnetic slice and the transfer feedback inequality."""

from itertools import product, combinations
from collections import Counter
from functools import lru_cache
from pathlib import Path
from math import factorial
import argparse, json
from flint import arb, ctx
import wilson_two_slice_square as z
from wilson_square_products import a, down

DATA = Path(__file__).resolve().parents[1] / "data" / "wilson_magnetic_rows.json"


def geom(L):
    def shift(x, i, s):
        y = list(x)
        y[i] += s
        if i < 3:
            y[i] %= L
        return tuple(y)

    def edge(x, i, s=1):
        return (x if s > 0 else shift(x, i, s), i)

    def staples(e):
        x, i = e
        y = shift(x, i, 1)
        return {
            (j, d): (edge(x, j, d), edge(shift(x, j, d), i), edge(y, j, d))
            for j in range(3)
            if i != j
            for d in (-1, 1)
        }

    @lru_cache(None)
    def near(e):
        return {e} | {t for v in staples(e).values() for t in v}

    def sep(gs):
        return all(x not in near(y) for a, b in combinations(gs, 2) for x in a for y in b)

    opp = [((0, t, 0), 0) for t in [0, 1]]
    p = frozenset([opp[0]] + list(staples(opp[0])[1, 1]))
    r = {e: {k: u for k, u in staples(e).items() if not p.intersection(u)} for e in p}
    for e in p:
        centers = [u[1] for u in r[e].values()]
        assert len(centers) == 3 and sep([[x] for x in centers])
        assert all(x not in v for x in centers for g in p - {e} for v in r[g].values())
    mix = Counter()
    for u, v in product(combinations(r[opp[0]].values(), 2), combinations(r[opp[1]].values(), 2)):
        items = u + v
        assert len(set(x for path in items for x in path)) == 12
        choices = product(*[[s[:2], s[1:], (s[0],), (s[1],), (s[2],)] for s in items])
        mix[max(sum(len(g) == 2 for g in gs) for gs in choices if sep(gs))] += 1
    contact = Counter()
    for i, j in combinations(range(3), 2):
        for x in product(range(L), repeat=3):
            e = (x, i)
            q = frozenset([e] + list(staples(e)[j, 1]))
            if p == q:
                continue

            def conflict(u, v):
                return any(
                    frozenset([u] + list(w)) not in [p, q] for w in staples(u).values() if v in w
                )

            options = []
            for i0 in range(2, len(p - q) + 1):
                for j0 in range(2, len(q - p) + 1):
                    if any(
                        all(not conflict(s, t) for s in A for t in B)
                        for A in combinations(p - q, i0)
                        for B in combinations(q - p, j0)
                    ):
                        options.append((i0 + j0, min(i0, j0)))
            n, b = max(options)
            contact[b, n - b] += 1
    assert sum(contact.values()) == 647 and sum(mix.values()) == 9
    return mix, contact


def local(kappa):
    b = z.B
    B = b + 2 * kappa
    R = P = N = M = arb(1)

    def loss(k):
        return (k * kappa**2 / (2 * (1 - kappa))).sinh()

    # In a spatial pair the three remaining staples at each link give
    # fields rescaled by B/b. Reinsert the common linear factors last.
    ratio = B / b
    assert 3 * ratio < 4 and 4 * B < 5 * b
    eps = loss(6) + 2 * kappa / (1 - kappa * kappa).sqrt()
    for _ in range(12):
        v = 3 + 6 * R
        # Only one independent single is needed in each of the nine terms.
        h = 9 * (R * M).sqrt()
        r = a(".07902") + ratio**2 * (a(".01060") * v + a(".01000") * h)
        p = a(".00404") + ratio**2 * (a(".00324") * v + a(".00315") * h)
        R = (r.sqrt() + eps) ** 2
        P = (p.sqrt().sqrt() + eps) ** 4
        t = B**2 * (4 + 12 * R)
        M = ((a(".35") + a(".0175") * (t - a("10.321"))).sqrt() + loss(4)) ** 2
        N = ((a(".0119") * t).sqrt().sqrt() + loss(4)) ** 4
    assert P < N
    return R, P, N, loss


def variance(kappa, loss):
    # Minimum variance in a 3-dimensional subspace of one tilted link.
    top = 4 * (z.B + 2 * kappa)
    v = arb(1)
    n = 4096
    for i in range(n):
        x, y = top * i / n, top * (i + 1) / n
        u = z.char(1, y)
        p = z.char(1, x) / x if i else a(".25")
        v = min(v, 1 - u * u - p)
    assert v - 3 * loss(4) > a(".392")
    return v - 3 * loss(4)


def magnetic(mix, contact):
    b = z.B
    u = z.char(1)
    w = u**4
    aa = 2 * u
    kappa = 2 * aa * w
    B = b + 2 * kappa
    R, P, N, loss = local(kappa)
    floor = variance(kappa, loss)
    s = 3 + 6 * R
    v = 9 + 36 * R + 4 * sum(n * (P**j * N ** (4 - j)).sqrt().sqrt() for j, n in mix.items())
    vs = v - 3 * floor * s
    j = 13

    def alpha(i):
        return z.alpha(i) + kappa / 2 * (z.alpha(i + 1) + (z.alpha(i - 1) if i >= 2 else 0))

    # Bound the discarded terms of (1+aw X)*F using the tail of F from 12.
    tail = 4 * (j + 1) ** 2 * (1 + (j - 1) / b) * (b / 2) ** (j - 1) / factorial(j)
    assert (arb(j + 2) / (j + 1)) ** 2 * (1 + j / b) / (1 + (j - 1) / b) * (b / 2) / (j + 1) < a(".5")
    scalar = kappa / 2 * z.alpha(1)
    bound = scalar + sum((i + 1) * alpha(i) for i in range(1, 13)) + tail
    U = z.char(1, 3 * B)

    def high(k):
        return sum((i + 1) * alpha(i) * (z.char(i, 3 * B) / U) ** k for i in range(2, 13)) + tail

    def f(k):
        return 2 * alpha(1) + high(k)

    def err(k):
        return bound * loss(3 * k) + scalar

    g = a(".0119") * B**2
    far = (g * (2 * alpha(1) * vs.sqrt() + high(4) * v.sqrt()) + err(4)) ** 2

    def power(k):
        if k >= 4:
            return U ** (k - 4) * g * s
        if k == 2:
            return (g * s).sqrt()
        assert k == 3
        return (g * s) ** (arb(3) / 4)

    def close(i, j):
        if i == j == 4:
            return far
        return (
            f(i) * f(j) * power(i + j)
            + f(i) * err(j) * power(i)
            + f(j) * err(i) * power(j)
            + err(i) * err(j)
        )

    # Positive h=(X-a)^2 v. |h_i| <= (i+1)*h_0.
    diag0 = 1 + 3 * z.char(2) - aa**2
    diag = diag0 * (
        1
        + sum((i + 1) ** 2 * z.char(i, 3 * B) ** 4 for i in range(1, 13))
        + 2 * (j + 1) ** 2 * ((3 * B / 2) ** j / factorial(j + 1)) ** 4
    ) + loss(12) * ((2 + aa) ** 2 * b.exp())
    assert (arb(j + 2) / (j + 1)) ** 2 * (3 * B / 2 / (j + 2)) ** 4 < a(".5")
    c0 = 1 + 2 * aa**2 * w + (aa * w) ** 2 * (1 + 3 * z.char(2))
    beta = w * (diag / c0 + sum(n * close(i, j) for (i, j), n in contact.items()) / c0**2)
    return beta, dict(
        B=z.up(B),
        R=z.up(R),
        P=z.up(P),
        N=z.up(N),
        floor_low=down(floor),
        s=z.up(s),
        v=z.up(v),
        vs=z.up(vs),
        far=z.up(far),
        tail=z.up(tail),
        diag=z.up(diag),
        pairs={str(k): z.up(close(*k)) for k in contact},
        beta=z.up(beta),
    )


def coherence(beta):
    u = z.char(1)
    w = u**4
    aa = 2 * u
    r = 2 * aa * w
    radius = a(".00371")
    assert r / (1 - radius) ** 12 < radius
    # For each vertex v use the insertion ratios of its earlier neighbors.
    K = 1 / ((1 - r) * (1 - radius) ** 24)
    assert 12 * K * r * r < 1
    # Magnetic second moment under the coherent measure, by the same conditional estimate.
    B = z.B + 2 * r
    j = 13
    second = 1 + 3 * z.char(2)
    f0 = second + 2 * aa * w * 4 + 4 * (aa * w) ** 2 * 4
    eps = (6 * r**2 / (1 - r)).sinh()
    mag = f0 * (
        1
        + sum((i + 1) ** 2 * z.char(i, 3 * B) ** 4 for i in range(1, 13))
        + 2 * (j + 1) ** 2 * ((3 * B / 2) ** j / factorial(j + 1)) ** 4
    ) + eps * (4 * (1 + r) ** 2 * z.B.exp())
    loss = 648 * 6 * K * (aa * w) ** 2 * mag
    extra = 648 * 625 * r**5 * (1 + r) ** 643 / (1 - r) ** 648
    assert loss + extra < 1
    feedback = beta / (1 - loss - extra) ** 2
    return feedback, dict(
        radius=z.up(radius), mag=z.up(mag), edge=z.up(loss), dup=z.up(extra), feedback=z.up(feedback)
    )


def result(feedback):
    box = json.loads((DATA.parent / "wilson_square_products.json").read_text())["boxes"]["6"]
    sq = json.loads((DATA.parent / "wilson_square_operator.json").read_text())
    rect = json.loads((DATA.parent / "wilson_rectangle_paths.json").read_text())["combined_e10"]
    dr = json.loads((DATA.parent / "wilson_dressed_rectangles.json").read_text())
    g = arb(box["denom_low"]) / 10**10
    D = arb(box["vacuum_low"]) / 10**10
    df = arb(sq["wtd"]) / 10**10
    old = arb(rect["rectangles"]) / 10**10 + arb(box["wind_upper"]) / 10**10 / g / D
    allsets = arb(dr["rect"] + dr["wind"]) / 10**10
    target = a(".1014889")
    sqcost = df / (2 * g) + feedback * target.sqrt() / 2
    return dict(
        conditional_square=z.up(sqcost),
        slope=z.up(feedback / 2),
        simple_constant=z.up(old + df / (2 * g)),
        all_constant=z.up(allsets + df / (2 * g)),
        simple_low=down((target - sqcost - old) * g * D),
        all_low=down((target - sqcost - allsets) * g * D),
    )


def run(bits, mix, contact):
    ctx.prec = bits
    z.B = arb(102) / 100
    z.Fields.coeffs.cache_clear()
    beta, stats = magnetic(mix, contact)
    feedback, rc = coherence(beta)
    out = result(feedback)
    return dict(local=stats, coherence=rc, result=out)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    opt = p.parse_args()
    mix, contact = geom(6)
    out = run(160, mix, contact)
    assert out == run(256, mix, contact)
    assert out["result"]["slope"] < 169430000 and out["coherence"]["feedback"] < 338860000
    for name, cap, raw in [("simple", a(".056187"), a(".06672")), ("all", a(".066186"), a(".05000"))]:
        assert out["result"][name + "_constant"] < cap * 10**10
        assert cap + raw / a("1.67219") + a(".016943") * a(".1014889").sqrt() < a(".1014889")
    out["opposite"] = dict(mix)
    out["pairs"] = {str(k): n for k, n in contact.items()}
    data = json.dumps(out, indent=2, sort_keys=True) + "\n"
    if opt.write:
        DATA.write_text(data)
    assert DATA.read_text() == data
    print(data, end="")


if __name__ == "__main__":
    main()
