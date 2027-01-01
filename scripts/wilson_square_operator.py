"""Degree weighting, deleted-law angular moments and the square operator at b=1.02."""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import factorial
from pathlib import Path
import json
from flint import arb, ctx

import wilson_two_slice_square as z
from wilson_square_products import local, a, down

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "data" / "wilson_square_operator.json"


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
            for j in range(4)
            if i != j
            for d in (-1, 1)
            if 0 <= shift(x, j, d)[3] <= 1
        }

    @lru_cache(None)
    def near(e):
        return {e} | {t for v in staples(e).values() for t in v}

    def sep(gs):
        return all(x not in near(y) for a, b in combinations(gs, 2) for x in a for y in b)

    opp = [((0, t, 0, 0), 0) for t in [0, 1]]
    p = frozenset([opp[0]] + list(staples(opp[0])[1, 1]))
    r = {e: {k: u for k, u in staples(e).items() if not p.intersection(u)} for e in p}
    for e in p:
        centers = [u[1] for u in r[e].values()]
        assert len(centers) == 4 and sep([[x] for x in centers])
        assert all(x not in v for x in centers for g in p - {e} for v in r[g].values())
        assert all(x[1] < 3 for x in centers)
    # Prices in units of 10^-4. Type indices are spatial pair,
    # mixed pair, single spatial, single temporal.
    units = [351, 1000, 1105, 1530]
    counts = Counter()
    for u, v in product(combinations(r[opp[0]].values(), 2), combinations(r[opp[1]].values(), 2)):
        items = u + v
        assert len(set(x for path in items for x in path)) == 12
        candidates = []
        for gs in product(*[[s[:2], s[1:], (s[0],), (s[1],), (s[2],)] for s in items]):
            if not sep(gs):
                continue
            code = tuple(
                sorted((0 if len(g) == 2 else 2) + int(any(x[1] == 3 for x in g)) for g in gs)
            )
            x, y, i, j = code
            candidates.append((units[x] * units[y] * units[i] * units[j], code))
        counts[min(candidates)] += 1
    assert sum(counts.values()) == 36
    return counts


def check_variance():
    # Bessel ratio monotonicity and c_1(r)/r decreasing.
    radius = a("5.12")
    n = 4096
    floor = arb(1)
    for i in range(n):
        x = radius * i / n
        y = radius * (i + 1) / n
        m = z.char(1, y)
        u = z.char(1, x) / x if i else a(".25")
        floor = min(floor, 1 - m**2 - u)
    assert floor > a(".331")
    # Conditional variance of a projection to a 3-space loses at most 3 eps.
    k = 4 * z.char(1) ** 5
    shift = (5 * k**2 / (4 * (1 - k))).sinh()
    assert floor - 3 * shift > a(".33")
    # The temporal single-link bound through field length 6b.
    for i in range(n):
        x = (6 * z.B) ** 2 * i / n
        y = (6 * z.B) ** 2 * (i + 1) / n
        if i < 100:
            assert y / 4**4 < a(".0119")
        else:
            assert z.char(1, y.sqrt()) ** 4 < a(".0119") * x
    return down(floor - 3 * shift)


def angles():
    r, R, M, N, H, P, *_ = local(arb(0))
    assert P < a(".0351") and N < a(".1105")
    # The elementwise conditional bound for a mixed pair is below .48.
    b = z.B
    e = a(".00356")
    loss = (e**2 / (1 - e)).sinh()
    upper = (
        (
            a(".08952")
            + a(".00530") * ((4 + 4 * e / b) ** 2 + 25)
            + a(".00790") * (4 + 4 * e / b) * 5
        ).sqrt()
        + loss
    ) ** 2
    assert upper * (r - a(".00792")) < a(".1000") and a(".0119") * b**2 * (6 + 30 * r) < a(".1530")
    v = 4 + 6 * (r + R)
    g = geom(6)
    mix = sum(n * arb(val).sqrt().sqrt() / 10000 for (val, code), n in g.items())
    base = 16 + 8 * (v - 4) + 4 * mix
    signed = base - 4 * a(".33") * v
    return (
        base,
        signed,
        dict(
            variance_low=check_variance(),
            counts={"".join(map(str, k)): n for (val, k), n in g.items()},
            base=z.up(base),
            signed=z.up(signed),
            mean=z.up(v),
            mixed=z.up(mix),
        ),
    )


def disjoint():
    base, signed, record = angles()
    b = z.B
    u = z.char(1)
    w = u**4
    c = 1 + 4 * w * u**2
    k = 4 * w * u
    t = b + k
    assert t < a("1.024")
    # Absorb the temporal coefficient into the vector defining S.
    lead = 2 * z.alpha(1) * signed.sqrt()
    scale = 4 * t
    ratio = lambda n: z.char(n, scale) / z.char(1, scale)
    tail = sum((j + 1) * z.alpha(j) * ratio(j) ** 4 for j in range(2, 13))
    # c_j/c_1 <= 1, alpha_j <= 2 (j+1)(1+j/b) (b/2)^j/(j+1)!
    j = 13
    tail += 4 * (j + 1) ** 2 * (1 + j / b) * (b / 2) ** j / factorial(j + 1)
    assert (arb(j + 2) / (j + 1)) ** 2 * (1 + (j + 1) / b) / (1 + j / b) * (b / 2) / (j + 2) < a(".5")
    # Conditional exponential replacement for twelve incident linear factors.
    defect = (12 * k * k / (4 * (1 - k))).sinh()
    err = defect * sum((i + 1) * z.alpha(i) for i in range(1, 13)) + defect * 4 * (j + 1) ** 2 * (
        1 + j / b
    ) * (b / 2) ** j / factorial(j + 1)
    p = a(".0119") * t**2 * (lead + tail * base.sqrt()) + err
    pair = p**2 * w / c**2
    near = w / c**2 * local(arb(0))[-1]
    assert pair < near
    op = 13 * near + 635 * pair
    return op, dict(
        **record,
        pair=z.up(pair),
        near=z.up(near),
        error=z.up(err),
        tail=z.up(tail),
        p=z.up(p),
        op=z.up(op)
    )


def run(bits):
    ctx.prec = bits
    z.B = arb(102) / 100
    z.Fields.coeffs.cache_clear()
    u = z.char(1)
    w = u**4
    c = 1 + 4 * w * u**2
    box = json.loads((RECORD.parent / "wilson_square_products.json").read_text())["boxes"]["6"]
    rec = json.loads((RECORD.parent / "wilson_rectangle_paths.json").read_text())["combined_e10"]
    op, record = disjoint()
    D = arb(box["vacuum_low"]) / 10**10
    g = arb(box["denom_low"]) / 10**10
    delta = arb(box["excess"]) / 10**10
    weighted = (1 + delta) * 648 * w / c**2 * local(arb(1))[-1]
    cost = (weighted + op) / 2 / g
    other = arb(rec["rectangles"]) / 10**10 + arb(box["wind_upper"]) / 10**10 / g / D
    total = cost + other
    remain = (a(".1014889") - total) * g * D
    assert op < a(".044333") and weighted < a(".090617")
    assert total < a(".079108") and remain > a(".037426")
    return dict(
        singleton=record,
        wtd=z.up(weighted),
        cost=z.up(cost),
        total=z.up(total),
        remain_low=down(remain),
    )


def main():
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    out = run(160)
    assert run(256) == out
    data = json.dumps(out, indent=2, sort_keys=True) + "\n"
    if args.write:
        RECORD.write_text(data)
    assert data == RECORD.read_text()
    print(data, end="")


if __name__ == "__main__":
    main()
