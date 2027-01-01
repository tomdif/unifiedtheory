"""Gaussian conditional estimates for the bent boundary of two squares."""

from argparse import ArgumentParser
import json
from pathlib import Path
from itertools import product, combinations
from math import factorial, comb

from flint import ctx, arb
import wilson_two_slice_square as z
from wilson_rectangle_paths import Sixth, ROWS, amp
from wilson_dressed_rectangles import magnetic
from wilson_square_products import local, a

DATA = Path(__file__).resolve().parents[1] / "data" / "wilson_bent_paths.json"

# Entries in units of 10^-9.
ENDS = {
    (1, 1): (2800000, 0, 197000, 1315000),
    (1, 2): (90000, 2000, 50000, 120000),
    (2, 2): (100, 1, 9750, 0),
}


class Wide(Sixth):
    def __init__(self, j, k):
        z.Fields.__init__(self, 9, 10, 37, 2)
        self.j, self.k = j, k
        self.P = 6
        self.W = 6 * self.N + 3
        self.H = 6 * self.L + 1


def geometry():
    # Spatial boundary of the bent pair on directions 0,1 and 0,2.
    L = 6

    def shift(x, i):
        return tuple((y + (j == i)) % L for j, y in enumerate(x))

    def face(x, i, j):
        return frozenset([(x, i), (x, j), (shift(x, i), j), (shift(x, j), i)])

    zero = (0, 0, 0)
    axis = (zero, 0)
    arms = []
    for d in (1, 2):
        arms.append([(zero, d), (shift(zero, d), 0), (shift(zero, 0), d)])
        assert frozenset(arms[-1] + [axis]) == face(zero, 0, d)
    boundary = set(arms[0] + arms[1])
    assert len(boundary) == 6
    faces = [face(x, i, j) for x in product(range(L), repeat=3) for i, j in combinations(range(3), 2)]
    removed = [face(zero, 0, d) for d in (1, 2)]
    contacts = [p & boundary for p in faces if p not in removed and len(p & boundary) > 1]
    assert len(contacts) == 2
    assert all({arms[0][i], arms[1][i]} in contacts for i in (0, 2))
    for e in boundary:
        assert sum(e in p for p in faces if p not in removed) == 3
    return dict(links=len(boundary), contacts=len(contacts), placements=3 * L**3 * 4)


def signs():
    results = {}
    for key, p in ENDS.items():
        f = Wide(*key)
        f.polynomial()
        results[str(key)] = f.test(*p, decimal=10**9)
        f.coeffs.cache_clear()
        del f
    return results


def radial():
    b = z.B
    for i in range(4096):
        lo = 3 * arb(i) / 4096
        hi = 3 * arb(i + 1) / 4096
        assert hi * z.char(1, b * (hi + 1)) < a(".20") * lo**2 + a(".35")
    # c_3(br)^6 <= 2.85e-10 r^8 for r>=0. First r<=1 by series.
    M = arb(285) / 10**12
    assert ((b / 2) ** 3 / 24) ** 6 < M
    n = 8192
    assert M * 16**8 > 1
    for i in range(n):
        lo = 1 + arb(15 * i) / n
        hi = 1 + arb(15 * (i + 1)) / n
        assert z.char(3, b * hi) ** 6 < M * lo**8
    # When |A|<=3 and conditioning on the time partner.
    T = a(".00000074")
    assert ((b / 2) ** 3 / 24) ** 6 < T
    for i in range(2048):
        lo = 1 + arb(3 * i) / 2048
        hi = 1 + arb(3 * (i + 1)) / 2048
        assert z.char(3, b * hi) ** 6 < T * lo**2
    return M, T


def large_field():
    # Noncentral chi-square tail at 9 and shift 4 in staple units.
    b = z.B
    x = 81 * b / 2
    v = 16 * b / 2
    # Conditional shape 2+k. Bound the omitted Poisson mass by twice its first term.
    last = 55
    total = arb(0)
    for k in range(last):
        total += v**k / factorial(k) * sum(x**j / factorial(j) for j in range(2 + k))
    assert v / (last + 1) < a(".5")
    return (-v).exp() * ((-x).exp() * total + 2 * v**last / factorial(last))


def gauss_eighth(x):
    b = z.B
    return sum(
        arb(comb(5, 4 - j) * factorial(4)) / factorial(j) * (2 / b) ** (4 - j) * x**j
        for j in range(5)
    )


def endpoint(s, t, v, r):
    # s and t are bounds for E|A|^2 and E |A|^2 |B|^2 respectively.
    b = z.B
    L = 1 + 4 / b
    d = a(".2") * s + a(".35")
    h = a(".2") * t + a(".35") * s
    D = a(".2") * (s * t).sqrt() + a(".35") * s.sqrt()
    S = s + L + 2 * d
    T = t + 2 * L * s + L * L + 4 * (h + L * d) + 4 * D
    V = v + 6 * r + z.char(1, 4 * b)
    W = s + 1 + 6 * r
    X = W + 1 + 2 * d + 2 * z.char(1, 4 * b)
    return S, T, V, W, X


def eval_poly(p, s, t, v):
    return (p[0] + p[1] * 2 * s + p[2] * t + p[3] * v) / 10**9


def upper(s, t, v, r, rad):
    S, T, V, W, X = endpoint(s, t, v, r)
    prob = 2 * large_field()
    assert prob < a(".00000153")
    sixth = arb(1) / 6

    def correct(u, d):
        return (u**sixth + 4 * d**sixth / 10**6) ** 6

    terms = {}
    low = arb(0)
    for (j, k), p in ENDS.items():
        d = arb((j + 1) * (k + 1))
        middle = correct(eval_poly(ROWS[(j, k)], s, t, v), d)
        # The bounding polynomial is nonnegative everywhere.
        assert 4 * p[0] * p[2] >= p[3] ** 2 or 4 * p[0] * p[2] >= max(0, p[3] - 2 * p[1]) ** 2
        end = correct(eval_poly(p, S, T, V), d) + prob * d
        term = (1 + (j != k)) * amp(j) * amp(k) * middle**sixth * end ** (2 * sixth)
        low += term
        terms[str((j, k))] = [z.up(x) for x in (middle, end, term)]
    M, H = rad
    assert X < 25
    end = M * (gauss_eighth(0) + (gauss_eighth(25) - gauss_eighth(0)) * X / 25)
    mid = H * W
    total = high = arb(0)
    for j in range(1, 13):
        y = amp(j) * arb(j + 1).sqrt()
        if j >= 3:
            center = min(mid**sixth, z.char(j, 4 * z.B))
            high += y * (2 * total + y) * center * end ** (2 * sixth)
        total += y
    j = 13
    tail = 8 * (j + 1) ** 2 * (z.B / 2) ** (j - 1) / factorial(j)
    high += tail * (2 * total + tail)
    C = low + high
    return C, dict(
        gaussian_e10=[z.up(x) for x in (S, T, V, W, X)],
        terms=terms,
        low=z.up(low),
        high=z.up(high),
        total=z.up(C),
        squared=z.up(C * C),
    )


def run(bits, full=True):
    ctx.prec = bits
    z.B = arb(102) / 100
    z.Fields.coeffs.cache_clear()
    out = dict(geometry=geometry(), tail=z.up(large_field()))
    if full:
        out["signs"] = signs()
    rad = radial()
    d = local(arb(1))
    for tag, values in [
        ("dressed", (*magnetic(3), d[0])),
        ("bare", tuple(a(q) for q in ("4.0142", "16.815", "1.369", ".19477"))),
    ]:
        C, result = upper(*values, rad)
        out[tag] = result
    return out


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--write", action="store_true")
    p.add_argument("--quick", action="store_true")
    args = p.parse_args()
    assert not (args.quick and args.write)
    out = run(160, not args.quick)
    assert out == run(256, not args.quick)
    data = json.dumps(out, indent=2, sort_keys=True) + "\n"
    print(data, end="")
    if args.write:
        DATA.write_text(data)
    old = json.loads(DATA.read_text())
    if args.quick:
        del old["signs"]
    assert out == old
