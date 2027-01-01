"""Integer price tables for WILSON_WEIGHTED_FOREST.md and WILSON_FRONTIER.md."""

import sys
from itertools import product
from flint import arb, ctx

sys.dont_write_bytecode = True
import wilson_weighted_forest as forest

if not __debug__:
    raise RuntimeError("Assertions required")
ctx.prec = 192
DIG = 55
DEN = 1 << DIG


def up(x, den=DEN):
    n = int((x * den).upper().ceil().unique_fmpz())
    assert 0 <= x * den <= arb(n) and n < 1 << 63
    return n


def down(x, den=10**12):
    n = int((x * den).lower().floor().unique_fmpz())
    assert x * den >= n
    return n


def weights(kind, b, exponent):
    assert kind in ("HK", "W") and 0 < b < 2
    assert 0 <= exponent <= arb(7) / 6 + arb(1) / 10**40

    def c(k):
        if kind == "HK":
            return (-arb(k * (k + 2)) / (2 * b)).exp()
        return b.bessel_i(k + 1) / b.bessel_i(1)

    def term(k):
        return c(k) * (arb(k + 1) / 2) ** 3 * (arb(3) / (k + 1)) ** exponent

    def series(first):
        j = first + 24
        t = sum(term(k) for k in range(first, j, 2))
        ratio = (arb(j + 3) / (j + 1)) ** 3
        ratio *= (-arb(2 * j + 4) / b).exp() if kind == "HK" else (b / (2 * (j + 2))) ** 2
        assert 0 < ratio < arb(1) / 10
        return t + arb(0, term(j) / (1 - ratio))

    return arb(1), c(1), series(2), series(3)


def states():
    for u in range(1, 7):
        for f in range(7 - u):
            for h in range(u + 1):
                for p in [0, 1] if h else [u % 2]:
                    for flat in [0, 1] if u == 2 and not h else [0]:
                        yield u, f, h, p, flat


def ordinary(s):
    u, f, h, p, _ = s
    return not (f <= 1 and ((u == 1 and h == 0) or (u == 2 and p == 0)))


class Rows:
    def __init__(self, kind, milli, a, z, ell, lam, old=False):
        b, self.a, self.z, self.ell, self.lam = (arb(x) / 1000 for x in (milli, a, z, ell, lam))
        assert 1000 < lam <= ell and z >= a > 0
        self.w = weights(kind, b, arb(0) if old else arb(7) / 6)
        self.g = {
            (2, 1): arb(1),
            (2, 0): arb(2) ** (arb(1) / 6),
            (4, 0): 2 * (arb(73) / 324) ** (arb(1) / 6),
            (6, 0): arb(2) ** (arb(3) / 2) * (arb(581761) / 746496) ** (arb(1) / 8),
        }
        d0 = forest.ROUTE if old else forest.REDUCED
        self.hi = {(d, h): (arb(d0[d]) / 500).exp() for d in range(2, 7) for h in range(1, d + 1)}
        self.raw = {s: sum((v for code, v in self.actions(s)), arb(0)) for s in states()}
        self.R = {s: v * self.ell for s, v in self.raw.items()}

    def value(self, u, h, p, i, j, k, flat):
        d, hh = u + i + j + k, h + j + k
        if d < 2 or (p + i + k) % 2 or (d == 2 and hh == 1):
            return None
        g = self.hi[d, hh] if hh else self.g[d, flat if d == 2 else 0]
        return (
            g
            * self.w[1] ** i
            * self.w[2] ** j
            * self.w[3] ** k
            * self.a ** (3 * i - (u - h))
            * self.z ** (3 * (j + k) - h)
        )

    def actions(self, state):
        u, f, h, p, g = state
        for word in product(range(4), repeat=6 - u - f):
            i, j, k = (word.count(r) for r in (1, 2, 3))
            flat = int(word.index(1) == 4) if u == 1 and i else g
            v = self.value(u, h, p, i, j, k, flat)
            if v is not None:
                yield word, v

    def reset(self):
        for d in (2, 4, 6):
            self.g[d, 0] = (
                arb(
                    max(
                        up(self.g[d, 0]),
                        *(up(self.hi[d, j] * (self.a / self.z) ** j) for j in (1, 2))
                    )
                )
                / DEN
            )
        self.g[2, 1] = self.g[2, 0]

    def encode(self, tau, depth, cut, mode):
        assert 0 < tau <= 1000
        cap = up(arb(tau) / 1000 * self.lam / self.ell)
        lines = []
        for u in range(7):
            for h in range(u + 1):
                for p in range(2) if h else [u % 2]:
                    token = u + 8 * h + 64 * p
                    for i, j, k in product(range(7 - u), repeat=3):
                        if i + j + k > 6 - u:
                            continue
                        for f in (0, 1):
                            v = self.value(u, h, p, i, j, k, f)
                            if v is not None:
                                lines.append([token, i, j, k, f, up(v * self.lam)])
        future = []
        costs = {s: up(v * self.lam) for s, v in self.raw.items()}
        for u, f, h, p, g in self.raw:
            fv = max(
                v
                for (i, j, k, r, o), v in costs.items()
                if i >= u and j >= f and h <= k <= h + i - u and (i > u or (k, r, o) == (h, p, g))
            )
            v = min(cap, fv)
            t = u + 8 * h + 64 * p
            future.append([t, f, g, v])
            if u == 2 and h:
                future.append([t, f, 1, v])
        allrows = [[DIG, depth, cap, cut, mode, len(lines)], *lines, [len(future)], *future]
        return "".join(" ".join(map(str, v)) + "\n" for v in allrows)
