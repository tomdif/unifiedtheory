"""Local Wilson bounds in the presence of a vertex-disjoint exterior weight.

See WILSON_EXTERIOR_MOMENTS.md. Numerics use Arb or exact rationals.
"""

from collections import Counter
from itertools import product, combinations
from math import factorial
from fractions import Fraction as F
from types import SimpleNamespace
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
sys.dont_write_bytecode = True
from wilson_shared_sites import A, R, TOP, RHO, arb, ctx, character, visit, mp, cf
from wilson_angular_transfer import U, N, O, step

FIRST = 835
raw_Q = R(115, 100)


def geometry():
    e = O
    for a, b in combinations(range(4), 2):
        p, q = U[e][a], U[e][b]
        assert p[0] not in N[q[1]] and p[1] not in N[q[0]]
        for j in (0, 1):
            assert (p[j] in N[q[j]]) == (a // 2 != b // 2)
    face = {O, *U[O][0]}
    corners = {v for t in face for v in (t[0], step(*t))}
    assert len(corners) == 4
    options = [[w for w in U[t] if not face.intersection(w)] for t in sorted(face)]
    assert all(len(L) == 3 for L in options)
    for L in options:
        assert any(
            all(i not in N[j] for i, j in combinations(links, 2))
            for links in product(*(w[:2] for w in L))
        )
    hist = Counter()
    for word in product(*options):
        use = Counter(sum(word, ()))
        pool = [t for t, n in use.items() if n == 1 and (t[0] in corners or step(*t) in corners)]
        sets = [()]
        for t in pool:
            sets.extend([s + (t,) for s in sets if not N[t].intersection(s)])
        hist[max(map(len, sets))] += 1
    assert hist == {0: 2, 2: 16, 3: 8, 4: 55}
    return dict(sorted(hist.items()))


def repeated(b):
    # Extra allowance at multiplicity at least three.
    def radial(i, y):
        if y.is_zero():
            return A(1)
        return (1, 2, 6)[i] * y.bessel_i(i + 1) / (y / 2) ** (i + 1)

    q = A(1009) / 1000
    for j in range(256):
        a, z = j * b / 256, (j + 1) * b / 256
        assert radial(0, z) * radial(2, z) < q * q * radial(1, a) ** 2
    assert b / (4 * character(1, b)) < q * 104 / 100
    assert 2 * q * q / 3 < arb(cf(RHO))
    assert F(104, 100) ** 3 * F(3, 4) < 1 and F(104, 100) * 3 / 5 < 1


def G(s):
    return 4 + s / (6 + s / 8)


def k_bound(b):
    k = character(1, 4 * b) ** 2
    for _ in range(24):
        x = b * b * (4 + 8 * k.sqrt() + 4 * k)
        k = (x / G(x) ** 2).upper()
    return k


def up(x, d=TOP):
    return visit.up(x, d)


def rd(x, d):
    return R(up(x, d), d)


def plan(endpoint, bits=192):
    ctx.prec = bits
    assert FIRST < endpoint <= 860
    a, b = A(FIRST) / 1000, A(endpoint) / 1000
    repeated(b)
    hist = geometry()
    c = [A(1)] + [character(j, b) for j in range(1, 14)]
    y = [A(1)] + [character(j, 3 * b) for j in range(1, 12)]
    m = character(1, 4 * b)
    adj = character(2, 4 * b)
    k = k_bound(b)
    x4 = b * b * (4 + 12 * k)
    x3 = b * b * (3 + 6 * k)
    full = x4 / G(x4) ** 2
    s = 16 * b * b
    assert s < 16
    slope = s / (24 + s + 4 * s / (8 + s / 10)) ** 2
    W2, W3 = [rd(1 + 3 * x4 * slope * adj**p, 10**5) for p in (0, 1)]
    assert 1 < W3 < W2 < 2
    # Bound the first harmonic in the deleted law by the detour identity.
    z = 1 - (1 - (4 / G(9 * a * a)) ** 4) * (1 - k) / 3
    detour = sum(n * (1 if p == 0 else k * m ** (p - 2)) for p, n in hist.items())
    first = (b / 4) ** 4 * z * detour
    t = 9 * b * b
    assert t < 16
    fourth = t / G(t) ** 4 * x3 / y[1] ** 4
    assert 0 < fourth < 1
    coeff = [A(1), first] + [v**4 * fourth for v in y[2:]]
    tail = 2 * 13**2 * ((3 * b / 2) ** 12 / factorial(13)) ** 4
    assert (A(14) / 13) ** 2 * (3 * b / 28) ** 4 < A(1) / 2
    # For a fixed target 1+q, the difference has nonnegative multipliers
    # against each a_j. The upper at the endpoint uses their absolute bounds.
    z0 = sum((j + 1) ** 2 * c[j] * coeff[j] for j in range(1, 12))
    v = 3 * c[2] + 3 * tail
    for j in range(1, 12):
        v += (j + 1) * coeff[j] * sum((l + 1) * c[l] for l in range(abs(j - 2), j + 3, 2))
    Q = max(R(11001, 10000), rd(1 + v / (1 + z0), 10**5))
    assert 1 < Q < raw_Q < 2 and v < arb(cf(Q - 1)) * (1 + z0)
    den = 1 - z0 - tail
    assert den > 0
    # E chi_1 - 2 u(b) for a tilted plaquette in the same exterior law.
    # c_j' >= 0 and <= j c_j / b + c_{j+1}; retain the -u term.
    assert 1 / b > c[1] and a > 0
    change = tail
    for j in range(1, 12):
        change += (j + 1) ** 2 * coeff[j] * ((j / a - character(1, a)) * c[j] + c[j + 1])
    delta = 2 * change / den
    C = rd(adj, 10**6)
    fac = [1 + 3 * C**p for p in range(4)]
    co = {0: R(4), 1: max(fac[1], 4 * RHO**2), -2: max(W2, 4 * RHO**3), 2: W2, 3: W3}
    u = rd(c[1], 10**9)
    lo = u - R(1, 10**9)
    assert arb(cf(lo)) < c[1] < arb(cf(u)) and 5 * u * RHO < 1
    assert 4 - 8 * u**2 / (Q - 4 * u**2) - 9000 * u**6 - 12 * 246000 * u**12 > 0
    sys.path.insert(0, str(mp.local.PHYSICAL / "fourlink"))
    from wilson_entropy_extension import characters

    raw, _, mom = characters(b, "1.15", 170)
    assert raw.overlaps(arb(cf(raw_Q)))
    rec = dict(
        geometry=hist,
        one_end=up(k),
        two_ends=up(full),
        three_staples=up(x3),
        four_staples=up(x4),
        adjoint_slope=up(slope),
        radial=up(z),
        first=up(first),
        fourth_factor=up(fourth),
        mean_difference=up(delta),
        upper_u=str(u),
        upper_c=str(C),
        square=str(Q),
        pair=str(W2),
        triple=str(W3),
        raw=mom,
    )
    return SimpleNamespace(B=endpoint, LOW=lo, U=u, CO=co, FAC=fac, C=C, Q=Q, Q1=raw_Q, record=rec)


if __name__ == "__main__":
    import json

    print(json.dumps(plan(int(sys.argv[1])).record, indent=2))
