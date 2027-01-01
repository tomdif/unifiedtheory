"""Independent finite checks for the Wilson slice and boundary calculations.

No Monte Carlo, machine floats or stored coefficients. The examples
do not imply any estimates uniform in the cutoffs. Run in the repo with
python3 -B scripts/wilson_boundary_ward.py [--check].
"""

import argparse
import itertools as it
import json
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path
from random import Random

if not __debug__:
    raise RuntimeError("Please run with assertions enabled")


def clean(a):
    return {x: n for x, n in a.items() if n}


def add(*terms):
    out = defaultdict(int)
    for a in terms:
        for k, c in a.items():
            out[k] += c
    return clean(out)


# Two real Fock variables, b = 1. Compare normal ordering by derivative
# contractions with direct action on polynomials in the Bargmann basis.
def star(x, y):
    out = defaultdict(int)
    for (a, b, c, d), v in x.items():
        for (i, j, k, l), w in y.items():
            for e in range(1 + min(c, i)):
                for f in range(1 + min(d, j)):
                    m = comb(c, e) * comb(i, e) * factorial(e)
                    n = comb(d, f) * comb(j, f) * factorial(f)
                    out[a + i - e, b + j - f, c + k - e, d + l - f] += v * w * m * n
    return clean(out)


def apply_op(x, p):
    out = defaultdict(int)
    for (a, b, c, d), v in x.items():
        for (i, j), w in p.items():
            if i >= c and j >= d:
                e = w * v
                for k in range(c):
                    e *= i - k
                for k in range(d):
                    e *= j - k
                out[a + i - c, b + j - d] += e
    return clean(out)


def dot(x, y):
    return sum(factorial(i) * factorial(j) * v * y.get((i, j), 0) for (i, j), v in x.items())


def skew():
    f = {(0, 1, 2, 0): 1, (0, 0, 0, 2): 2, (1, 0, 0, 1): -3, (1, 1, 0, 1): 1}
    f = add(f, {(c, d, a, b): -v for (a, b, c, d), v in f.items()})
    v = {(0, 0): 1, (2, 1): 3, (3, 4): -1}
    h = {(0, 0, 0, 0): 1}
    u = [v]
    ans = []
    for n in range(1, 11):
        h = star(h, f)
        u.append(apply_op(f, u[-1]))
        w = apply_op(h, v)
        assert u[-1] == w
        if n % 2 == 0:
            val = dot(v, w)
            assert val == (-1) ** (n // 2) * dot(u[n // 2], u[n // 2]) and val
            ans.append(dict(power=n, terms=len(h), pair=val))
    return ans


# Cochain algebra with cell indices (base point, increasing tangent axes).
def shift(x, i, k=1):
    return x[:i] + (x[i] + k,) + x[i + 1 :]


def incidence(a, adj=False, half=False):
    out = defaultdict(int)
    for (x, t), c in a.items():
        if adj:
            for i, j in enumerate(t):
                u = t[:i] + t[i + 1 :]
                out[shift(x, j), u] += (-1) ** i * c
                out[x, u] -= (-1) ** i * c
        else:
            for j in set(range(4)) - set(t):
                u = tuple(sorted(t + (j,)))
                v = (-1) ** u.index(j) * c
                if not half or j != 3 or x[3] > 0:
                    out[shift(x, j, -1), u] += v
                out[x, u] -= v
    return clean(out)


def lap(a):
    out = defaultdict(int)
    for (x, t), v in a.items():
        out[x, t] += 8 * v
        for i in range(4):
            for j in (-1, 1):
                out[shift(x, i, j), t] -= v
    return clean(out)


def reflection(x, t):
    return x[:3] + (-1 - x[3] - int(3 in t),), (-1 if 3 in t else 1)


def extend(a):
    out = dict(a)
    for (x, t), v in a.items():
        y, sign = reflection(x, t)
        assert x[3] >= 0 and y[3] < 0
        out[y, t] = sign * v
    return out


def fold(a):
    out = defaultdict(int)
    for (x, t), v in a.items():
        if x[3] >= 0:
            out[x, t] += v
        else:
            y, sign = reflection(x, t)
            if y[3] >= 0:
                out[y, t] += sign * v
    return clean(out)


def test_reflection():
    rng = Random(9417)
    nr = 0
    for degree in range(5):
        for test in range(7):
            a = {}
            for t in it.combinations(range(4), degree):
                for time in range(3):
                    x = tuple(rng.randint(-1, 1) for _ in range(3)) + (time,)
                    a[x, t] = rng.randrange(1, 1000)
            e = extend(a)
            for adj in (True, False):
                assert not incidence(incidence(a, adj, True), adj, True)
                assert incidence(e, adj) == extend(incidence(a, adj, True))
            assert lap(e) == add(incidence(incidence(e), True), incidence(incidence(e, True)))
            # An arbitrary asymmetric test on the cover including mirror cells.
            b = {(shift(x, 3, -1), t): rng.randrange(1, 999) for x, t in a}
            assert fold(lap(b)) == add(
                incidence(fold(incidence(b, True)), False, True),
                incidence(fold(incidence(b)), True, True),
            )
            nr += 1
    return nr


def reduce_word(word):
    ans = []
    for x in word:
        if ans and ans[-1] == -x:
            ans.pop()
        else:
            ans.append(x)
    return ans


def inv(w):
    return [-x for x in w[::-1]]


def cube():
    edges = {}

    def path(axes, start=0):
        ds = start
        w = []
        for i in axes:
            assert not ds & (1 << i)
            w.append(edges.setdefault((ds, i), len(edges) + 1))
            ds |= 1 << i
        return w

    def face(i, j, x):
        return path((i, j), x) + inv(path((j, i), x))

    perms = [(0, 1, 2), (1, 0, 2), (1, 2, 0), (2, 1, 0), (2, 0, 1), (0, 2, 1)]
    full = []
    seen = {}
    for t, u in zip(perms, perms[1:] + perms[:1]):
        r = next(j for j in range(3) if t[j] != u[j])
        assert t[:r] + (t[r + 1], t[r]) + t[r + 2 :] == u
        i, j = t[r : r + 2]
        pre = path(t[:r])
        x = sum(1 << a for a in t[:r])
        w = pre + face(i, j, x) + inv(pre)
        assert reduce_word(path(t) + inv(path(u))) == reduce_word(w)
        a = 3 - i - j
        sign = 1 if i < j else -1
        assert sign == -((-1) ** a) * (1 if x else -1)
        seen[a, x] = sign
        full += w
    assert len(edges) == 12 and len(seen) == 6 and not reduce_word(full)
    return len(seen)


def power_bounds():
    # Every comparison is homogeneous in log(s), log(R), log(B)
    # on 0 <= log(s) <= log(R) <= log(B)/2. Each ratio is a
    # monomial. Rays are a proof for the corresponding scalar bounds.
    rays = ((0, 0, 1), (0, 1, 2), (1, 1, 2))

    def rows(x, y, z):
        H = Q(1, 2)
        partner = -3 * H * x
        first = H * x
        cost = -x - y
        return {
            "frame grouping": (y - z, -y),
            "principal partner": (H * x - z, partner),
            "first linear tail": (3 * H * y - z, -H * y),
            "second linear tail": (y - z, -y),
            "linear correction norm": (5 * H * y - z, y),
            "strip recovery": (2 * x - z, x - y),
            "cubic principal error": (first + partner - y, cost),
            "A derivative principal": (partner + first - z, cost),
            "A derivative correction": (partner + x + first - z, cost),
            "T incidence remainder": (-3 * x + x - y, cost),
            "T incidence error": (first - 3 * x + first - z, cost),
            "T frame averaged": (first - 2 * x - z, cost),
            "T correction": (first - z - 3 * H * x, cost),
            "T frame correction": (first + 3 * H * y - 2 * z, cost),
            "partner second error": (-x - 2 * z, -3 * y),
            "nonlinear shell": (x - z + cost, -3 * y),
            "higher shell": (H * x - 2 * z, -3 * y),
            "tree order cubic": (-z - y, -3 * y),
            "weak mixed quadratic": (-4 * z, -6 * y),
            "weak mixed cubic": (-4 * z + 2 * y, -2 * y),
            "swap QJ": (-5 * z - 4 * y, -4 * z - 6 * y),
            "swap JJ": (-6 * z - 2 * y, -4 * z - 6 * y),
            "swap Q4": (-6 * z - 3 * y, -4 * z - 6 * y),
            "swap remainder": (-7 * z, -4 * z - 6 * y),
        }

    slacks = {}
    for ray in rays:
        for k, (x, y) in rows(*ray).items():
            assert x <= y, (ray, k, x, y)
            slacks.setdefault(k, []).append(str(y - x))
    return slacks


def traces():
    # Weighted enumeration of both pairings of two identical periods.
    # Each period contains two weak steps and two ordinary propagators.
    def mm(A, B):
        return [[sum(x * y for x, y in zip(a, b)) for b in zip(*B)] for a in A]

    def trace(A):
        return sum(x[i] for i, x in enumerate(A))

    def matrix(n, r):
        return [[1 + (i + 1) * (j + 1) + r * int(i == j) for j in range(n)] for i in range(n)]

    records = []
    for n in (2, 3, 4):
        S = matrix(n, 2)
        for rank_one in (True, False):
            K = (
                [[i * j for j in range(1, n + 1)] for i in range(1, n + 1)]
                if rank_one
                else matrix(n, 3)
            )
            A = mm(K, S)
            A2 = mm(A, A)
            Z = trace(A2) ** 2
            Z4 = trace(mm(A2, A2))
            same = flip = both = 0
            for a, b, c, d, u, v, x, y in it.product(range(n), repeat=8):
                t = S[b][c] * S[d][a] * S[v][x] * S[y][u]
                same += t * K[a][b] * K[c][d] * K[u][v] * K[x][y]
                flip += t * K[a][v] * K[u][b] * K[c][d] * K[x][y]
                both += t * K[a][v] * K[u][b] * K[c][y] * K[x][d]
            assert same == both == Z and flip == Z4
            assert 0 < Z4 <= Z and (Z4 == Z) == rank_one
            records.append(dict(n=n, rank_one=rank_one, purity=str(Q(Z4, Z))))
    return records


def two_derivatives():
    # Product interval with polynomial density w = base * t.
    # The one-body fields vanish on the boundary. All rational
    # denominators in the mixed remainder cancel before integration.
    import sympy as sp

    x, y = sp.symbols("x y")

    def integral(p):
        p = sp.Poly(sp.cancel(p), x, y)
        return sum(
            c * sp.Rational(4, (i + 1) * (j + 1))
            for (i, j), c in p.terms()
            if i % 2 == 0 and j % 2 == 0
        )

    t = 5 + x * y + x**2 * y
    # Base is Lebesgue. Choose nontrivial local remainders.
    U = (1 - x**2) * (x + 2)
    V = (1 - y**2) * (3 * y - 1)
    a = 2 * x + x**2
    b = 4 * y - y**3
    P = a - sp.diff(U, x)
    Q0 = b - sp.diff(V, y)
    # Sum of residual product and mixed log derivative, times t.
    # Mixed derivatives of log t in the positive-log convention
    # enter with a plus sign.
    m = (a + U * sp.diff(t, x) / t) * (b + V * sp.diff(t, y) / t) * t
    d = U * V * (sp.diff(t, x, y) - sp.diff(t, x) * sp.diff(t, y) / t)
    score = integral(P * Q0 * t)
    assert score == integral(m + d)
    assert integral(P * t) == integral(a * t + U * sp.diff(t, x))
    assert integral(Q0 * t) == integral(b * t + V * sp.diff(t, y))
    return str(score / integral(t))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true", help="Compare without writing files")
    args = p.parse_args()
    record = dict(
        fock=skew(),
        cochains=test_reflection(),
        cube_faces=cube(),
        power_slacks=power_bounds(),
        trace_examples=traces(),
        two_derivatives=two_derivatives(),
    )
    loc = Path(__file__).resolve().parents[1] / "data" / "wilson_boundary_ward.json"
    s = json.dumps(record, indent=2, sort_keys=True) + "\n"
    if args.check:
        assert s == loc.read_text()
    else:
        loc.write_text(s)
    print(
        "pass",
        len(record["power_slacks"]),
        "scale rows,",
        record["cochains"],
        "reflections,",
        len(record["fock"]),
        "even powers,",
        len(record["trace_examples"]),
        "swap ratios",
    )


if __name__ == "__main__":
    main()
