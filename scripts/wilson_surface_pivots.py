"""Rank selection and signed Haar integrals for cubical SU(2) surfaces."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, permutations
from math import factorial, prod
from pathlib import Path
from argparse import ArgumentParser
import json

RECORD = Path(__file__).resolve().parents[1] / "data" / "wilson_surface_pivots.json"


def shift(t, i, h=1):
    return t[:i] + (t[i] + h,) + t[i + 1 :]


def boundary(cell):
    t, S = cell
    for i in S:
        q = tuple(j for j in S if i != j)
        yield (t, q)
        yield (shift(t, i), q)


def ordered_sides(p):
    t, (i, j) = p
    return [((t, (i,)), 0), ((shift(t, i), (j,)), 0), ((shift(t, j), (i,)), 1), ((t, (j,)), 1)]


def surface(cells):
    P = set()
    for c in cells:
        P ^= set(boundary(c))
    return sorted(P)


def twin(k=2):
    for i, j in product(range(k), repeat=2):
        for sign in [1, -1]:
            w = (i + j) % 2
            R = (i, j, 0, 0)
            for m in [w, 1 - w, 0]:
                g = m + 2
                yield (R if sign == 1 else shift(R, g, -1), (0, 1, g))
                R = shift(R, g, sign)


def facets(P):
    I = defaultdict(list)
    for j, p in enumerate(P):
        assert set(boundary(p)) == {e for e, s in ordered_sides(p)}
        for e in boundary(p):
            I[e].append(j)
    assert all(len(x) in (2, 4, 6) for x in I.values())
    return I


def ranks(P):
    I = facets(P)
    B = {}
    chosen = Counter()

    def put(c):
        while c:
            h = c.bit_length()
            if h in B:
                c ^= B[h]
            else:
                B[h] = c
                return True
        return False

    for e, J in sorted(I.items(), key=lambda x: (len(x[1]), x[0])):
        if put(sum(1 << j for j in J)):
            chosen[len(J)] += 1
    return chosen


def forest(I, reverse=False):
    H = {}

    def root(v):
        if v not in H:
            H[v] = v
        if v != H[v]:
            H[v] = root(H[v])
        return H[v]

    S = set()
    for e in sorted(I, key=lambda e: (len(I[e]), e), reverse=reverse):
        if len(I[e]) == 2:
            continue
        a, b = map(root, boundary(e))
        if a != b:
            H[a] = b
            S.add(e)
    return S


def pairs(I):
    if not I:
        yield ()
        return
    for i in range(1, len(I)):
        for rest in pairs(I[1:i] + I[i + 1 :]):
            yield ((I[0], I[i]),) + rest


def sign_sum(eqs, signs, N):
    # Vertex indices of the fundamental representation are bits.
    # Solve the equality and skew-tensor constraints one component at a time.
    G = [[] for _ in range(N)]
    for u, v, b in eqs:
        G[u].append((v, b))
        G[v].append((u, b))
    assert all(len(g) == 2 for g in G)
    w = Counter(signs)
    power = 0
    bits = {}
    parity = 0
    for start in range(N):
        if start in bits:
            continue
        power += 1
        bits[start] = 0
        todo = [start]
        p = 0
        while todo:
            u = todo.pop()
            p += w[u]
            parity += w[u] * bits[u]
            for v, s in G[u]:
                t = bits[u] ^ s
                if v in bits:
                    if bits[v] != t:
                        return 0
                else:
                    bits[v] = t
                    todo.append(v)
        if p % 2:
            return 0
    return (-1) ** (parity % 2) * 2**power


def direct(P, removed):
    # Fix a forest to identity and evaluate all remaining pairings.
    arr = defaultdict(list)
    eqs = []
    sg = []
    for j, p in enumerate(P):
        for k, (e, neg) in enumerate(ordered_sides(p)):
            a, b = 4 * j + k, 4 * j + ((k + 1) % 4)
            if e in removed:
                eqs.append((a, b, 0))
            elif neg:
                sg.extend((a, b))
                arr[e].append((b, a, 1))
            else:
                arr[e].append((a, b, 0))
    denom = 1
    for J in arr.values():
        denom *= factorial(len(J) // 2 + 1)
    terms = Counter()
    for options in product(*(list(pairs(J)) for J in arr.values())):
        E = list(eqs)
        signs = list(sg)
        for part in options:
            for (a, b, c), (u, v, d) in part:
                E.extend(((a, u, 1 ^ c ^ d), (b, v, 1 ^ c ^ d)))
                signs.extend((a, b))
        terms[sign_sum(E, signs, 4 * len(P))] += 1
    ans = Q(2 ** len(P) * sum(s * t for s, t in terms.items()), denom)
    return ans, terms


def surface_stats(P, slow=True):
    I = facets(P)
    F = forest(I)
    C = ranks(P)
    H = Counter(len(a) for e, a in I.items() if e not in F)
    k = len(P) - sum(C.values())
    result = dict(
        faces=len(P),
        nullity=k,
        link_counts=dict(Counter(map(len, I.values()))),
        pivots=dict(C),
        high_pivots=dict(Counter(len(a) for e, a in I.items() if len(a) > 2 and e not in F)),
        factor=2 ** C[4] * 5 ** C[6],
        tree_factor=2 ** H[4] * 5 ** H[6],
    )
    if slow:
        value, terms = direct(P, F)
        x, _ = direct(P, forest(I, True))
        assert x == value
        result["integral"] = str(value)
        result["counts"] = {str(t): n for t, n in sorted(terms.items())}
        assert abs(value) <= 4**k * result["factor"]
    return result


@lru_cache(None)
def match(ns):
    if not ns:
        return 1
    if sum(ns) % 2 or ns[-1] > sum(ns) // 2:
        return 0
    t = list(ns)
    t[-1] -= 1
    total = 0
    for i in range(len(ns) - 1):
        t[i] -= 1
        total += ns[i] * match(tuple(sorted(j for j in t if j)))
        t[i] += 1
    return total


def price(ns):
    d = sum(ns) // 2
    return Q(2**d * match(tuple(sorted(ns))), factorial(d + 1))


def partitions(n, k):
    if n == 0:
        yield ()
        return
    if k == 0:
        return
    for j in range(1, n + 1):
        for g in partitions(n - j, k - 1):
            if not g or j <= g[0]:
                yield (j,) + g


def local_tests():
    sizes = Counter()
    for n in range(2, 11, 2):
        for t in partitions(n, 6):
            tests = [i for i, u in enumerate(t) for _ in range(u)]
            val = sum(all(a != b for a, b in q) for q in pairs(tuple(tests)))
            assert match(t) == val
            sizes[n] += 1
    factors = {}
    for j in range(1, 9):
        f = Q(0)
        for p in permutations(range(j)):
            T = set()
            r = 0
            for i in range(j):
                if i not in T:
                    r += 1
                    while i not in T:
                        T.add(i)
                        i = p[i]
            f += Q(1, 2**r)
        f /= factorial(j)
        assert f == Q(factorial(2 * j), 4**j * factorial(j) ** 2)
        factors[j] = str(f)
    return dict(
        permutations=factors,
        tests=dict(sizes),
        link_factors={
            "".join(map(str, t)): str(price(t))
            for t in [
                (1, 1),
                (2, 2),
                (1, 1, 2),
                (1, 1, 1, 1),
                (2, 2, 2),
                (2, 2, 1, 1),
                (3, 2, 1),
                (3, 3),
                (1, 1, 1, 1, 1, 1),
            ]
        },
    )


def verify():
    zero = (0, 0, 0, 0)
    cube = [(zero, (0, 1, 2))]
    d = surface_stats(surface(cube))
    assert d["integral"] == "4"
    # Two elementary cubes in complementary directions sharing one link.
    pair = cube + [((0, -1, 0, 0), (0, 1, 3))]
    p = surface_stats(surface(pair))
    assert p["nullity"] == 2 and p["integral"] == "16"
    Y = surface_stats(surface(twin()))
    assert Y["integral"] == "1/2"
    assert Y["nullity"] == 1 and Y["tree_factor"] == 4 and Y["factor"] == 1
    return dict(cube=d, two_cubes=p, grid=Y, local=local_tests())


def main():
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = json.dumps(verify(), sort_keys=True, indent=2) + "\n"
    if args.write:
        RECORD.write_text(data)
    assert RECORD.read_text() == data
    print(data, end="")


if __name__ == "__main__":
    main()
