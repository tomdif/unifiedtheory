"""Exact and outward-rounded checks of the two seam calculations.

No spectral estimate for a Wilson coupling is extracted from these finite models.
"""

import argparse
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import json
from flint import arb as A, fmpq as Q, fmpq_mat as Mat, ctx
from wilson_scalar_flow import directed

ROOT = Path(__file__).resolve().parents[1]
PATH = ROOT / "data" / "wilson_midpoint_trials.json"


def upper(x, digits=18):
    return directed(x.upper(), digits, True)


def lower(x, digits=18):
    return directed(x.lower(), digits)


def geometry(L):
    """Keep multiplicities when identifying spatial translates of the same link."""
    N = 2 * L
    adj = defaultdict(Counter)
    for t in range(N):
        for i in range(4):
            for j in range(i + 1, 4):
                face = [(t, i), (t, j), ((t + (i == 0)) % N, j), ((t + (j == 0)) % N, i)]
                for a, x in enumerate(face):
                    for c, y in enumerate(face):
                        if c != a:
                            adj[x][y] += 1

    def r2(t, i):
        # The nearest incident spatial slice is the origin of each of the two rays.
        u = t % L
        if i == 0 and u == L - 1:
            return 0
        return min(2 * u + (i == 0), 2 * (L - 1 - u) - (i == 0))

    r = {i: r2(*i) for i in adj}
    for i, row in adj.items():
        assert sum(row.values()) == 18
        assert max(abs(r[i] - r[j]) for j in row) <= 2
        assert sum(n * (r[i] - r[j]) ** 2 for j, n in row.items()) <= 12
        assert all(adj[j][i] == n for j, n in row.items())
    h = (L - 1) // 2
    for k in range(1, h + 1):
        outside = set()
        for i, row in adj.items():
            cut = sum(n for j, n in row.items() if (r[i] < 2 * k) != (r[j] < 2 * k))
            assert cut <= 6
            if cut:
                assert r[i] >= 2 * k - 2
                if r[i] >= 2 * k:
                    assert r[i] == 2 * k and i[1] > 0
                    outside.add(i)
        assert len(outside) == (6 if k == h else 12)
    return h


def product_values(a):
    x = Q(1)
    for y in a:
        x *= y
    return x


def ring(K, S, L):
    """All configurations of a ring with two symmetric special edges."""
    N = 2 * L
    h = (L - 1) // 2
    assert 2 * h + 1 == L
    states = list(product(range(len(K)), repeat=N))
    seam = lambda t: (S if t % L == 0 else K)
    p = [product_values(seam(t)[x[t - 1]][x[t]] for t in range(N)) for x in states]
    z = sum(p)
    p = [v / z for v in p]

    def dot(f, g):
        return sum(a * b * c for a, b, c in zip(p, f, g))

    def add(f, g):
        return [x + y for x, y in zip(f, g)]

    def sub(f, g):
        return [x - y for x, y in zip(f, g)]

    def mean(f, keep):
        keys = [tuple(x[j] for j in keep) for x in states]
        w = defaultdict(Q)
        d = defaultdict(Q)
        for i, key in enumerate(keys):
            w[key] += p[i]
            d[key] += p[i] * f[i]
        return [d[k] / w[k] for k in keys]

    def center(f):
        return sub(f, mean(f, ()))

    def q(f, i):
        return sub(f, mean(f, tuple(j for j in range(N) if j != i)))

    def field(t):
        return center([Q((1 + x[t - 1]) * (1 + x[t]), S[x[t - 1]][x[t]]) for x in states])

    F, G = field(0), field(L)
    X = add(F, G)
    cuts = [h, h + L]
    fs, gs = mean(F, cuts), mean(G, cuts)
    assert fs == gs
    C = dot(F, G)
    assert C == dot(fs, fs) and C >= 0

    def check(a, b):
        assert not any(mean(a, cuts)) and not any(mean(b, cuts))
        assert dot(a, b) == dot(a, G) == dot(F, b) == 0
        U, V = sub(F, a), sub(G, b)
        return dot(add(U, V), add(U, V)) == 4 * C + dot(sub(U, V), sub(U, V))

    assert check(sub(F, fs), sub(G, gs))
    trials = 0
    for d in range(h):

        def proposal(t):
            # Depend on a seam neighbor as well as a cut. The two sides need not match.
            idx = (t + d) % N
            return q(
                [Q((1 + x[t - 1]) * (3 + x[idx]) * (2 + x[(t + h) % N]) + t * x[t]) for x in states],
                idx,
            )

        assert check(proposal(0), proposal(L))
        trials += 1
    # A heat-bath step supported at the last interior sites can create cut dependence.
    f = center([Q((x[h - 1] + 1) * (x[h - 2] + 2)) for x in states])
    qf = q(f, h - 1)
    leak = q(qf, h)
    loss = dot(leak, leak)
    if h >= 2:
        assert loss > 0
    assert dot(X, X) >= 4 * C
    return dict(L=L, states=len(states), z=str(z), C=str(C), trials=trials, cut_loss=str(loss))


def joining(K, d, r):
    """Four retained end pairs. A and B are the integrated widths r and d."""
    T = Mat(K)
    m = T.nrows()
    A, B = T**r, T**d
    R = list(product(range(m), repeat=2))
    tr = lambda X: sum(X[i, i] for i in range(m))
    z = tr(T ** (2 * (r + d)))
    zz = tr(T ** (4 * (r + d)))

    def prob(x, y):
        return A[x[0], x[1]] * B[x[1], y[0]] * A[y[0], y[1]] * B[y[1], x[0]]

    def cross(x, y, u, v):
        return (
            A[x[0], x[1]]
            * A[y[0], y[1]]
            * A[u[0], u[1]]
            * A[v[0], v[1]]
            * B[x[1], v[0]]
            * B[u[1], y[0]]
            * B[y[1], x[0]]
            * B[v[1], u[0]]
        )

    assert sum(prob(x, y) for x, y in product(R, repeat=2)) == z
    total, parts, mask = [Q(0) for _ in range(3)]

    def keep(x, y):
        return (x[1] + 2 * y[0] + 1) % 3 != 0

    F = Mat([[B[i, j] * int((i + 2 * j + 1) % 3 != 0) for j in range(m)] for i in range(m)])
    for x, y, u, v in product(R, repeat=4):
        a, b = cross(x, y, u, v), cross(x, v, u, y)
        assert prob(x, y) * prob(u, v) * prob(x, v) * prob(u, y) == a * b
        total += a
        if keep(x, v):
            parts += a
        if all(keep(i, j) for i, j in product([x, u], [y, v])):
            mask += a
    assert total == zz and mask <= parts
    assert parts == tr(F * (T ** (4 * (r + d) - d)))
    return dict(
        dim=m,
        r=r,
        d=d,
        cases=len(R) ** 4,
        purity=str(zz / (z * z)),
        retained=str(mask / zz),
        one_mark=str(parts / zz),
    )


def heat(L, t, k, b):
    assert 1 <= k < (L - 1) // 2

    def q(d, T):
        v = A(d) / (3 * T)
        return (-d * v.asinh() + 3 * T * ((1 + v * v).sqrt() - 1)).exp()

    V = (4 * L) ** 3
    W = 84 * b * b * V
    cost = 12 * t**2 * q(2 * k - 1, 2 * t) * W
    leak = 3 * t**2 * q(k - 1, t) * (12 * V * W).sqrt()
    row = dict(
        L=L,
        k=k,
        t=t,
        interior_error_root=upper(cost.sqrt(), 32),
        omitted_generator_norm=upper(leak, 32),
    )
    if b == A("0.75"):
        aut = 6 * b * V * (A(-24 * t) / 1000).exp()
        norm = (aut + cost).sqrt() + leak
        assert norm < A(1) / 125
        row.update(
            autocorrelation_upper=upper(aut, 28),
            residual_norm_upper=upper(norm, 24),
            residual_cost_upper=upper(norm**2, 30),
        )
    else:
        assert leak < A(1) / 125
        goal = (A(1) / 125 - leak) ** 2 - cost
        assert goal > 0
        row.update(
            required_autocorrelation_at_most=lower(goal, 28),
            relative_to_initial_upper_bound=lower(goal / (6 * b * V), 35),
        )
    return row


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, default=192)
    p.add_argument("--output", type=Path, default=PATH)
    args = p.parse_args()
    if not __debug__ or args.bits < 192:
        raise RuntimeError("Use assertions and precision at least 192")
    ctx.prec = args.bits
    z = A(-11).exp()
    pur = (1 + z * z) / (1 + z) ** 2
    assert A(11).exp() < 60000
    assert (1 - A(1) / 125000) ** 4 > (1 + A(1) / 60000**2) / (1 + A(1) / 60000) ** 2 > pur
    assert (A(7) / 40).cos() ** 4 > A(94) / 100
    boxes = [
        heat(L, t, k, A("0.75"))
        for L, t, k in [
            (1751, 2100, 865),
            (2049, 2300, 1023),
            (8193, 2500, 1320),
            (262145, 3500, 1320),
        ]
    ]
    targets = [heat(L, t, k, A("2.30")) for L, t, k in [(8193, 30000, 4095), (16385, 110000, 8191)]]
    lattice = sum(geometry(L) for L in range(5, 102, 2))
    K = [[4, 1], [1, 3]]
    U = [[5, 1, 2], [1, 4, 1], [2, 1, 5]]
    R = [ring(K, S, L) for S in ([[2, 1], [1, 3]], [[1, 1], [1, 1]]) for L in [3, 5, 7]]
    R += [ring(U, [[4, 1, 1], [1, 5, 2], [1, 2, 3]], L) for L in [3, 5]]
    J = [joining(T, d, r) for T in [K, U] for d, r in [(1, 2), (3, 4), (5, 2), (8, 5)]]
    out = dict(
        widths=lattice,
        one_box_purity_upper=upper(pur),
        cos_fourth_lower=lower((A(1) / 250).cos() ** 4),
        controlled_b_075=boxes,
        conditional_targets_b_230=targets,
        enumerated_rings=R,
        four_intervals=J,
    )
    args.output.write_text(json.dumps(out, indent=2) + "\n")
    print(args.bits, lattice, sum(x["states"] for x in R), sum(x["cases"] for x in J))
    print(boxes[0], targets[0])


if __name__ == "__main__":
    main()
