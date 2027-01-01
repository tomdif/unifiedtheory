"""Exact finite examples for PHYSICS_CORRESPONDENCE and WILSON_SPARSE_DELAY_RIGIDITY."""
import argparse
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Checks require assertions.")
OUT = Path(__file__).resolve().parents[1]/"data/physics_correspondence.json"


def primes_example():
    # eta(4z)^2 eta(8z)^2 = q times two ordinary Euler products, squared.
    f = [0]*1000
    f[1] = 1
    for m in (4, 8):
        for k in range(m, 1000, m):
            for _ in range(2):
                for j in range(999, k-1, -1):
                    f[j] -= f[j-k]
    rows = []
    for p in range(3, 1000, 2):
        if any(p % a == 0 for a in range(2, int(p**.5)+1)):
            continue
        squares = [0]*p
        for y in range(p):
            squares[y*y % p] += 1
        sizes = [1+sum(squares[(x**3 + c*x) % p] for x in range(p)) for c in (-1, 4)]
        assert sizes[0] == sizes[1] == p+1-f[p]
        for x in range(1, p):
            z = (x-pow(x, -1, p)) % p
            assert squares[(x**3-x) % p] == squares[z]
        rows.append([p, *sizes, f[p]])
    assert len(rows) == 167
    return {"columns": ["p", "projective_count_minus_x", "projective_count_plus_4x", "a_p"],
            "matches": len(rows), "rows": rows}


def cuts_example():
    def charge(weights, group):
        return sum(w for cut, w in weights if len({cut[i] for i in group}) > 1)

    for k in range(33):
        t = Q(k, 32)
        splits = []
        for i in range(4):
            splits.append((tuple(int(i == j) for j in range(4))+(0,), t))
        for pattern, price in [((0, 0, 1, 1), 3-t), ((0, 1, 1, 0), 2-t),
                               ((0, 1, 0, 1), 1-t)]:
            for o in (0, 1):
                splits.append((pattern+(o,), price/2))
        assert [charge(splits, g) for g in combinations(range(4), 2)] == [3, 5, 4, 4, 5, 3]
        assert all(charge(splits, g) == 6 for g in combinations(range(4), 3))
        w = charge(splits, range(4))
        assert w == 6+t
        radii = [charge(splits, (i, 4)) for i in range(4)]
        assert len(set(radii)) == 1 and 2*(7-w) == sum(radii)-10
    # Every nontrivial cut of cyclically ordered vertices, up to complement.
    accepted = rejected = 0
    for n in range(4, 11):
        for bits in product((0, 1), repeat=n-1):
            a = (0,)+bits
            if not any(a):
                continue
            alternating = any(a[i] != a[j] and a[i] == a[k] and a[j] == a[l]
                              for i, j, k, l in combinations(range(n), 4))
            transitions = {j for j in range(n) if a[j] != a[(j+1) % n]}
            assert alternating == (len(transitions) > 2)
            if alternating:
                rejected += 1
                continue
            accepted += 1
            for i, j in combinations(range(n), 2):
                def d(k, l):
                    return int(a[k % n] != a[l % n])
                weight_twice = d(i, j)+d(i+1, j+1)-d(i, j+1)-d(i+1, j)
                assert weight_twice == 2*int(transitions == {i, j})
    return {"exact_rectangle_models": 33, "contiguous_polygon_splits": accepted,
            "alternating_polygon_splits": rejected}


def solve(a, b):
    n = len(b)
    m = [list(map(Q, row))+[Q(y)] for row, y in zip(a, b)]
    for k in range(n):
        i = next(i for i in range(k, n) if m[i][k])
        m[i], m[k] = m[k], m[i]
        m[k] = [x/m[k][k] for x in m[k]]
        for i in range(n):
            if i != k:
                m[i] = [x-m[i][k]*y for x, y in zip(m[i], m[k])]
    return [row[-1] for row in m]


def sparse_test():
    count = 0
    q = Q(1, 2)
    for r in range(1, 6):
        for delays in [list(range(2*r+1)), [7+3*j for j in range(2*r+1)],
                       [2+j*j for j in range(2*r+1)]]:
            roots = [q+Q(i, 2*r) for i in range(1, r)]

            def row(x, derivative=False):
                return [x**j if not derivative else j*x**(j-1) for j in delays]
            rows = [row(q), row(Q(1))]
            for x in roots:
                rows += [row(x), row(x, True)]
            coeff = solve([v[:-1] for v in rows], [v[-1] for v in rows])+[Q(-1)]

            def apply(v):
                return sum(a*b for a, b in zip(coeff, v))
            assert all(apply(v) == 0 for v in rows)
            for k in range(1, 101):
                z = Q(k, 100)
                value = apply(row(z))
                if z in roots+[q, Q(1)]:
                    assert value == 0
                else:
                    assert (z-q)*value > 0
                count += 1
    # A single atom passes the two-direction test. Two distinct ones do not.
    def hankel(nodes):
        # At times -1 and j+1 use the event U <= 1/2+sum(spins)/4.
        # U is private at each time. Independent symmetric two-state chains
        # have one-step nonconstant eigenvalues listed in nodes.
        states = list(product((-1, 1), repeat=len(nodes)))
        def prob(state):
            return Q(1, 2)+Q(sum(state), 4)
        p = []
        for j in range(5):
            total = Q(0)
            for left, right in product(states, repeat=2):
                kernel = Q(1)
                for x, u, v in zip(nodes, left, right):
                    kernel *= (1+u*v*x**(j+2))/2
                total += prob(left)*prob(right)*kernel/len(states)
            assert total == Q(1, 4)+sum(x**(j+2) for x in nodes)/16
            p.append(total)
        d = [x-y for x, y in zip(p, p[1:])]
        h = [y-q*x for x, y in zip(d, d[1:])]
        assert h[0] > 0
        return h[0]*h[2]-h[1]**2
    a, b = Q(3, 4), Q(4, 5)
    single, double = hankel([a]), hankel([a, b])
    assert single == 0 and double > 0
    return {"sparse_polynomial_grid_checks": count, "single_atom_determinant": str(single),
            "two_atom_determinant": str(double)}


def two_delays():
    # Different tests in a non-orthogonal basis on a three-state space.
    b = [[1, 2, 0], [1, 1, 2], [2, 1, 1]]
    eig = [Q(1), Q(3, 5), Q(1, 4)]

    def gram(n):
        return [[sum(b[k][i]*b[k][j]*eig[k]**n for k in range(3))
                 for j in range(3)] for i in range(3)]
    for s, t in [(0, 1), (5, 11), (17, 41), (100, 137)]:
        g, h = gram(s), gram(t)
        # Every eigenvector of the recovered map has the required eigenvalue.
        for k in range(3):
            v = solve(b, [int(i == k) for i in range(3)])
            col = [sum(x*y for x, y in zip(row, v)) for row in h]
            assert solve(g, col) == [eig[k]**(t-s)*x for x in v]
    return 4


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = {"arithmetic": primes_example(), "cuts": cuts_example(), "moments": sparse_test(),
              "two_delay_recoveries": two_delays(),
              "scope": "Exact finite examples only. No continuum gap or spacetime duality certified."}
    record = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    if OUT.read_text() != record:
        raise SystemExit("Replay differs from stored record")
    print(json.dumps({**result, "arithmetic": result["arithmetic"]["matches"]}, indent=2))


if __name__ == "__main__":
    main()
