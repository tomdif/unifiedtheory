"""Finite checks for the conditional replica exponential estimate."""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import prod
import os
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def row(beta, a, d, v, r, c, dc, vc, rc, tail, theta, u=None, uc=None):
    beta, a, d, v, r, c, dc, vc, rc, tail, theta = map(
        Q, (beta, a, d, v, r, c, dc, vc, rc, tail, theta))
    def check(p, height, diag, radius, straight):
        assert diag-p-height >= Q(".002")
        if straight is None:
            assert radius-p-diag >= Q(".002")
        else:
            assert Q(straight)-2*p-diag >= Q(".002")
            assert radius-p-Q(straight) >= Q(".002")
    check(a, a+d, v, r, u)
    check(c, r+c+dc, vc, rc, uc)
    assert 2*beta < a < tail and tail*Q("1.02") < c < dc
    motion = Q("0.5")+r-Q("1.5")*rc-3*c
    assert motion > theta
    losses = [d/2-2*beta, theta-2*beta, Q("1.5")-6*r-3*beta]
    assert min(losses) > 0
    assert 3*r < 2 and c/2 < 3*r/2
    return dict(t_exponent=str(beta), motion=str(motion),
                decay=str(min(losses)), filter_radius=str(a+d),
                layer_filter_radius=str(r+c+dc))


def residual(p, q, K):
    return sum(max(x-K*y, 0) for x, y in zip(p, q))


def tensor():
    count = 0
    for seed in range(1, 8):
        px = [seed+3, 2*seed+5, 2]
        qx = [seed, 2*seed+3, 5]
        p = [Q(x, sum(px)) for x in px]
        q = [Q(x, sum(qx)) for x in qx]
        K = Q(4, 3)
        d = residual(p, q, K)
        assert 0 < d < 1
        for n in range(1, 5):
            x = list(map(prod, product(p, repeat=n)))
            y = list(map(prod, product(q, repeat=n)))
            assert residual(x, y, K**n) <= 1-(1-d)**n <= n*d
            count += 1
    return count


def overlap(rng):
    count = 0
    for n in (2, 3, 4, 6):
        for _ in range(8):
            mu = rng.uniform(.1, 1., n)
            mu /= mu.sum()
            X = rng.uniform(-2, 2, (n, 12))
            S = 4
            Z = X@X.T/S**.5
            E = lambda A: mu@A@mu
            vec = mu@X
            adj = vec@(X.T@(mu[:, None]*X))@vec/S
            cycle = [(i, (i+1) % 4) for i in range(4)]
            ids = np.array(list(product(range(n), repeat=4))).T
            weight = mu[ids].prod(axis=0)
            z4 = sum(Z[ids[i], ids[j]] for i, j in cycle)
            assert abs(weight@z4**2-(4*E(Z*Z)+8*adj+4*E(Z)**2)) < 1.e-10
            v = mu**.5
            P = np.outer(v, v)
            R = np.eye(n)-P
            for t in (-.32, 0., .02, .19, .57):
                M = E(np.exp(t*Z))
                K = P*np.exp(t*Z)/M
                eta = weight@np.exp(t*z4)/M**4 - 1.
                err = 2*np.sum((R@K@v)**2)+np.trace(np.linalg.matrix_power(R@K@R, 4))
                assert abs(np.trace(np.linalg.matrix_power(K, 4))-1.-eta) < 1.e-10
                assert -1.e-10 <= err <= eta+1.e-10
                count += 1
    return count


def folded(rng):
    """Count every alias exactly once and check the two-strip bridge inequality."""
    cases = links = 0
    for N in (8, 10, 12):
        B = rng.integers(-4, 5, size=(2*N,)*3)
        for r in (1, 2, 3):
            graph = np.array([min(j % N, N-j % N) <= r for j in range(2*N)])
            d = int(graph.sum())**3
            assert d == 8*(2*r+1)**3
            shifts = list(product(np.flatnonzero(graph), repeat=3))
            actual = sum(int(np.sum(B*np.roll(B, u, axis=(0, 1, 2)))) for u in shifts)
            expect = 0
            for e in product((0, N), repeat=3):
                C = np.roll(B, e, axis=(0, 1, 2))
                for j in range(3):
                    C = sum(np.roll(C, k, axis=j) for k in range(-r, r+1))
                expect += int(np.sum(B*C))
            assert expect == actual
            links += d
        n, a = 3, N//2
        for _ in range(12):
            M = rng.uniform(.1, 1., (n, n))
            T = M@M.T
            T /= np.linalg.eigvalsh(T)[-1]
            A = np.linalg.matrix_power(T, a)
            J = rng.uniform(size=(n, n, n, n))*np.einsum("ij,kl->ijkl", A, A)
            G = np.einsum("jk,li->ijkl", A, A)
            score = np.sum(J*G)
            cost = np.sum(J*np.einsum("ij,kl->ijkl", A, A))
            assert score**2 <= np.trace(A@A)**2*cost+1.e-10
            cases += 1
    return dict(checked_offsets=links, bridge_tests=cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rows = [
        row("0.0125", ".026", ".052", ".107", ".190", ".028", ".031", ".280", ".370",
            ".027", ".040", ".161", ".339"),
        row("0.019", ".03825", ".0775", ".15625", ".197", ".0394", ".040", ".318",
            ".3595", ".0385", ".039"),
    ]
    rng = np.random.default_rng(41419)
    print(json.dumps(dict(exponents=rows, product_inequalities=tensor(),
                          cycle_checks=overlap(rng), folded=folded(rng),
                          scope="finite algebra and model tests only"),
                     sort_keys=True, indent=2), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ReplicaMoments",)
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
