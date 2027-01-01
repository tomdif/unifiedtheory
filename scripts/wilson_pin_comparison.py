#!/usr/bin/env python3
"""Finite checks for WILSON_PIN_COMPARISON.md. No Wilson sampling."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use Python without -O to enable all certificate checks.")


def walk(point, moves, side):
    """Represent each traversal by its unoriented bond and sign."""
    result = []
    point = list(point)
    for axis, sign in moves:
        start = tuple(point)
        point[axis] = (point[axis] + sign) % side
        result.append(((start if sign == 1 else tuple(point), axis), sign))
    return tuple(result), tuple(point)


def families(axis):
    transverse = [j for j in range(3) if j != axis]
    for signs in product((-1, 0, 1), repeat=2):
        off = tuple((j, s) for j, s in zip(transverse, signs) if s)
        orders = list(permutations(off))
        choices = [left + ((axis, 1),) * 2 + tuple((j, -s) for j, s in right)
                   for left, right in product(orders, repeat=2)]
        yield 4 >> len(off), choices  # probability in sixteenths


def columns(side):
    """Worst connector order separately for each child and parent."""
    counts, longitudinal = Counter(), Counter()
    cases = 0
    for start in product(range(0, side, 2), repeat=3):
        for axis in range(3):
            total = 0
            for weight, choices in families(axis):
                total += weight
                envelope = Counter()
                for moves in choices:
                    steps, end = walk(start, moves, side)
                    expected = tuple((x + 2 * (j == axis)) % side
                                     for j, x in enumerate(start))
                    assert end == expected
                    visits = Counter(edge for edge, sign in steps)
                    assert len(visits) == len(moves)
                    envelope |= visits
                    cases += 1
                for edge, mult in envelope.items():
                    counts[edge] += weight * mult
                    if edge[1] == axis:
                        longitudinal[edge] += weight * mult
            assert total == 16
    assert len(counts) == len(longitudinal) == 3 * side**3
    assert set(longitudinal.values()) == {4}
    assert max(counts.values()) <= 20
    return dict(side=side, paths=cases, child_bonds=len(counts),
                longitudinal="1/4", max_column=str(Q(max(counts.values()), 16)))


def repeated():
    # First coarse walk goes straight. Both child expansions use offset +y.
    # The shared connector is traversed first backward and then forward.
    connector = ((1, 1), (0, 1), (0, 1), (1, -1))
    assert any(connector in choices for weight, choices in families(0))
    steps, end = walk((0, 0, 0), connector + connector, 8)
    assert end == (4, 0, 0)
    assert steps[3][0] == steps[4][0] and steps[3][1] == -steps[4][1]
    counts = Counter(edge for edge, sign in steps)
    assert sorted(counts.values()) == [1] * 6 + [2]
    # Check d^2 <= (d + |x_S|^2) A and the weighted score Cauchy step.
    for p in range(1, 20):
        radii2 = [Q((i + p)**2, p) for i in range(len(counts))]
        a = sum(k / (1 + r) for k, r in zip(counts.values(), radii2))
        assert a * (len(counts) + sum(radii2)) >= len(counts)**2
        for i in range(len(counts)):
            weights = [Q(1, 4), Q(1, 2), Q(1, 4)]
            visits = [list(counts.values())[(i + j) % len(counts)] for j in range(3)]
            t = [Q(p + j, i + 1) for j in range(3)]
            wt = [q * k for q, k in zip(weights, visits)]
            assert sum(w * x for w, x in zip(wt, t))**2 <= (
                sum(wt) * sum(w * x*x for w, x in zip(wt, t)))
    return dict(side=8, length=len(steps), distinct=len(counts),
                max_multiplicity=max(counts.values()), radius_tests=19)


def finite_example():
    # Rational bounds using 2 < e < 3, exp(x) <= 1/(1-x) for 0<=x<1.
    k, n, b, pin = 26, 2**31, 4, 32
    length, u = 2**k, 2**(k//2)
    N, C0 = 3*n**3, 3*9**3
    m, v = N // length**3, Q(1, 4*b)
    rho = Q(5, 4)**k
    assert 512 <= u and u**2 == length and n % length == 0
    assert Q(18) + Q(1, 8) <= Q(512, 16)  # last step in (5)
    assert 2 * u**3 >= 32 * (u // 4 + 1)  # slack in the block event tail
    d0 = Q(2*m*pin, 2**(u//4))
    eta = 8*3*pin**2*rho*m / (2**(u//2))
    D = 256*3*C0*pin**2*rho*v**2 / u**3
    tiny = Q(1, 2**1000)
    assert d0 < tiny and eta < tiny and D < Q(41, 10000)
    # The argument of the inner exponential is >= 2048, and
    # exp(-a/v)/v is increasing on (0,v_max] for v_max <= a.
    a = Q(u**3, 32*C0)
    assert a / v >= 2048
    K = 100*(1+pin)**2
    z = Q(m*K, 2**2048)
    eps_over_v = z / (1-z) / v
    assert eps_over_v < tiny
    # Bound alpha^2/v directly, to account for all v tending to zero.
    alpha2_over_v = eps_over_v / (1 - v*eps_over_v)
    alpha = Q(1, 2**100)
    assert alpha2_over_v*v < alpha**2
    assert 4*N*alpha2_over_v < Q(1, 1000)**2
    assert D + 2*eta*v < (Q(1, 15)-Q(1, 1000))**2
    assert D < Q(1, 4) and eta*v < Q(1, 4)
    beta = Q(1, 15)
    R = ((1+beta)/(1-alpha))**2 / (1-2*d0)
    assert R < Q(114, 100)
    return dict(b=b, L=length, n=n, kappa=pin, m=m, v_max=str(v), D_upper=str(D),
                eta_d0_epsilon_over_v_upper="2^-1000", alpha_upper="2^-100",
                beta_upper=str(beta), ratio_upper="1.14")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = dict(scope="Exact finite geometry and arithmetic checks only.",
                one_step=[columns(side) for side in (4, 6, 8, 12)],
                repeated_walk=repeated(), uniform_example=finite_example())
    result = json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_pin_comparison.json").write_text(result)
    print(result, end="")


if __name__ == "__main__":
    main()
