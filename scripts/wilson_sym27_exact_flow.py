#!/usr/bin/env python3
"""Finite arithmetic controls for the exact marked-flow notes.

All comparisons use exact integers or rational arithmetic. These examples
test identities and indexing. They are not tests of the Wilson hypotheses.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product, permutations
import json
import math
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]


def ring_controls():
    rng = Random(77233)
    count = closed = summed = 0
    for n in range(8, 59):
        ell = n // 4
        on = (1 << n) - 1
        # A different arbitrary set function at each circumference.
        table = {0: 0}
        def f(bits):
            if bits not in table:
                table[bits] = rng.randrange(-10**8, 10**8)
            return table[bits]
        def arc(p, w):
            if w < 1:
                return 0
            x = ((1 << w) - 1) << (p % n)
            return (x & on) | (x >> n)
        def g(p, w):
            return f(arc(p, w))
        def inc(p, w):
            return g(p, w)-g(p+1, w-1)-g(p, w-1)+g(p+1, w-2)
        incs = [[inc(p,w) for w in range(n)] for p in range(n)]
        short = sum(sum(row[1:ell+1]) for row in incs)
        closure = f(on) - short
        # Remove guards, restore the two mixed differences and long arcs.
        def long_part(p, w):
            return sum(incs[(p+s) % n][k]
                       for k in range(ell+1,w+1) for s in range(w-k+1))
        for p in (0, n//2, n-2):
            inside = arc(p,ell)
            window = arc(p-ell,3*ell)
            guards = window ^ inside
            delta1 = f(on)-f(on ^ inside)-f(window)+f(guards)
            delta2 = f(guards)-g(p-ell,ell)-g(p+ell,ell)
            restored = (delta1-delta2+long_part(p+ell,n-ell)
                        +long_part(p-ell,3*ell))
            assert restored == closure
            closed += 1
        for W in (1, 2, 3, 5):
            total = 0
            for p in range(n):
                for t in range(1, ell+2*(W-1)+1):
                    z = sum(incs[(p+i) % n][t-i-j]
                            for i in range(W) for j in range(W)
                            if 1 <= t-i-j <= ell)
                    if t <= ell:
                        assert z == (g(p,t)-g(p+W,t-W)
                                     -g(p,t-W)+g(p+W,t-2*W))
                        count += 1
                    total += z
            assert total == W**2 * short
            summed += 1
    return dict(window_telescopes=count, pack_totals=summed, ring_closures=closed)


def joint_density_controls():
    # Full, correlated binary law on a small periodic row.
    n = 8
    states = list(product((0,1), repeat=n))
    def w(x):
        return math.prod(1+2*x[i]+3*x[i-1]+(i+2)*x[i]*x[i-2] for i in range(n))
    weights = [w(x) for x in states]
    S = [(0,1),(4,5)]
    pins = sum(S, ())
    R = 1
    def ball(j,i):
        return {k % n for k in range(i-j,i+j+1)}
    domains = [set.union(*(ball(R,i) for i in component)) for component in S]
    def margin(active, values):
        return sum(a for x,a in zip(states,weights)
                   if all(not u or i in active for i,u in enumerate(x))
                   and all(x[i] == y for i,y in values.items()))
    full = set(range(n))
    cases = 0
    deviations = []
    for values in product((0,1), repeat=len(pins)):
        y = dict(zip(pins,values))
        joint = Q(margin(full,y),sum(weights))
        sep = math.prod(Q(margin(dom,{i:y[i] for i in comp}),margin(dom,{}))
                        for comp,dom in zip(S,domains))
        ratio = joint/sep
        deviations.append(abs(ratio-1))
        saved = {}
        for order in permutations(pins):
            total = Q(1)
            prior = set()
            for v in order:
                key = (v,frozenset(prior))
                if key not in saved:
                    a = next(k for k in range(len(S)) if v in S[k])
                    def conditional(region, cond):
                        before = {p:y[p] for p in cond & region}
                        after = dict(before)
                        after[v] = y[v]
                        return Q(margin(region,after),margin(region,before))
                    def factor(j):
                        region = ball(j,v)
                        return (conditional(region,prior)
                                / conditional(region & domains[a],prior & set(S[a])))
                    previous = factor(R)
                    assert previous == 1
                    cost = Q(1)
                    for j in range(R+1,n//2+1):
                        nxt = factor(j)
                        cost *= nxt/previous
                        previous = nxt
                    saved[key] = cost
                total *= saved[key]
                prior.add(v)
            assert total == ratio
            cases += 1
    assert max(deviations) > 0
    return dict(ordered_factorizations=cases,
                largest_deviation_from_product=float(max(deviations)))


def gas_controls():
    # Exhaustive pinning, release and activation control in a hand-sized gas.
    n = 6
    patterns = list(product((0,1), repeat=n))
    all_sites = frozenset(range(n))
    supports = [frozenset(s) for s in [(0,), (1,2), (4,), (5,0), (3,4), (3,)]]
    active = [frozenset(i for i,b in enumerate(bits) if b) for bits in patterns]
    def incompatible(c,d):
        return any((u-v)%n in (0,1,n-1) for u in supports[c] for v in supports[d])
    choices = []
    for entries in active:
        if any(incompatible(c,d) for c in entries for d in entries if c < d):
            continue
        for labels in product((0,1),repeat=len(entries)):
            pins = {i:l for c,l in zip(sorted(entries),labels) for i in supports[c]}
            mass = math.prod((Q(2+c+l,31+c) for c,l in zip(sorted(entries),labels)),
                             start=Q(1))
            choices.append((entries,pins,mass))
    def law(X):
        state = {}
        for entries,pins,mass in choices:
            if not pins.keys() <= X:
                continue
            normalizer = 0
            tilted = Q(0)
            for v in patterns:
                if any(v[i] != pins.get(i,0) for i in (all_sites-X) | pins.keys()):
                    continue
                z = math.prod(2+v[i]+2*v[i-1]+i*v[i]*v[i-2] for i in all_sites)
                normalizer += z
                # In addition to pinning, the tilt reads the entry record.
                dz = math.prod(Q(43+v[i]+2*(i in pins)+v[i]*v[(i+2)%n],43)
                               for i in X if (i+2)%n in X)
                tilted += z*dz
            state[(entries,tuple(sorted(pins.items())))] = mass,tilted/normalizer
        return state
    laws = {X:law(X) for X in active}
    def sums(state):
        return sum(p for p,_ in state.values()),sum(p*a for p,a in state.values())
    checks = 0
    for X in active:
        P = laws[X]
        n0,z = sums(P)
        for x in all_sites-X:
            P1 = laws[X|{x}]
            n1,z1 = sums(P1)
            expectation = sum((p*a/z)*(P1[key][1]/a) for key,(p,a) in P.items())
            restricted = {key:value for key,value in P1.items()
                          if all(x not in supports[c] for c in key[0])}
            ne,ze = sums(restricted)
            assert ne == n0
            left = (z1/n1)/(z/n0)
            right = expectation/(ze/z1)*(ne/n1)
            assert isinstance(left,Q) and isinstance(right,Q) and left == right
            checks += 1
    return dict(admissible_record_choices=len(choices), activation_identities=checks)


def flags():
    rng = Random(590511)
    count = 0
    for n in range(1,10):
        rates = [Q(rng.randrange(20),20) for _ in range(n)]
        tests = [set(i for i in range(n) if not rng.randrange(3)) for _ in range(11)]
        hit = [sum(i in A for A in tests) for i in range(n)]
        mean = second = Q(0)
        for bits in product((0,1),repeat=n):
            prob = math.prod(p if bit else 1-p for p,bit in zip(rates,bits))
            N = sum(all(not bits[i] for i in A) for A in tests)
            mean += N*prob
            second += N**2*prob
            count += 1
        def clear(A):
            return math.prod(1-rates[i] for i in A)
        var = sum(clear(A|B)-clear(A)*clear(B) for A in tests for B in tests)
        assert var == second - mean**2 <= sum(p*k*k for p,k in zip(rates,hit))
    return dict(bernoulli_patterns=count)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--save",action="store_true")
    args = parser.parse_args()
    result = dict(rings=ring_controls(),joint_density=joint_density_controls(),
                  gas=gas_controls(),surviving_windows=flags())
    out = json.dumps(result,indent=2,sort_keys=True)+"\n"
    print(out,end="")
    if args.save:
        (ROOT/"data"/"wilson_sym27_exact_flow.json").write_text(out)

