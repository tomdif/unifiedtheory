#!/usr/bin/env python3
"""Finite strip, modular-sum and transcript checks for WILSON_EXPONENTIAL_TESTS.md."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from math import comb, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def popcount(x):
    return bin(x).count("1")


def cells(shape):
    """Incidence of the 24 faces of each four-cell, including periodic seams."""
    points = list(product(*(range(n) for n in shape)))
    bit = {v: 1 << j for j, v in enumerate(points)}
    incidence = Counter()
    for axes in combinations(range(4), 2):
        i, j = (d for d in range(4) if d not in axes)
        for v in points:
            def cell(h, k):
                u = list(v)
                u[i], u[j] = (v[i]-h) % shape[i], (v[j]-k) % shape[j]
                return bit[tuple(u)]

            four = sum(cell(h, k) for h, k in product(range(2), repeat=2))
            assert popcount(four) == 4
            incidence[four] += 1
            # The cells marking a static face from the strip starting here
            # mark exactly its opposite copy on the other strip boundary.
            for d, pair in ((i, cell(0, 0)+cell(0, 1)), (j, cell(0, 0)+cell(1, 0))):
                w = list(v)
                w[d] = (v[d]+1) % shape[d]
                direct = sum(bit[x] for x in (
                    tuple((y-int(r == d)) % shape[r] for r, y in enumerate(w)),
                    tuple((y-int(r in (i, j))) % shape[r] for r, y in enumerate(w))))
                assert pair == direct and popcount(pair) == 2
    assert sum(incidence.values()) == 6*len(points)
    return points, bit, incidence


def repetitions(shape, exhaustive):
    points, bit, incidence = cells(shape)
    volume = len(points)
    full = (1 << volume)-1
    stride = [prod(shape[d+1:]) for d in range(4)]
    masks = [[sum(bit[x] for x in points if x[d] == h) for h in range(n)]
             for d, n in enumerate(shape)]
    if exhaustive:
        patterns = range(full+1)
        orders = [tuple(range(4))]
    else:
        patterns = [0, full, 1, 1 << (volume-1), full ^ 1]
        for a, b in ((2, 1), (5, 2), (7, 6), (19, 3)):
            patterns.append(sum(bit[x] for x in points
                                if sum((i+1)*c*c for i, c in enumerate(x)) % a < b))
        assert len(set(patterns)) == len(patterns)
        orders = list(permutations(range(4)))

    @lru_cache(None)
    def inspect(y):
        weighted = 0
        for four, number in incidence.items():
            k = popcount((four & y))
            # Units of b/8. A crossing face receives up to four marks.
            # Each static half receives up to two, by the paired masks above.
            assert 4 <= 8-k <= 8
            assert 4-min(k, 2) >= 2
            weighted += k*number
        assert weighted == 24*popcount(y)

    @lru_cache(None)
    def repeat(y, order):
        inspect(y)
        if not order:
            assert y in (0, full)
            return int(y == full)
        d, remaining = order[0], order[1:]
        branches = 0
        for h, mask in enumerate(masks[d]):
            strip = (y & mask) >> (stride[d]*h)
            extended = sum(strip << (stride[d]*j) for j in range(shape[d]))
            assert popcount(extended) == shape[d]*popcount((y & mask))
            branches += repeat(extended, remaining)
        # Once the earlier axes are repeated, each surviving terminal choice
        # is repeated once for each position on those earlier axes.
        assert branches*volume == popcount(y)*prod(shape[i] for i in order)
        return branches

    for order in orders:
        for y in patterns:
            # Every path of the four successive Holder averages has weight 1/V.
            assert repeat(y, order) == popcount(y)
    return dict(shape=shape, input_patterns=len(patterns), orders=len(orders),
                full_weight_checks=len(orders)*len(patterns),
                intermediate_patterns=inspect.cache_info().currsize)


def strip_matrices():
    # Positive 2-by-2 kernels D K D with static weights on both sides.
    # Integer powers make trace Holder comparisons exact.
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h

    def trace_product(values):
        a = (1, 0, 0, 1)
        for v in values:
            a = mul(a, v)
        return a[0]+a[3]

    strips = []
    for k, h in product(range(5), range(3)):
        crossing, static = 2**(8-k), 2**(4-h)
        strips.append((static**2*crossing, static, static, crossing))
    assert any(mul(x, y) != mul(y, x) for x, y in product(strips, repeat=2))
    count = 0
    for n in (2, 3, 4):
        single = {x: trace_product([x]*n) for x in strips}
        for word in product(strips, repeat=n):
            assert trace_product(word)**n <= prod(single[x] for x in word)
            count += 1
    return count


def residues():
    checks = small = 0
    for j in [*range(41), 64, 128, 256, 512, 1024]:
        choose = [comb(j, k) for k in range(j+1)]
        for q in [*range(2, 34), 43, 64, 97, 128]:
            counts = [sum(choose[r::q]) for r in range(q)]
            assert sum(counts) == (1 << j)
            # exp(-2*j*l^2/q^2) >= (1-l^2/q^2)^(2*j).
            # Verify even this smaller rational bound, avoiding underflow.
            den = (q*q)**(2*j)
            cap = 2*sum((q*q-l*l)**(2*j) for l in range(1, q//2+1))
            for n in counts:
                assert abs(q*n-(1 << j))*den <= cap*(1 << j)
                checks += 1
                small += int(j >= 4*q*q)
    assert small > 0
    return dict(residues_checked=checks, residues_at_j_ge_4q_squared=small)


def transcript(h):
    """Variable stopping times, dependent queries and a rare bad record."""
    def answer(x, step, history):
        # An unused pivot plus a quadratic depending on the previous answers.
        return ((x >> step) ^ ((x >> h) & (x >> (h+1))) ^
                (history & (x >> (h+1)))) & 1

    def run(x):
        history = 1
        for step in range(h):
            history = 2*history+answer(x, step, history)
            if history % 5 == 0:
                break
        return history

    tally = Counter(run(x) for x in range(1 << (h+2)))
    pi = {z: Q(1, 1 << (z.bit_length()-1)) for z in tally}
    assert sum(pi.values()) == 1
    assert all(tally[z] == (1 << (h+2))*pi[z] for z in pi)
    assert len(set(pi.values())) >= 2

    # Conditional inputs are mixtures of completely fair bits and one atom.
    # On the rare bad record the atom is the entire distribution.
    delta = Q(1, 1 << (2*h+8))
    weights = [(1-delta)*Q(i, 6) for i in (1, 2, 3)]+[delta]
    prob = []
    for i, x in enumerate((0, (1 << h)+3, (1 << (h+2))-1, 6)):
        p = delta*(i+1) if i < 3 else Q(1)
        law = {z: (1-p)*pi[z]+p*(z == run(x)) for z in pi}
        prob.append(law)
        for z in pi:
            # Under the uniform input every nonempty path sum is balanced
            # by its latest pivot. Verify the conditional Walsh expansion.
            node, mismatch = 1, 0
            for t, b in enumerate(bin(z)[3:]):
                mismatch |= (int(b) ^ answer(x, t, node)) << t
                node = node*2+int(b)
            signed = sum((-1)**popcount(mask & mismatch)
                         for mask in range(1, 1 << (z.bit_length()-1)))
            assert pi[z]*(1+p*signed) == law[z]
            assert abs(law[z]-pi[z]) <= p
            if i < 3:
                assert abs(law[z]/pi[z]-1) <= (1 << h)*p < Q(1, 32)

    marginal = {z: sum(w*r[z] for w, r in zip(weights, prob)) for z in pi}
    eps = max(sum(w*abs(r[z]-pi[z]) for w, r in zip(weights, prob)) for z in pi)
    assert all(marginal[z] >= pi[z]/2 for z in pi)
    assert eps <= 4*delta and 4*(1 << (2*h))*eps <= Q(1, 16)
    tests = [{z: Q(z == target) for z in pi} for target in pi]
    tests.append({z: Q((z*z+3*z) % 11, 7) for z in pi})
    for test in tests:
        mean = sum(marginal[z]*test[z] for z in pi)
        centered = {z: t-mean for z, t in test.items()}
        var = sum(marginal[z]*centered[z]**2 for z in pi)
        sup = max(map(abs, centered.values()))
        assert var > 0 and sup*sup <= 2*(1 << h)*var
        conditional = [sum(r[z]*centered[z] for z in pi) for r in prob]
        # Coarsen the frozen record by grouping its even and odd values.
        l1 = l2 = Q(0)
        for side in (0, 1):
            mass = sum(weights[side::2])
            moment = sum(w*v for w, v in zip(weights[side::2], conditional[side::2]))
            l1 += abs(moment)
            l2 += moment*moment/mass
        assert l2 <= sup*l1 <= 4*(1 << (2*h))*eps*var
    return len(pi), len(tests)


def modular_means():
    cases = 0
    for q in range(2, 10):
        j = 4*q*q
        counts = [sum(comb(j, k) for k in range(r, j+1, q)) for r in range(q)]
        law = [Q(c, 1 << j) for c in counts]
        eps = max(abs(q*p-1) for p in law)
        bad = Q(1, 64*q*q)
        weights = [(1-bad)/3, 2*(1-bad)/3, bad]
        rows = [law, law[1:]+law[:1], [Q(int(i == 0)) for i in range(q)]]
        marginal = [sum(w*r[z] for w, r in zip(weights, rows)) for z in range(q)]
        assert min(marginal) >= Q(1, 2*q)
        for z in range(q):
            # Indicator of each residue. Use unnormalized means on both sides.
            var = marginal[z]*(1-marginal[z])
            l2 = sum(w*(r[z]-marginal[z])**2 for w, r in zip(weights, rows))
            proxy = sum(w*(r[z]-Q(1, q))**2 for w, r in zip(weights, rows))
            assert l2 <= proxy <= (2*eps**2+8*q*bad)*var < var/8
            cases += 1
    return cases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    trees = [transcript(h) for h in range(3, 8)]
    data = dict(scope="Finite incidence, trace and probability identities only.",
                marked_cells=[repetitions((2, 2, 2, 2), True),
                              repetitions((2, 3, 4, 5), False)],
                trace_comparisons=strip_matrices(), binomial=residues(),
                transcripts=dict(trees=len(trees), leaves=sum(a for a, _ in trees),
                                 normalized_tests=sum(b for _, b in trees)),
                modular_mean_tests=modular_means())
    result = json.dumps(data, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_exponential_tests.json").write_text(result)
    print(result, end="")
