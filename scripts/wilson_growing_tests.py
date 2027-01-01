"""Deterministic finite checks for WILSON_GROWING_TESTS.md.

These check geometry, rank and conditional-bit algebra. The large-volume
probability estimates and the local Gaussian limit are analytical inputs.
"""
import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled.")


def popcount(x):
    return bin(x).count("1")


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def subsets(mask):
    part = mask
    while True:
        yield part
        if not part:
            break
        part = (part - 1) & mask


def shifted(x, axis, n):
    return x[:axis] + ((x[axis] + 1) % n,) + x[axis + 1:]


def private_edges():
    """All pairs up to translation, including overlap and the periodic seam."""
    n = 9
    origin = (0,) * 4
    boundaries = {}
    incident = defaultdict(set)
    for x in product(range(n), repeat=4):
        for i, j in combinations(range(4), 2):
            face = (x, i, j)
            edges = ((x, i), (shifted(x, j, n), i),
                     (x, j), (shifted(x, i, n), j))
            boundaries[face] = edges
            for e in edges:
                incident[e].add(face)
    assert len(incident) == 4 * n**4
    assert all(len(star) == 6 for star in incident.values())
    pairs = choices = max_distance = 0
    for i, j in combinations(range(4), 2):
        f = (origin, i, j)
        for g, edges in boundaries.items():
            if f == g:
                continue
            pairs += 1
            for e in boundaries[f]:
                if e in edges:
                    continue
                # Check the stronger assertion for every permitted first edge.
                for h in edges:
                    if e[1] != h[1] and incident[e].isdisjoint(incident[h]):
                        choices += 1
                        break
                else:
                    raise AssertionError((f, g, e))
        # Any proposal conflicting with an edge of f belongs to one of these faces.
        for e in boundaries[f]:
            for square in incident[e]:
                for h in boundaries[square]:
                    for g in incident[h]:
                        distance = max(min(v, n-v) for v in g[0])
                        max_distance = max(max_distance, distance)
    assert pairs == 6 * (6 * n**4 - 1) and max_distance <= 3
    return dict(side=n, ordered_pairs=pairs, permitted_first_edges=choices,
                maximum_conflict_distance=max_distance)


def six_face_atoms():
    """Exact rational points for the two-outcome single-edge construction."""
    cases = 0
    margin = Fraction(1)
    for s in (4, 8, 16, 32, 256, 4096):
        b = s*s
        centers = [(b-1,) + tuple(sign*2*s*(j == i) for j in range(3))
                   for i in range(3) for sign in (1, -1)]
        unit = (b+1, 0, 0, 0)
        assert all(sum(a*a for a in v) == (b+1)**2 for v in centers)
        for target in range(6):
            masks = []
            for u in (unit, centers[target]):
                prices = [b * (1 - Fraction(sum(a*c for a, c in zip(u, v)),
                                            (b+1)**2)) for v in centers]
                margin = min(margin, *(abs(x-1) for x in prices))
                masks.append(sum(1 << i for i, x in enumerate(prices) if x <= 1))
            assert masks == [0, 1 << target]
            cases += 1
    assert margin > Fraction(4, 5)
    return dict(targets_checked=cases, threshold=1, minimum_margin=str(margin))


def rank(matrix, rows, cols):
    """Binary rank of a submatrix, with rows stored as integers."""
    basis = {}
    for i in indices(rows):
        x = matrix[i] & cols
        while x:
            pivot = x.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    return len(basis)


def rank_mixed_difference():
    """All binary 3x3 matrices, singleton and two-index blocks."""
    count = strict = 0
    for matrix in product(range(8), repeat=3):
        table = [[rank(matrix, i, j) for j in range(8)] for i in range(8)]
        for block in range(1, 7):
            other = 7 ^ block
            for i in subsets(other):
                for j in subsets(other):
                    delta = (table[i | block][j | block] + table[i][j]
                             - table[i | block][j] - table[i][j | block])
                    assert delta >= 0
                    count += 1
                    strict += int(delta > 0)
    assert strict > 0
    return dict(matrices=8**3, comparisons=count, strict=strict)


def alternating(n, code):
    a = [0]*n
    for t, (i, j) in enumerate(combinations(range(n), 2)):
        if (code >> t) & 1:
            a[i] |= 1 << j
            a[j] |= 1 << i
    return a


def separated_pivots(matrix, graph):
    """Schur elimination with deletion of the current pivot neighborhoods."""
    a = matrix[:]
    remaining = (1 << len(a)) - 1
    selected = 0
    while True:
        i = next((j for j in indices(remaining) if a[j] & remaining), None)
        if i is None:
            break
        j = next(indices(a[i] & remaining))
        assert not (graph[i] | graph[j]) & selected
        pair = (1 << i) | (1 << j)
        selected |= pair
        remaining &= ~(pair | graph[i] | graph[j])
        for t in indices(remaining):
            x = a[t]
            if (x >> i) & 1:
                a[t] ^= a[j]
            if (x >> j) & 1:
                a[t] ^= a[i]
            assert not a[t] & (1 << t)
    assert rank(matrix, selected, selected) == popcount(selected)
    return popcount(selected)


def walsh(values):
    sums = values[:]
    h = 1
    while h < len(sums):
        for i in range(0, len(sums), 2*h):
            for j in range(i, i+h):
                u, v = sums[j], sums[j+h]
                sums[j], sums[j+h] = u+v, u-v
        h *= 2
    return sums


def quadratic_checks():
    """Exhaustive five-bit quadratic parts, including rank-deficient ones."""
    n = 5
    full = (1 << n) - 1
    partitions = [(1, 2, 4, 8, 16), (3, 12, 16), (17, 2, 12), (1, 10, 20)]
    graphs = [alternating(n, h) for h in (0, 1, 27, 341, 682, 1023)]
    distribution = Counter()
    pivot_cases = restrictions = 0
    for code in range(1 << (n*(n-1)//2)):
        a = alternating(n, code)
        ranks = [rank(a, mask, mask) for mask in range(full+1)]
        r = ranks[full]
        assert r % 2 == 0
        distribution[r] += 1
        # Every linear term translates this spectrum and a constant flips signs.
        signs = []
        for x in range(full+1):
            degree = sum(popcount(a[i] & x) for i in indices(x))
            signs.append((-1)**(degree//2))
        coeff = walsh(signs)
        nonzero = [i for i, v in enumerate(coeff) if v]
        assert len(nonzero) == 1 << r
        assert all(abs(coeff[i]) == 1 << (n-r//2) for i in nonzero)
        for z in range(full+1):
            if all(popcount(row & z) % 2 == 0 for row in a):
                assert all((-1)**(popcount(i & z)) == signs[z] for i in nonzero)
        for blocks in partitions:
            assert sum(blocks) == full and sum(popcount(x) for x in blocks) == n
            total = 0
            for take in range(1 << len(blocks)):
                mask = sum(blocks[i] for i in indices(take))
                # Bernoulli(1/3) on each block, accumulating integer numerators.
                total += ranks[mask] * 2**(len(blocks)-popcount(take))
                assert ranks[mask] >= r - 2*(n-popcount(mask))
                restrictions += 1
            assert 9 * total >= r * 3**len(blocks)
        for graph in graphs:
            selected = separated_pivots(a, graph)
            degree = max(popcount(x) for x in graph)
            assert selected <= r <= selected * (1+2*degree)
            pivot_cases += 1
    return dict(matrices=sum(distribution.values()), rank_counts=dict(distribution),
                restricted_matrices=restrictions, pivot_cases=pivot_cases)


def conditional_mixture():
    """On six disjoint stars, compare conditional bias with retained ranks."""
    n = 6
    # q includes three disjoint target products plus terms with nuisance bits.
    a = [1 << (i ^ 1) for i in range(n)]
    bias = bound = Fraction(0)
    for free in range(1 << n):
        nuisance = ((1 << n) - 1) ^ free
        r = rank(a, free, free)
        total = 0
        for values in subsets(free):
            x = values | (nuisance & 0b101010)
            q = sum(((x >> i) & 3) == 3 for i in range(0, n, 2))
            q += sum(((x >> i) & 1) * ((nuisance >> ((i+2) % n)) & 1)
                     for i in range(n))
            q += popcount(x) + int((nuisance & 3) == 3)
            total += (-1)**q
        conditional = Fraction(abs(total), 1 << popcount(free))
        limit = Fraction(1, 1 << (r//2))
        assert conditional <= limit
        bias += conditional / (1 << n)
        bound += limit / (1 << n)
    assert 0 < bias < bound < 1
    return dict(free_sets=1 << n, mean_absolute_bias=str(bias),
                rank_upper_bound=str(bound))


def adaptive_tree():
    """Three queries on 30 bits with a history-dependent last row."""
    pairs = 15
    rows = [sum(1 << j for j in range(pairs) if ((j+1) >> i) & 1)
            for i in range(4)]
    leaves = Counter()
    # Compress two fair bits to their product, with multiplicities 3 and 1.
    for x in range(1 << pairs):
        answers = [popcount(x & row) % 2 for row in rows]
        leaf = (answers[0], answers[1], answers[2 + answers[0]])
        leaves[leaf] += 3**(pairs-popcount(x))
    assert len(leaves) == 8 and sum(leaves.values()) == 1 << (2*pairs)
    checks = 0
    for leaf, mass in leaves.items():
        queries = [rows[0], rows[1], rows[2+leaf[0]]]
        predicted = Fraction(1)
        for which in range(1, 8):
            support = sign = 0
            for j in indices(which):
                support ^= queries[j]
                sign ^= leaf[j]
            assert 2 * popcount(support) == 16  # rank of disjoint two-bit blocks
            predicted += Fraction((-1)**sign, 1 << popcount(support))
            checks += 1
        assert predicted / 8 == Fraction(mass, 1 << (2*pairs))
    tv = sum(abs(Fraction(mass, 1 << (2*pairs)) - Fraction(1, 8))
             for mass in leaves.values())
    return dict(inputs=2*pairs, leaves=len(leaves), path_combinations=checks,
                minimum_rank=16, variation_from_fair=str(tv))


if __name__ == "__main__":
    print(json.dumps(dict(geometry=private_edges(), single_link=six_face_atoms(),
                          mixed_rank=rank_mixed_difference(),
                          quadratics=quadratic_checks(),
                          fair_components=conditional_mixture(),
                          adaptive_queries=adaptive_tree()), sort_keys=True, indent=2))
