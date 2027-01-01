"""Small exact and interval checks for WILSON_SIX_LINK_LABELS.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os

from flint import acb, arb, ctx


WORDS = ((1, 1, 2, -1, -1, -2), (1, 2, -1, 3, -2, -3), (1, 2, 3, -1, -2, -3))
ZERO = (0,)*4
DIRECTIONS = tuple(i for i in range(-4, 5) if i)
ALPHA = F(1, 2**16)


def step(x, d):
    return tuple(v+(i == abs(d))*(1 if d > 0 else -1) for i, v in enumerate(x, 1))


def canonical(word):
    # Reorient each new direction and give it the next unused name.
    def normalize(w):
        renaming = {}
        for x in w:
            if x not in renaming:
                r = len(renaming)//2+1
                renaming[x], renaming[-x] = r, -r
        return tuple(renaming[x] for x in w)
    return min(normalize(w[i:]+w[:i]) for i in range(6)
               for w in (word, tuple(-x for x in reversed(word))))


def cycles():
    kinds = {canonical(w): 0 for w in WORDS}
    assert len(kinds) == 3

    def visit(xs, word):
        for d in DIRECTIONS:
            x = step(xs[-1], d)
            if len(word) == 5:
                if x == ZERO:
                    kinds[canonical(word+(d,))] += 1
            elif x not in xs and sum(map(abs, x)) <= 5-len(word):
                visit(xs+(x,), word+(d,))
    visit((ZERO,), ())
    values = [kinds[canonical(w)] for w in WORDS]
    assert min(values) > 0
    return {"cycles_by_shape_in_table_order": values, "rooted_directed_cycles": sum(values)}


def coefficient():
    # Unit quaternions +/− 1,i,j,k integrate polynomials of degree <= 2.
    # The first five links before rotation are identity. The sixth is H.
    # Every frame enters at most quadratically. Sum all 8^6 frame choices.
    frames = tuple(tuple(s*(k == i) for k in range(4)) for s in (-1, 1) for i in range(4))

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    def rotate_right(g, a, b):
        x, y, z, w = g
        return (x*a-y*b, x*b+y*a, z*a+w*b, w*a-z*b)

    inner = [[dot(x, y) for y in frames] for x in frames]
    results = []
    for a, b, c in [(3, 4, 5), (-5, 12, 13), (0, 1, 1), (1, 0, 1)]:
        assert a*a+b*b == c*c
        last = [[dot(rotate_right(x, a, b), y) for y in frames] for x in frames]
        raw = sum(inner[h][i]*inner[i][j]*inner[j][k]*inner[k][l]*inner[l][m]*last[m][h]
                  for h, i, j, k, l, m in product(range(8), repeat=6))
        mean = F(raw, (8**6)*(2**6)*c)
        assert mean == ALPHA*F(a, c)
        results.append(str(mean))
    return {"frame_tuples_per_holonomy": 8**6, "product_means": results, "alpha": str(ALPHA)}


def incident(word):
    x, vertices = ZERO, set()
    for d in word:
        vertices.add(x)
        x = step(x, d)
    assert len(vertices) == 6 and x == ZERO
    return len({tuple(sorted((x, step(x, d)))) for x in vertices for d in DIRECTIONS})


def counts():
    # Model the local neighborhoods on a four-dimensional torus with M=4V.
    # A sparse family with disjoint neighborhoods can be spaced 8 ticks apart.
    ds = [incident(w) for w in WORDS]
    cases = 0
    for d in ds:
        previous = arb(1)
        previous_coefficient = arb(0)
        for k in range(4, 11):
            u = 2**k
            V, j, K = u**8, u**7, u**2
            M, candidates = 4*V, V//8**4

            def prob(r):
                x = arb(1)
                for i in range(6*r):
                    x *= arb(j-i)/(4*M)
                return x*(1-arb(r*d)/M)**(j-6*r)
            p, q = prob(1), prob(2)
            ratio = q/p**2
            assert abs(ratio-1) < 100/j
            variance = 1/(candidates*p)+(1-arb(1)/candidates)*ratio-1
            assert 0 < variance < 1/(candidates*p)
            assert abs(ratio-1) < previous
            previous = abs(ratio-1)
            scaled_mean = candidates*p/K
            assert previous_coefficient < scaled_mean < 1/arb(8**4*16**6)
            previous_coefficient = scaled_mean
            assert F(V)*(F(j, V)**8) == 1 and V*F(j, V)**6 == K
            assert V*F(j, V)**4 == K*K
            cases += 1
    return {"incident_links_in_table_order": ds, "model_counts": cases}


def contrast():
    alpha = arb(ALPHA.numerator)/ALPHA.denominator
    tested = 0
    for n, t, x, y in product((32, 128, 512, 2048, 8192), (arb(1)/4, arb(1), arb(3)),
                               (-1, 0, arb(3)/5, 1), (-1, 0, arb(4)/5, 1)):
        z = t/arb(n).sqrt()
        a, b = alpha*x, alpha*y
        exact = (acb(z.cos(), a*z.sin())*acb(z.cos(), -b*z.sin()))**n
        approx = acb(-t*t*(2-a*a-b*b)/2, t*arb(n).sqrt()*(a-b)).exp()
        assert abs(exact-approx) < t**3/arb(n).sqrt()
        tested += 1
    return {"conditional_characteristic_functions": tested}


def four_cuts():
    # Positive circulant Markov transfer on four points. The first off-diagonal
    # weights and the diametrically opposite one determine it. Its Perron root
    # is 1. All computations through the compression comparison are rational.
    points = tuple(range(4))
    partitions = []
    for a in product(points, repeat=4):
        if a[0] == 0 and all(a[i] <= 1+max(a[:i]) for i in range(1, 4)):
            partitions.append(a)
    assert len(partitions) == 15
    comparisons = tails = 0
    for u, v in [(F(1, 10), F(1, 40)), (F(1, 5), F(1, 4)), (F(1, 1024), F(1, 4096))]:
        a, b = 1-2*u-2*v, 1-4*u
        assert 0 < a < 1 and 0 < b < 1
        for r in (1, 2, 4, 8):
            row = [(1+2*a**r+b**r)/4, (1-b**r)/4,
                   (1-2*a**r+b**r)/4, (1-b**r)/4]
            assert min(row) > 0
            periods = (r, 4*r, (4*r)**2)
            z, z4, zlong = [1+2*a**k+b**k for k in periods]
            paths = {(h, i, j, k): row[(i-h)%4]*row[(j-i)%4]*row[(k-j)%4]*row[(h-k)%4]
                     for h, i, j, k in product(points, repeat=4)}
            assert sum(paths.values()) == z4 and 1 < zlong < z4
            for part in partitions:
                raw = []
                for cell in set(part):
                    q = sum(p for seq, p in paths.items() if all(part[i] == cell for i in seq))
                    assert 0 < q <= (part.count(cell)*row[0])**4
                    raw.append(q)
                    comparisons += 1
                for m in range(1, len(raw)):
                    assert sum(sorted(raw, reverse=True)[m:])*m**3 <= z**4
                    tails += 1
    return {"partitions": len(partitions), "cell_comparisons": comparisons,
            "tail_comparisons": tails}


def normal_rates():
    # Multiplication of quaternion basis elements modulo sign is XOR.
    # Independently check signs and conjugations with signed basis tables.
    mul = ((1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1))
    frequencies = []
    for word in WORDS:
        counts = [0, 0, 0]
        for indices in product(range(4), repeat=6):
            h = 1
            for k, d in zip(indices, word):
                h = (1 if h > 0 else -1)*mul[abs(h)-1][k]*(-1 if k and d < 0 else 1)
            counts[1+(h if abs(h) == 1 else 0)] += 1
        frequencies.append(counts[0]+counts[2])
    assert frequencies == [4**5]*3
    roots = cycles()["cycles_by_shape_in_table_order"]
    rates = [F(n*f, 12*4**12) for n, f in zip(roots, frequencies)]
    assert rates == [F(3, 4096), F(3, 1024), F(1, 1024)]
    precisions = [c*ALPHA**2/(1-ALPHA**2) for c in rates]
    cost = max(precisions)*10**11/4
    assert cost < F(17054, 10**6) and cost+F(2375, 10**5) < F(4082, 10**5)
    # Exact two-binomial affinity compared with the local normal limit.
    # For the check take n product-sign trials, displacement d/sqrt(n)
    # of the Bernoulli means, and hold the first sign mean at alpha.
    checks = 0
    a = arb(ALPHA.numerator)/ALPHA.denominator
    for d in (arb(1)/8, arb(1), arb(3)):
        limit = (-(d**2)/(8*(1-a*a))).exp()
        last = arb(1)
        for k in (18, 21, 24, 27, 30):
            n = 2**(2*k)
            b = a-d/2**k
            assert -a <= b <= a
            exact = ((((1+a)*(1+b)).sqrt()+((1-a)*(1-b)).sqrt())/2)**n
            assert abs(exact-limit) < last
            last = abs(exact-limit)
            checks += 1
    return {"informative_per_4096": frequencies, "cycles_per_K": list(map(str, rates)),
            "precisions": list(map(str, precisions)), "early_allowance": str(cost),
            "affinity_limit_checks": checks}


def split_example():
    # The symmetric two-state transfer before Perron normalization has
    # diagonal entries 1, 1-3/N and off-diagonal entries N^-3.
    target = arb(-3).exp()
    assert target < arb("0.08698")
    assert 1-1/(1+target).sqrt() < arb("0.04082")
    last = arb(1)
    for k in range(5, 17):
        n = 2**k
        delta = arb(3)/n
        gap = (delta**2+4*arb(n)**(-6)).sqrt()
        ratio = (2-delta-gap)/(2-delta+gap)
        overlap = (1-delta/gap)/2
        p = (overlap+(1-overlap)*ratio**n)/(1+ratio**n)
        assert 0 < ratio < 1 and 0 < overlap < 1/arb(n)**4
        assert abs(p-target/(1+target)) < last
        last = abs(p-target/(1+target))
    return {"transfer_examples": 12, "limiting_excited_trace": "exp(-3)"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 256
    tests = (cycles, coefficient, counts, contrast, four_cuts, normal_rates, split_example)
    print(json.dumps({f.__name__: f() for f in tests}, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
