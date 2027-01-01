"""Finite checks for WILSON_ONE_STEP_SIGN_RECORD.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os
from random import Random

from flint import arb, arb_mat, ctx
from check_wilson_transverse_face_bound import adjoint, dot, mul, sphere, val, zero
from check_wilson_six_link_labels import WORDS, ZERO, DIRECTIONS, canonical, step


UNITS = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
Q8 = UNITS+tuple(tuple(-x for x in u) for u in UNITS)


def pairs(a):
    return [(i, j, mul(x, y)[a]) for i, x in enumerate(UNITS) for j, y in enumerate(UNITS)
            if mul(x, y)[a]]


def probabilities():
    seed = Random(12941)
    checked = entries = 0
    for a in range(4):
        assert sorted(i for i, _, _ in pairs(a)) == list(range(4))
        assert sorted(j for _, j, _ in pairs(a)) == list(range(4))
    for _ in range(5):
        xx, yy, te, to = sphere(seed, 4)
        for reverse in (False, True):
            X, Y = (adjoint(xx), adjoint(yy)) if reverse else (xx, yy)
            x, y = mul(X, to), mul(te, Y)
            assert dot(x, y) == mul(mul(x, adjoint(Y)), adjoint(te))[0]
            excess = 0
            for a in range(4):
                law = {(v, w): F(0) for v, w in product((-1, 1), repeat=2)}
                for (i, j, h), (k, l, g) in product(pairs(a), repeat=2):
                    for s, t, u, v in product((-1, 1), repeat=4):
                        p = F(1, 16)
                        for sign, coord in zip((s, t, u, v), (xx[i], to[j], te[k], yy[l])):
                            p *= (1+sign*coord/2)/2
                        first = s*t*h*(-1 if reverse and i else 1)
                        second = u*v*g*(-1 if reverse and l else 1)
                        law[first, second] += p
                        entries += 1
                assert sum(law.values()) == 1
                for sign in (-1, 1):
                    intensity = 2048*law[sign, sign]/4
                    assert intensity == 128*(1+sign*x[a]/16)*(1+sign*y[a]/16)
                    excess += intensity-128
                    checked += 1
            assert excess == dot(x, y)
    return {"four_sign_cases": entries, "intensities": checked,
            "proposal_rate_per_b": 2048, "path_strength": "1/16"}


def transform(x, l, r):
    return tuple(mul(mul(l, e), r) for e in x)


def gauge():
    # Parallel edges join one even to one odd vertex. Left and right frames
    # on an endpoint are common to BOTH edges. Keep all 64 input states.
    states = tuple(product(Q8, repeat=2))
    identity = Q8[0]
    seed = Random(631)
    projected = mixed = 0
    for _ in range(6):
        labels = [(seed.randrange(2), seed.randrange(4), seed.choice((-1, 1))) for _ in range(13)]
        values = {}
        for x in states:
            f = 1
            for i, a, s in labels:
                f *= 16+s*x[i][a]
            values[x] = f
        left = {x: sum(values[transform(x, l, identity)] for l in Q8) for x in states}
        right = {x: sum(values[transform(x, identity, r)] for r in Q8) for x in states}
        both = {x: sum(values[transform(x, l, r)] for l in Q8 for r in Q8) for x in states}
        if left != right:
            mixed += 1
        for x in states:
            assert sum(right[transform(x, l, identity)] for l in Q8) == both[x]
            assert sum(left[transform(x, identity, r)] for r in Q8) == both[x]
            projected += 1
    assert mixed > 0
    # Poisson generating function of the product of the two factors F.
    # Sum over temporal frames explicitly and independently sum both outer
    # gauge orbits instead. The inner sums have integer coefficients.
    reps = [(identity, u) for u in (identity, Q8[4], *Q8[1:4])]
    def orbit(x):
        return [transform(x, l, r) for l, r in product(Q8, repeat=2)]
    full = {x: orbit(x) for x in reps}
    def pgf(x, y):
        return sum(128*((16+s*u)*(16+s*v)-256)
                   for a, b in zip(x, y) for u, v in zip(a, b) for s in (-1, 1))//256
    def direct(x, y):
        return sum(dot(a, b) for a, b in zip(x, y))
    entries = 0
    for x, y in product(reps, repeat=2):
        one = sorted(direct(transform(x, identity, r), transform(y, l, identity))
                     for l, r in product(Q8, repeat=2))
        two = sorted(pgf(a, b) for a in full[x] for b in full[y])
        assert sorted(one*64) == two
        entries += 1
    return {"projected_columns": projected, "distinct_partial_averages": mixed,
            "gauge_orbit_pairs": entries}


def trace(a):
    return sum(a[i, i] for i in range(a.nrows()))


def walls():
    # Normalize rectangular factors using the constant row sum of A A^*.
    checked = 0
    for k in (1, 2, 7):
        A = arb_mat([[1, k, 2, 1], [2, 1, k, 1], [k, 2, 1, 1]])
        A = A/arb((k+3)**2+3).sqrt()
        Q, H = A*A.transpose(), A.transpose()*A
        for i in range(3):
            zero(sum(Q[i, j] for j in range(3))-1)
        for n in (8, 12, 24):
            Z = trace(Q**n)
            zero(Z-trace(H**n))
            for t in range(2, n//2+1):
                l, r = H**t, H**(n-t)
                for gap in (t, n-t):
                    difference = H**gap-A.transpose()*Q**(gap-1)*A
                    for x in difference.entries():
                        zero(x)
                zero(sum(l[i, j]*r[i, j] for i in range(4) for j in range(4))-Z)
                for x, y in [([1, 2, 4, 7], [2, 3, 2, 1]), ([2, 3, 1, 1], [1, 1, 4, 2])]:
                    s = sum((l[i, j]*r[i, j]).sqrt()*x[i]*y[j]
                            for i in range(4) for j in range(4))
                    assert s*s < dot(x, x)*dot(y, y)
                    checked += 1
    return {"affinity_comparisons": checked, "absolute_tolerance": "1e-36"}


def thin_counts():
    # Depth-first enumeration without using rectangular or three-axis counts.
    counts = {canonical(w): [0, 0, 0] for w in WORDS}
    def visit(xs, w):
        for a in DIRECTIONS:
            x = step(xs[-1], a)
            if len(w) == 5:
                if x == ZERO:
                    t = [y[3] for y in xs]
                    counts[canonical(w+(a,))][max(t)-min(t)] += 1
            elif x not in xs and sum(map(abs, x)) <= 5-len(w):
                visit(xs+(x,), w+(a,))
    visit((ZERO,), ())
    table = [counts[canonical(w)] for w in WORDS]
    thin = [(2*a+b)//12 for a, b, _ in table]
    assert table == [[72, 36, 36], [144, 432, 0], [48, 144, 0]] and thin == [15, 60, 20]
    return {"words_by_time_span": table, "unoriented_per_spatial_site": thin,
            "success_rates": [str(F(x, 4*7**6)) for x in thin]}


def supply():
    cases = 0
    for n, b in product((16, 64, 1024, 2**30), (F(1, 8), 1, 17, 50)):
        d = 224*n**3
        D = 4096*val(b)+1024*arb(n).log()
        j = int((d*D).ceil().unique_fmpz())
        for s in (1, 6):
            prob_bound = (val(b)*s*512/7).exp()*(1-1/arb(8*d))**j
            assert d*prob_bound < 224/arb(n)**15
            cases += 1
    return {"binomial_poisson_comparisons": cases, "max_mean_requests_per_b": 3072}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 256
    tests = (probabilities, gauge, walls, thin_counts, supply)
    print(json.dumps({f.__name__: f() for f in tests}, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
