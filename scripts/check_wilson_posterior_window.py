"""Rational exponent checks and exact small quaternion-tree comparisons."""
import argparse
from fractions import Fraction as F
from itertools import combinations
import json
import os
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def powers():
    a, d, v, u, r, disk = map(F, (".002", ".070", ".077", ".084", ".10", ".040"))
    assert min(v-2*a-d, u-2*a-v, r-a-u) >= F(".002")
    assert 3*r/2 < 4*disk
    rows = []
    for beta, alpha, theta, ell in [("0.0125", ".001", ".040", ".027"),
                                    (".032", ".00075", ".065", ".0642")]:
        b, al, dev, tail = map(F, (beta, alpha, theta, ell))
        c = -F(3, 4)+b/2
        assert 2*c+F(3, 2) == b and 8 < 4**2
        assert 2*b < tail
        errs = dict(filter=2*b-d, layer=2*b-dev, log_gram=3+10*(c/2+disk))
        assert all(x < -al for x in errs.values())
        rows.append(dict(cutoff=str(c), gain=str(al/4),
                         errors={k: str(x) for k, x in errs.items()}))
    return rows


def tree(n, rng):
    # Squared lengths can be correlated, directions are independent on S^3
    # as under Haar rotation of the vertices of a tree.
    m = F(rng.randint(1, 10), 10)
    draws = [[F(rng.randint(0, 16), 4) for _ in range(n)] for _ in range(5)]
    edges = list(combinations(range(n), 2))

    def avg(f):
        return sum(f(x) for x in draws)/len(draws)

    def avg2(f):
        return avg(lambda x: avg(lambda y: f(x, y)))

    def one(z):
        return z*z-12*m*z+24*m*m

    def two(x, i, j):
        return (x[i]-4*m)*(x[j]-4*m)

    def gram(x, y):
        a = sum((r-4*m)*(t-4*m)/8 for r, t in zip(x, y))
        b = sum(m**4-(r+t)*m**3/2+r*t*m*m/4-(r*t)**2/384
                for r, t in zip(x, y))
        return a, b

    c2 = [avg(lambda x: x[i]-4*m) for i in range(n)]
    c4 = [avg(lambda x: one(x[i])) for i in range(n)]
    pairs = {(i, j): avg(lambda x: two(x, i, j)) for i, j in edges}
    norm = sum(z*z/192 for z in c4)+sum(z*z/64 for z in pairs.values())
    assert avg2(lambda x, y: gram(x, y)[0]) == sum(z*z/8 for z in c2)
    assert avg2(lambda x, y: gram(x, y)[1]+gram(x, y)[0]**2/2) == norm
    for width in sorted(set((0, n//2, n))):
        keep = [(i, j) for i, j in edges if j-i <= width]
        local = sum(z*z/192 for z in c4)+sum(pairs[ij]**2/64 for ij in keep)
        assert norm-local == sum(pairs[ij]**2/64 for ij in edges if ij not in keep)
        cross = sum(3*z*c*c/192 for z, c in zip(c4, c2))
        cross += sum(2*pairs[i, j]*c2[i]*c2[j]/64 for i, j in keep)

        def shifted(x, y):
            # Haar mean of |Z_e+Z'_e|^4 is (r+t)^2+r*t.
            val = sum(c*((r+t)**2+r*t-24*m*(r+t)+96*m*m)/192
                      for r, t, c in zip(x, y, c4))
            return val+sum(pairs[i, j]*(x[i]+y[i]-8*m)*(x[j]+y[j]-8*m)/64
                           for i, j in keep)
        assert avg2(shifted) == 2*local+cross
        assert avg2(lambda x, y: gram(x, y)[1]-shifted(x, y)+local) == (
            norm-local-cross-avg2(lambda x, y: gram(x, y)[0]**2/2))


def mul(x, y):
    a, b, c, d = x
    w, i, j, k = y
    return (a*w-b*i-c*j-d*k, a*i+b*w+c*k-d*j,
            a*j-b*k+c*w+d*i, a*k+b*j-c*i+d*w)


def conjugate(x):
    a, b, c, d = x
    return (a, -b, -c, -d)


def square(z, u, mask):
    # At every vertex the integrand is quadratic in the Haar frame.
    # Averaging the four basis vectors integrates its second moment exactly.
    basis = [tuple(int(i == j) for i in range(4)) for j in range(4)]

    def directed(x, e):
        return conjugate(x) if mask & (1 << e) else x

    def word(x):
        acc = basis[0]
        for e in range(4):
            acc = mul(acc, directed(x[e], e))
        return acc[0]

    def entry(e, a, b):
        if mask & (1 << e):
            a, b = b, a
        v = mul(mul(a, z[e]), conjugate(b))
        return sum(x*y for x, y in zip(u[e], v))

    mat = basis
    for e in range(4):
        step = [[entry(e, a, b) for b in basis] for a in basis]
        mat = [[sum(row[j]*step[j][k] for j in range(4)) for k in range(4)]
               for row in mat]
    assert 64*sum(mat[i][i] for i in range(4)) == 4**4*word(z)*word(u)


def cycle_checks(rng):
    def draw():
        return [tuple(rng.randrange(-5, 6) for _ in range(4)) for _ in range(4)]

    for mask in range(16):
        for _ in range(4):
            square(draw(), draw(), mask)
    from itertools import product
    basis = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    for u in product(basis, repeat=4):
        square([basis[0]]*4, u, 0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rng = Random(552026)
    results = powers()
    for n in range(1, 7):
        for _ in range(6):
            tree(n, rng)
    cycle_checks(rng)
    print(json.dumps(dict(tree_models=36, square_pairs=64, square_basis_words=256,
                          powers=results), indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration",
                         "ShiftedSectors", "SmallPlaquetteSources", "SparseRecordComparison", "SquareOverlap", "BoundaryRecordGain", "ClockDifferences", "DyadicRecords", "SpatialTokens", "LateRecordBound", "SeamContrast", "SeparatedInsertions", "LayerConcentration", "SeamFluctuations", "SeamEndpoints", "RepeatedSteps", "ShortBoxGaussian", "InteriorRingBound", "IntegratedRingResponse", "FixedSliceMarginals", "JointShiftMoments", "SliceMixtures", "SliceCovariance", "ReplicaMoments", "ContinuumAudit", "ReplicaBalance", "BalancedWeakStep", "PosteriorWindow")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
