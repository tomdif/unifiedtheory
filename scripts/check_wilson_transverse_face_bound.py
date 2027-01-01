"""Finite kernel, rotation and averaging checks for WILSON_TRANSVERSE_FACE_BOUND.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os
from random import Random

from flint import arb, ctx


def val(x):
    x = F(x)
    return arb(x.numerator)/x.denominator


def zero(x):
    assert x.contains(0) and abs(x) < arb("1e-36"), x


def mul(a, b):
    w, x, y, z = a
    r, s, t, u = b
    return (w*r-x*s-y*t-z*u, w*s+x*r+y*u-z*t,
            w*t-x*u+y*r+z*s, w*u+x*t-y*s+z*r)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def norm2(a):
    return dot(a, a)


def adjoint(q):
    return (q[0], -q[1], -q[2], -q[3])


def faces(x):
    # Two four-link words with opposite traversal of their common edge.
    return (mul(mul(x[0], x[1]), mul(adjoint(x[2]), adjoint(x[3])))[0],
            mul(mul(x[4], x[5]), mul(adjoint(x[6]), adjoint(x[1])))[0])


def sphere(seed, count):
    out = []
    for _ in range(count):
        x = tuple(F(seed.randint(-5, 5), 7) for _ in range(3))
        a = norm2(x)
        q = ((1-a)/(1+a), *(2*t/(1+a) for t in x))
        assert norm2(q) == 1
        out.append(q)
    return out


def kernel_checks():
    rng = Random(3210)
    cuts = [sphere(rng, 7) for _ in range(6)]
    readings = [faces(x) for x in cuts]
    dists = [[sum(norm2(tuple(u-v for u, v in zip(a, b))) for a, b in zip(x, y))
              for y in cuts] for x in cuts]
    n = len(cuts)
    def matrix_product(a, b):
        return [[dot(row, col) for col in zip(*b)] for row in a]
    def trace(a):
        return sum(row[i] for i, row in enumerate(a))
    rings = lipschitz = 0
    for beta in (1, 2, 4, 8):
        # Arbitrary positive static weights. This is a finite transfer check.
        static = [val(x+y).exp() for x, y in readings]
        ker = [[(-beta*val(dists[i][j])/2).exp()*static[i]*static[j]
                for j in range(n)] for i in range(n)]
        marked = original = [[arb(int(i == j)) for i in range(n)] for j in range(n)]
        t2 = F(0)
        for t in range(9):
            c = (F(2*t-7, 37), F((-1)**t, 8))
            f = [dot(x, c) for x in readings]
            for i, j in product(range(n), repeat=2):
                assert (f[i]-f[j])**2 <= 16*norm2(c)*dists[i][j]
                lipschitz += 1
            tilted = [[ker[i][j]*val(f[i]-f[j]).exp() for j in range(n)] for i in range(n)]
            marked = matrix_product(marked, tilted)
            original = matrix_product(original, ker)
            t2 += norm2(c)
            if t >= 3:
                # Even the smaller test constant without the projection factor works here.
                assert (trace(marked)/trace(original)).log() < 2*arb.pi()**2*val(t2)/beta
                rings += 1
    return {"positive_finite_rings": rings, "overlap_lipschitz_checks": lipschitz}


def gaussian():
    # For a linear extension, both signs in the auxiliary integral can be
    # integrated exactly by completing the square. Check against its Gaussian MGF.
    rng = Random(9064)
    checks = 0
    for b, s, t in product((1, 2, 5, 12), (-1, 1), (-1, 1)):
        x, y = sphere(rng, 2)
        for c in sphere(rng, 12):
            target = -b*norm2([u-v for u, v in zip(x, y)])/2
            target += F(s-t, 2)*(dot(c, x)-dot(c, y)) + F((s+t)**2, 8*b)*norm2(c)
            shift = [b*(u+v)-F(s+t, 2)*a for u, v, a in zip(x, y, c)]
            direct = -b*(norm2(x)+norm2(y))+s*dot(c, x)+t*dot(c, y)+norm2(shift)/(2*b)
            assert direct == target
            zero(val(direct).exp()-val(target).exp())
            checks += 1
    return {"completed_square_identities": checks}


def averages():
    rng = Random(39)
    tests = 0
    for m, n in product((5, 7, 9), (4, 6, 8)):
        table = [[rng.randint(-9, 9) for _ in range(n)] for _ in range(m)]
        def u(i, j):
            return table[i % m][j % n]
        sites = list(product(range(m), range(n)))
        energy = sum((u(i+1, j)-u(i, j))**2+(u(i, j+1)-u(i, j))**2 for i, j in sites)
        for r in range(1, 13):
            loss = sum((r*r*u(i, j)-sum(u(i+a, j+b) for a, b in product(range(r), repeat=2)))**2
                       for i, j in sites)
            assert loss <= 2*r**6*energy
            tests += 1
    return {"wrapped_transverse_squares": tests}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 256
    tests = (averages, gaussian, kernel_checks)
    print(json.dumps({f.__name__: f() for f in tests}, sort_keys=True, indent=2), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("VariationalSignTest", "TransverseFaceBound")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
