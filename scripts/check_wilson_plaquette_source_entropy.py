"""Checks of the row and clock comparisons in WILSON_PLAQUETTE_SOURCE_ENTROPY.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os

from flint import arb, ctx


def val(x):
    x = F(x)
    return arb(x.numerator)/x.denominator


def zero(x):
    assert x.contains(0) and abs(x) < arb("1e-44"), x


def grids():
    # Coordinates in grid units after taking the index-two subgrid.
    rows = positions = 0
    for m in range(4, 45, 4):
        points = [(k+l, k-l, (-1)**k) for k in range(m//2) for l in range(m)]
        for clock in (0, 1):
            table = {}
            for x, y, s in points:
                a, b = (x, y) if clock == 0 else (y, x)
                turns, j = divmod(a, m//2)
                z = (b-turns*(m//2)) % (2*m)
                assert (j, z) not in table
                table[j, z] = s
            assert len(table) == m*m//2
            for j in range(m//2):
                row = {(j+2*r) % (2*m): (-1)**(j+r) for r in range(m)}
                assert {z: s for (i, z), s in table.items() if i == j} == row
                assert sum(row.values()) == 0
                for z, s in row.items():
                    assert row[(z+2) % (2*m)] == -s
                rows += 1
            positions += len(table)
    return {"alternating_rows": rows, "signed_locations": positions}


def mm(A, B):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*B))
                 for row in A)


def trace_product(matrices):
    T = ((arb(1), arb(0)), (arb(0), arb(1)))
    for M in matrices:
        T = mm(T, M)
    return T[0][0]+T[1][1]


def rows():
    # Two-state positive transfers. For a spatial mark use D_l T, cyclically
    # equivalent to the compression by T^(1/2). Include a signed crossing tilt.
    cases = 0
    for n, beta, static in product((4, 5, 8, 13), (1, 2, 4), (F(2, 3), F(-1, 5))):
        labels = (-1, 1)
        shifts = [F((i*i+5*i+3) % 11-5, 7) for i in range(n)]
        for crossing in (False, True):
            def T(t):
                return tuple(tuple(val(static*(x+y)/2+beta*x*y+t*(x*y if crossing else x)).exp()
                                   for y in labels) for x in labels)
            matrices = [T(t) for t in shifts]
            lhs = trace_product(matrices)**n
            rhs = arb(1)
            for A in matrices:
                rhs *= trace_product([A]*n)
            assert lhs < rhs
            cases += 1
    return {"row_repetitions": cases}


def spectra():
    # Evaluate the contact-subtracted axial geometric sum without using its
    # rational formula, then compare both parities at all nonzero frequencies.
    count = 0
    for n, t in product(range(4, 33, 4), (F(0), F(1, 7), F(1, 2), F(99, 100), F(1))):
        def S(k):
            return sum(val(t**(j-1)+t**(n-j-1))*(2*arb.pi()*k*j/n).cos()
                       for j in range(1, n))
        base = S(n//2)
        mid = S(n//4)-base
        for k in range(1, n):
            angle = arb.pi()*k/n
            diff = S(k)-base
            if t < 1:
                r = val(t)
                a = (2*angle).cos()
                zero(diff-2*(1+a)*(1-r**n)*(1-r*r)/((1-2*r*a+r*r)*(1+r)**2))
            else:
                zero(diff)
            assert diff > -arb("1e-40")
            assert diff*angle.sin()**2 < 2*mid+arb("1e-40")
            count += 1
    return {"nonzero_frequencies": count, "formula_tolerance": "1e-44"}


def moved_periods():
    # Direct Cauchy-Schwarz for a two-state transfer and a non-symmetric
    # positive strip insertion. The strip remembers its initial and final state.
    # Normalization of the transfer cancels before comparison.
    T = ((arb(3), arb(1)), (arb(1), arb(2)))
    power = [((arb(1), arb(0)), (arb(0), arb(1)))]
    for _ in range(52):
        power.append(mm(power[-1], T))
    counts = [0, 0]
    for t in range(5, 21):
        for l in range(1, t//2+1):
            U = ((2, 7), (5, 1))
            mark = lambda k: tuple(tuple(power[l][i][j]*U[i][j]**k for j in range(2))
                                   for i in range(2))
            J = mark(1)
            JT = tuple(zip(*J))
            for s in range(2*l, 2*t-1):
                if s == t:
                    continue
                lhs = trace_product([J, power[t-l]])**2
                mid = trace_product([J, power[s-2*l], JT])
                end = trace_product([mark(2), power[s-l]])
                z = trace_product([power[2*t-s]])
                assert lhs < mid*z
                if s == 2*l:
                    # With no bridge between them the marks share both endpoints.
                    zero((mid-end)/end)
                else:
                    assert mid < end
                counts[s > t] += 1
    return {"shortening_comparisons": counts[0], "lengthening_comparisons": counts[1]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 256
    tests = (grids, rows, spectra, moved_periods)
    print(json.dumps({f.__name__: f() for f in tests}, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("TransverseFaceBound", "SparseSlabSigns", "PlaquetteSourceEntropy")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
