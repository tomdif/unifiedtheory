"""Exact checks for the block selection and Wilson rounding bounds.

The supplied matrices are small algebraic tests. No refining Wilson
partition function is evaluated here.
"""
from fractions import Fraction as F
from math import ceil
import json

TOL = F(1, 100000)


def plus(a, b, scale=1):
    return [[x+scale*y for x, y in zip(row, col)] for row, col in zip(a, b)]


def scale(a, c):
    return [[c*x for x in row] for row in a]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def times(a, b):
    cols = list(zip(*b))
    return [[dot(x, y) for y in cols] for x in a]


def tr(a):
    return sum(r[i] for i, r in enumerate(a))


def inner(a, b):
    return sum(dot(x, y) for x, y in zip(a, b))


def power(a, n):
    b = [[F(i == j) for j in range(len(a))] for i in range(len(a))]
    while n:
        if n % 2:
            b = times(b, a)
        n //= 2
        if n:
            a = times(a, a)
    return b


def add_all(matrices):
    a = matrices[0]
    for b in matrices[1:]:
        a = plus(a, b)
    return a


def select(terms, error_minus_target):
    # This simulates the prefix contractions by summing explicit subfamilies.
    while len(terms) > 1:
        i = len(terms)//2
        left, right = terms[:i], terms[i:]
        a, b = add_all(left), add_all(right)
        if not tr(a):
            terms = right
        elif not tr(b) or inner(error_minus_target, a)*tr(b) <= inner(error_minus_target, b)*tr(a):
            terms = left
        else:
            terms = right
    assert tr(terms[0]) > 0
    return scale(terms[0], 1/tr(terms[0]))


def check_example(columns, s, k):
    assert s % 2 == 1
    atoms = [[[F(x*y) for x in v] for y in v] for v in columns]
    transfer = add_all(atoms)
    half = power(transfer, (s-1)//2)
    terms = [times(half, times(a, half)) for a in atoms]
    block = add_all(terms)
    assert block == power(transfer, s)
    target = scale(block, 1/tr(block))
    purity = inner(target, target)
    total = scale(target, 0)
    error = total
    for step in range(1, k+1):
        direction = plus(error, target, -1)
        chosen = select(terms, direction)
        assert inner(chosen, chosen) == 1
        assert inner(direction, chosen) <= inner(direction, target)
        total = plus(total, chosen)
        last = inner(error, error)
        error = plus(total, target, -step)
        assert inner(error, error) <= last + 1-purity
        assert inner(error, error) <= step*(1-purity)
    estimate = scale(total, tr(block)/k)
    delta2 = inner(error, error)/(k*purity)**2
    assert delta2 <= (1-purity)/(k*purity**2)
    tested, noncommuting, max_error = 0, False, F(0)
    for h in [2, 3, 4, 5]:
        if 4*h*h*delta2 > 1:
            continue
        for r in range(s):
            extra = power(transfer, r)
            want = tr(power(transfer, s*h+r))
            got = tr(times(power(estimate, h), extra))
            relative = abs(got/want - 1)
            assert relative**2 <= 4*h*h*delta2
            noncommuting |= times(estimate, extra) != times(extra, estimate)
            max_error = max(relative, max_error)
            tested += 1
    assert tested == 4*s
    return dict(block_ticks=s, terms=k, dimension=len(transfer), clocks=tested,
                noncommuting_residual=noncommuting, squared_discrepancy=str(delta2),
                max_relative_error=str(max_error))


def taylor_order(b, side, last):
    # Powers of two bound the Poisson tail, including all 6 S last faces.
    n = 6*side**3*last*TOL.denominator
    degree = ceil(4*b) + (n-1).bit_length() - 1
    assert F(6*side**3*last, 2**(degree+1-ceil(4*b))) <= TOL
    return degree


def main():
    if not __debug__:
        raise RuntimeError('The verifier needs Python assertions enabled')
    assert (1-TOL)**3/(1+TOL) >= F(9999, 10000)
    assert F(9496, 10000)*F(9999, 10000)**2 > F(9494, 10000)
    assert F(9494, 10000)*(1+F(52, 1000)+F(52, 1000)**2/2) > 1
    examples = []
    for columns in (
        [(1, 0), (0, 2), (1, -1), (0, 0), (1, 1), (1, 2)],
        [(2, 0, 0), (1, 2, 0), (1, -1, 1), (0, -1, 2), (1, 0, -1)],
        [(0, 0, 0), (1, -1, 2), (1, -2, 1), (2, -3, 3)],
        [(1, -1), (0, 0), (2, -2)],
    ):
        for s in [1, 3, 5]:
            examples.append(check_example(columns, s, 127))
    assert sum(x["noncommuting_residual"] for x in examples) >= 4
    assert any(x["squared_discrepancy"] == "0" for x in examples)
    degrees = [dict(b=str(b), side=L, t_max=L, degree=taylor_order(b, L, L))
               for b, L in [(F(1, 8), 8), (F(10), 25600), (F(123, 4), 2**20)]]
    print(json.dumps(dict(scope="Algebra tests only. No physical crossing tested.",
                          tolerance=str(TOL), total_clocks=sum(x["clocks"] for x in examples),
                          taylor_examples=degrees, matrix_tests=examples), indent=2))


if __name__ == "__main__":
    main()
