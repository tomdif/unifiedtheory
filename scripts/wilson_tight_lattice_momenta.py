"""Integer tests for WilsonTightLatticeMomenta.

Use a finite nearest-neighbor spin model to check both wall identifications
and the two fundamental domains. No toy-model bound enters the Wilson proof.
"""
import argparse
import json
from functools import lru_cache
from math import gcd
from pathlib import Path


if not __debug__:
    raise RuntimeError("Enable assertions")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_tight_lattice_momenta.json"


def rotate(x, a, width):
    a %= width
    return ((x << a) | (x >> (width-a))) & ((1 << width)-1)


def multiply(left, right):
    cols = tuple(zip(*right))
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in cols)
                 for row in left)


def trace_shift(matrix, a, width):
    return sum(row[rotate(i, a, width)] for i, row in enumerate(matrix))


@lru_cache(None)
def matrix(n, kind):
    # Bond weight 4 for equal spins and 1 otherwise. Axial rows include
    # the outgoing spatial edge. A diagonal row has two forward neighbors.
    states = range(1 << n)
    def bond(x, y):
        return 4**(n-bin(x ^ y).count('1'))
    axis = tuple(tuple(bond(x, y)*bond(x, rotate(x, 1, n))
                       for y in states) for x in states)
    if kind == 'axis':
        return axis
    strip = tuple(tuple(bond(x, y)*bond(rotate(x, 1, n), y)
                        for y in states) for x in states)
    if kind == 'strip':
        return strip
    assert kind == 'pair'
    return multiply(strip, tuple(zip(*strip)))


@lru_cache(None)
def power(n, kind, k):
    if k == 0:
        return tuple(tuple(int(i == j) for i in range(1 << n))
                     for j in range(1 << n))
    return multiply(power(n, kind, k-1), matrix(n, kind))


def exact_tori():
    counts = dict(even=0, odd=0, negative=0, fractional=0)
    examples = {}
    for n in range(2, 6):
        for m in range(1, 6):
            if n % m:
                continue
            for ell in range(1, 6):
                if gcd(ell, m) != 1:
                    continue
                A = pow(ell, -1, m)
                B = (1-A*ell)//m
                assert A*ell+B*m == 1
                for a in range(-5, 6):
                    if not a or a % ell:
                        continue
                    t = (n//m)*ell-a
                    b = (a//ell)*m
                    x = t-a
                    u = n-b
                    L = m*t
                    if min(x, t, u, L) < 2 or max(x, L) > 5:
                        continue
                    H = n//m
                    H1 = H-2*(a//ell)
                    assert H1 > 0 and H1 % 2 == H % 2
                    D = A*t
                    D1 = A*(t-a)-B*b
                    assert D-H//2 == D1-H1//2
                    assert H*L == n*t and H1*L == x*u
                    for height, closing, width, tick, shift in (
                            (H, D, n, t, a), (H1, D1, x, u, -b)):
                        axial = trace_shift(power(width, 'axis', tick), shift, width)
                        diag = trace_shift(power(L, 'strip', height), closing, L)
                        pair = power(L, 'pair', height//2)
                        if height % 2:
                            pair = multiply(pair, matrix(L, 'strip'))
                        polar = trace_shift(pair, closing-height//2, L)
                        assert axial == diag == polar, (n, ell, m, a, height)
                        counts['odd' if height % 2 else 'even'] += 1
                        counts['negative'] += int(shift < 0)
                        counts['fractional'] += int(m > 1)
                        examples[str(height % 2)] = dict(width=width, time=tick,
                            shift=shift, diagonal_height=height, diagonal_width=L,
                            trace=axial, residual_closing=closing-height//2)
    assert min(counts.values()) > 0
    return counts, examples


def loops():
    count = 0
    for m in range(4, 85):
        for step in (1, 2, 3, 8, 157, 8129):
            for extra in range(19):
                d2 = 100*m**4+extra
                n = 2*step*d2
                i = (d2-m*(m+1))*pow((m+1)**2, -1, m*m) % (m*m)
                j, rem = divmod(d2-(m+1)**2*i-m*(m+1), m*m)
                assert not rem and j >= 0
                x = n-2*i*(m+1)*step
                assert x % (2*m) == 0
                y = (m+1)*(x//m)-2*step*(m+1)
                assert y-2*j*step*m == n
                assert 2*x >= n and y <= 2*n
                assert 2*(i+j)*step*(m+1)*m*m <= n*(m+1)
                count += 1
    return count


def width_changes():
    count = 0
    signs = set()
    for L in (2, 6, 24, 120):
        M = L*L
        for n0 in range(71):
            for j in range(1, 25):
                K = (10**3+j)*L**3
                n = 2*(30*K*K+n0*56017)
                b = ((n-4*K+4*K*L)//(8*K*L))*(2*L)+1
                a = ((b+L//2)//L)*L
                r = (n//2)*pow(b, -1, 2*L) % (2*L)
                u = 2*b*r
                target = u + ((n-u+2*b*L)//(4*b*L))*(4*b*L)
                assert target % (2*b) == 0 and (target-n) % (4*L) == 0
                assert abs(target-n) <= 4*L*b
                B, rem = divmod((target-n)//(4*L), M)
                c = L*B
                signs.add((c > 0)-(c < 0))
                assert abs(c) <= b//L+L
                x = n
                for k, shift in ((M, a+c), (-M, a), (rem, a+L), (-rem, a)):
                    assert shift % L == 0 and shift > 0
                    for ell in (1, 2, L):
                        assert ell*((ell*x-2*shift)//ell-2*(shift//ell)) == ell*x-4*shift
                        assert x+4*k*shift == x+4*(k*ell)*(shift//ell)
                    x += 4*k*shift
                    assert abs(x-n) <= 20*M*b
                assert x == target and abs(n-4*b*K) <= 4*L*K
                count += 1
    assert {-1, 1}.issubset(signs)
    return count


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    counts, examples = exact_tori()
    data = dict(toy_spin_tori=counts, toy_examples=examples,
                integer_loops=loops(), width_comparisons=width_changes())
    record = json.dumps(data, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    else:
        assert record == OUT.read_text()
    print(record, end="")


if __name__ == "__main__":
    main()
