"""Exact acceleration of rational convolution, without numerical truncation.

Each input is put over one common denominator. The convolution then uses Python
integers; Fraction normalization happens only once per output coefficient.
Calling install() changes only the multiplication primitive in the existing
Fourier module. No support, degree, or small coefficient is discarded.
"""
from fractions import Fraction as F
from math import lcm
import random
import yang_mills_fourier_2d as algebra

REFERENCE_MUL = algebra.mul


def integer_mul(p, q):
    if not p or not q:
        return {}
    def integers(poly):
        denominator = lcm(*(F(v).denominator for pair in poly.values() for v in pair))
        return denominator, [(key, int(re*denominator), int(im*denominator))
                             for key, (re, im) in poly.items()]
    dp, pp = integers(p)
    dq, qq = integers(q)
    output = {}
    for (x, y, t), vr, vi in pp:
        for (xx, yy, tt), wr, wi in qq:
            key = x+xx, y+yy, t+tt
            re, im = output.get(key, (0, 0))
            output[key] = (re+vr*wr-vi*wi, im+vr*wi+vi*wr)
    denominator = dp*dq
    return {key: (F(re, denominator), F(im, denominator))
            for key, (re, im) in output.items() if re or im}


def cross_checks():
    rng = random.Random(8675309)
    cases = [({}, {}), ({(0, 0, 0): (F(1), F(0))}, {})]
    for size in (1, 3, 9, 25):
        for _ in range(5):
            pair = []
            for _ in range(2):
                pair.append({(rng.randrange(-3, 4), rng.randrange(-3, 4), rng.randrange(5)):
                             tuple(F(rng.randrange(-9, 10), rng.randrange(1, 31)) for _ in range(2))
                             for _ in range(size)})
            cases.append(tuple(pair))
    for p, q in cases:
        assert integer_mul(p, q) == REFERENCE_MUL(p, q)
    return len(cases)


def install():
    algebra.mul = integer_mul


if __name__ == '__main__':
    print('Exact convolution cross-checks:', cross_checks())
