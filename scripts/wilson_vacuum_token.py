"""Finite checks for the flat push, real pressure comparison and signed slab bound."""
import cmath
import json
from fractions import Fraction as Q
from itertools import product
from math import cos, exp, log, pi, sin

if not __debug__:
    raise RuntimeError("Run without -O to enable the checks.")


def gamma_checks():
    assert Q(8, 7)**3 < Q(5, 4)**2
    assert 4*log(4/3)+6*log(8/7) < 2
    assert 4*(Q(15, 4)*32**2+Q(3, 2)*64)+6*(32**2+64) == 22272
    assert 32*Q(1, 256) == Q(1, 8)
    # Uniform angles on the three-sphere with the sin^2 Jacobian.
    n = 4096
    grid = [(1-cos(pi*i/n), 2*sin(pi*i/n)**2/n) for i in range(n)]
    count = 0
    for t in (1e-4, .2, 1, 8, 50, 500, 5000):
        rho = [(t*x, w*exp(-t*x)) for x, w in grid]
        z = sum(w for _, w in rho)
        for k, cap in ((1, 1.5), (2, 3.75)):
            assert sum(y**k*w for y, w in rho)/z < cap
        for j in range(32):
            u = cmath.exp(2j*pi*j/32)/8
            ratio = sum(w*cmath.exp(-u*y) for y, w in rho if w)/z
            assert abs(ratio-1) <= (8/7)**1.5-1
            # Compare the product of token factors to the logarithmic change.
            for m, free in ((4, 17), (8, 7)):
                step = cmath.sqrt(1+u)**(-3)
                raw = ratio**(-m)*step**free
                shift = -m*cmath.log(ratio)-1.5*free*cmath.log(1+u)
                assert abs(raw-cmath.exp(shift)) < 1e-11
                count += 1
    return count


def pressure_checks():
    checks = 0
    # Reference log integrals at -h,0,h. Upper bounds at the endpoints
    # may be strict in the larger box, with a different central loss.
    for v, k, loss, slack1, slack2 in product(
            (2, 4, 16), (Q(1, 4), Q(2)), (0, Q(1, 4)), (0, Q(1, 8)), (0, Q(1, 8))):
        a, b, c = 2*k+3, -k, 3*k-1
        t = a+c-2*b
        x, y, z = a-slack1, b-loss, c-slack2
        assert v*(x+z-2*y) <= v*(t+2*loss)
        checks += 1
    for length in (1, 8, 32):
        volume = [3**(4*i) for i in range(length+1)]
        token = [Q(2*v, 3) for v in volume[1:]]
        marks = [Q(v, 5) for v in volume[:-1]]
        value = Q(0)
        for i in reversed(range(length)):
            value += token[i]-marks[i]
        assert value == sum(token)-sum(marks)
        assert sum(volume) < Q(81, 80)*volume[-1]
        checks += 1
    return checks


def slabs():
    checks = 0
    for n in (16, 32, 128):
        for width in (1, 2, n//4, n//2-1):
            for a, b in product((.5, .91, 1.), repeat=2):
                marks = [complex((-1)**i, i/width) for i in range(width)]
                amp = sum(z*a**i*b**(width-1-i) for i, z in enumerate(marks))
                actual = abs(amp)**2*b**(n-2*width)
                positive = a <= b
                base = b if positive else a
                cost = 1 if positive else (b/a)**(n-2*width)
                cap = width*sum(abs(z)**2 for z in marks)*base**(n-2)*cost
                assert actual <= cap*(1+1e-12)
                if not positive:
                    u = log(a/b)
                    for i in range(width):
                        assert abs((a**(2*i)*b**(n-2-2*i)/a**(n-2))
                                   - exp(-(n-2-2*i)*u)) <= 1e-12
                checks += 1
    return checks


if __name__ == "__main__":
    print(json.dumps(dict(token_checks=gamma_checks(), pressure_checks=pressure_checks(),
                          signed_slab_checks=slabs()), sort_keys=True, indent=2))
