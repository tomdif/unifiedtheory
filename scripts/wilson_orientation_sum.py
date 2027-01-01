"""Finite checks for WILSON_ORIENTATION_SUM.md."""
from fractions import Fraction as Q
from math import cos, exp, pi
import cmath
import json

if not __debug__:
    raise RuntimeError("Run without -O for the checks")


def fejer(n, x):
    total = sum(cmath.exp(1j*k*x) for k in range(n))
    return abs(total)**2/n


def check_grid():
    counts = phases = increments = 0
    for m in range(1, 65):
        histogram = [0]*(2*m-1)
        for j in range(m):
            for k in range(m):
                histogram[m-1+k-j] += 1
        for r in range(1-m, m):
            assert histogram[m-1+r] == m-abs(r)
            counts += 1
        for x in [-pi, -1.5, -.7, 0, .2, .75, 1.3]:
            series = 1+2*sum((1-r/m)*cos(r*x) for r in range(1, m))
            assert abs(fejer(m, x)-series) < 1e-10
            phases += 1
        for y in [0, .1/m, .3/m, .5/m]:
            for x in [y, y/2, 0, -y]:
                for k in [m, 2*m]:
                    assert fejer(k, x) >= .75*m
                q = sum(2*(1-r/(2*m)-max(0, 1-r/m))*exp(-(r-.5)*y)
                        for r in range(1, 2*m))
                for i in range(4):
                    v = q*fejer(m, x)**(3-i)*fejer(2*m, x)**i
                    assert v >= .1*m**4
                    increments += 1
    assert Q(1, 4)*Q(3, 4)**3 > Q(1, 10)
    return dict(pair_counts=counts, fejer_identities=phases, increment_bounds=increments)


def exact_tests():
    witnesses = dyadics = 0
    for j in range(1, 61):
        x = Q(j, 61)
        for k in range(-30, 31):
            c = Q(k, 30)
            assert 1+x*x-2*x*c >= (1-x)**2 > 0
            witnesses += 1
    for j in range(1, 1025):
        y = Q(j, 2048)
        m = 1
        while 4*m*y <= 1:
            m *= 2
        assert y**-4 <= 256*m**4 and y <= Q(1, 2*m)
        dyadics += 1
    for r in range(1, 101):
        assert (2*r+1)**4-(2*r-1)**4 == 64*r**3+16*r <= 80*r**3
    # The angular average of (1+u²)², u uniform on [-1,1].
    assert (1+Q(2, 3)+Q(1, 5))/24 == Q(7, 90)
    # Normalized test density 6 y^5 on (0,1). The inverse fourth moment is 3.
    assert Q(6, 6-4) == 3
    # Single-band lower bound r^3 E[e^(−(r−1/2)y)] ≥ exp(−1)/r^3.
    # With the extra exp(r/10), every integer r≥1000 gives a term above 1.
    assert exp(99) > 1000**3 and Q(1, 10) > Q(3, 1000)
    return dict(swap_witnesses=witnesses, dyadic_coverage=dyadics,
                scalar_leading_rational='7/90', test_inverse_fourth=3)


if __name__ == '__main__':
    print(json.dumps(dict(grid=check_grid(), exact=exact_tests()), indent=2, sort_keys=True))
