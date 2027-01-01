"""Geometric weights, cone estimates and controls for WILSON_ODD_UPPER.md."""
from fractions import Fraction as Q
from math import cos, sinh, cosh, exp, expm1
import json

if not __debug__:
    raise RuntimeError('Run without -O for the checks')


def finite():
    count = 0
    for n in range(1, 26):
        assert (2*n+1)**3 - (2*n-1)**3 == 24*n*n + 2
        for w in (Q(1, 3), Q(2, 5), Q(4, 5), Q(16, 17)):
            # w = exp(-y/2). Two blocks of n translates at distance 2n+1.
            direct = sum(w**(2*(2*n+1+j-i)-1) for i in range(n) for j in range(n))
            formula = w**(2*n+3)*((1-w**(2*n))/(1-w**2))**2
            assert direct == formula
            assert w**3/(1-w**2)**2 * w**2/(1-w**2)**2 == w/(1/w-w)**4
            count += 1
    return count


def cone():
    count = 0
    for i in range(1, 65):
        t = i/64
        for j in range(1, 33):
            y = t*j/32
            p = sinh(t)/(cosh(t)-cos(y))
            long_sum = 2*exp(y/2)/expm1(t+y)
            deriv = 2*exp(t+1.5*y)/expm1(t+y)**2
            assert p >= 1/(2*t)
            assert long_sum*p**3*t**4 >= 1/32
            assert deriv*p**3*t**5 >= 1/64
            assert abs(deriv - exp(y/2)/(2*sinh((t+y)/2)**2)) < 1e-11*deriv
            for rate, c in ((1, 1), (0.5, 4)):
                envelope = exp(-1.5*y)/expm1(-y)**2 * exp(-rate*y)/expm1(-rate*y)**2
                assert y**4*envelope <= c
            count += 1
    return count


def control():
    # A scalar test of (8) from dν = 10y^9 dy on [0,1].
    # Its inverse fourth moment is 5/3. The N^(-8) lower bound is
    # obtained by keeping 0<y<1/N and lower bounding each of N^2 terms.
    import mpmath as mp
    mp.mp.dps = 45
    result = []
    for n in (1, 4, 16, 64, 256, 1024):
        def integrand(z):
            if not z:
                return mp.mpf(0)
            y = z/n
            ratio = mp.expm1(-z)/(n*mp.expm1(-y))
            return 10*z**9 * mp.exp(-z-mp.mpf('1.5')*y) * ratio**2

        points = [x for x in (0, 1, 4, 12, 48, 96) if x < n]+[n]
        ratio = mp.quad(integrand, points)
        assert ratio > mp.exp(-4)
        result.append([n, float(ratio)])
    limit = 10*mp.factorial(7)*(1-mp.mpf(2)/2**8+mp.mpf(1)/3**8)
    assert abs(result[-1][1]/limit-1) < mp.mpf('0.005')
    return result


if __name__ == '__main__':
    print(json.dumps({
        'block_checks': finite(), 'multiplier_checks': cone(),
        'gapless_scalar_order_and_N8_DN': control(),
        'scope': 'Finite identities and gapless scalar control, without a Wilson exponential bound.'
    }, indent=2, sort_keys=True))
