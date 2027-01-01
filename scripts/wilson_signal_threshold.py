"""Finite identities, scalar rates and the gapless control in WILSON_SIGNAL_THRESHOLD.md."""
from fractions import Fraction as F
from math import comb
import json

import mpmath as mp

if not __debug__:
    raise RuntimeError('Run without -O for the checks')

mp.mp.dps = 70


def stencil():
    count = 0
    for n in range(1, 65):
        # The two factors of the reflected pairing have opposite shifts.
        a = [(-1)**i*comb(n, i) for i in range(n+1)]
        b = [(-1 if (n+j) % 2 else 1)*comb(2*n, j) for j in range(2*n+1)]
        assert sum(b) == 0 and sum(map(abs, b)) == 4**n
        for j in range(-n, n+1):
            v = sum(a[i]*a[i+j] for i in range(n+1) if 0 <= i+j <= n)
            assert v == b[n+j]
            count += 1
        for z in (F(1, 2), F(2, 3), F(7, 5), F(1)):
            assert sum(c*z**(i-n) for i, c in enumerate(b)) == (2-z-1/z)**n
    return count


def rates():
    base = mp.exp(-mp.pi/2)/2
    results = []
    for a in map(mp.mpf, ['0', '0.0001', '0.01', '0.1', '0.25', '0.5', '1', '2', '5']):
        def f(x):
            return mp.exp(-mp.sqrt(x*x+a*a))*mp.sin(x/2)**2

        lo, hi = mp.pi/2, mp.pi
        for _ in range(195):
            x = (lo+hi)/2
            if mp.cot(x/2) > x/mp.sqrt(x*x+a*a):
                lo = x
            else:
                hi = x
        x = (lo+hi)/2
        maximum = f(x)
        delta = mp.log(base/maximum)
        assert all(f(j*mp.pi/80) <= maximum+mp.mpf('1e-55') for j in range(321))
        assert a*a >= (mp.pi+delta)*delta - mp.mpf('1e-55')
        if a:
            assert delta > 0
        else:
            assert abs(delta) < mp.mpf('1.e-60')
        results.append([float(a), float(x), float(maximum)])
    return results


def control():
    # For d^3p/(2*pi*L^2*|p|) in the radius L=2 ball, the first
    # component conditional on radius r is uniform on [-r,r].
    # Integrate the heat factor in r before numerical quadrature in x.
    L = mp.mpf(2)
    base = mp.exp(-mp.pi/2)/2
    result = []
    for n in (1, 4, 16, 64, 256, 1024):
        def integrand(x):
            weight = mp.exp(-x)*mp.sin(x/2)**2/base
            return weight**n*(-mp.expm1(-n*(L-x)))

        ratio = (2/(n*L**2))*mp.quad(integrand, [0, mp.pi/2, L])
        root = base*ratio**(mp.mpf(1)/n)
        assert 0 < ratio < 1
        if result:
            assert root > result[-1][1]
        result.append([n, float(root), float(n**1.5*ratio)])
    assert abs(result[-1][-1] - mp.sqrt(2*mp.pi)/2) < mp.mpf('0.002')
    return result


def strict_cut():
    from cmath import exp as cexp
    from math import cos, exp, pi, sin

    differences = phases = 0
    base = exp(-pi/2)/2
    for n in range(1, 13):
        for L in range(1, 11):
            d = (L+F(n, 2))**2 + F(n, 4)
            assert 2**n*d == sum(comb(n, j)*(L+j)**2 for j in range(n+1))
            if (L, n) == (1, 2):
                assert 1-1/(20*d) == F(89, 90)
            for z in (F(1, 7), F(1, 2), F(1), F(5, 4), F(2)):
                delta = sum((-1)**j*comb(n, j)*z**(L+j) for j in range(n+1))
                assert delta == z**L*(1-z)**n
                assert abs(delta) <= (z**L if z <= 1 else z**(L+n))
                differences += 1
            for i in range(-256, 257):
                x = i*pi/64
                Z = -cexp(2j*x)
                total = sum((-1)**(L+j)*comb(n, j)*cexp(2j*x*(L+j))
                            for j in range(n+1)) / 2**n
                assert abs(total-Z**L*((1+Z)/2)**n) < 1e-12
                assert 1-total.real <= 2*float(d)*cos(x)**2 + 1e-12
                assert cos(x)**2 <= 5*(1-exp(-abs(x))*sin(x/2)**2/base) + 1e-12
                phases += 1
    return {'exact_differences': differences, 'phases': phases,
            'single_cut_factor': '89/90', 'single_cut_upper': base*89/90}


if __name__ == '__main__':
    print(json.dumps({
        'stencil_coefficients': stencil(),
        'strict_cut': strict_cut(),
        'step_times_mass_optimal_momentum_and_rate': rates(),
        'gapless_order_root_scaled_ratio': control(),
        'scope': 'Finite stencil checks and scalar examples. No strict Wilson rate is assumed.'
    }, sort_keys=True, indent=2))
