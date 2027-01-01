"""Exact finite checks for the residual pressure shift test."""
import argparse
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')


def shell_bounds():
    n = 1 << 16
    s = F(1, 128 * n)
    assert (n - 1) * s < F(1, 128)
    assert sum(n - abs(k) for k in range(1 - n, n)) == n**2
    shells = 0
    harmonic = F()
    for i in range(16):
        lo, hi = 1 << i, 1 << (i + 1)
        harmonic += F(hi - lo, lo)
        for k in range(lo, hi):
            assert (2*k + 1)**2 - (2*k - 1)**2 == 8*k
            shells += 8*k
    assert shells + 1 == (2*n - 1)**2 and harmonic == 16
    short = (1 + 8*harmonic) / (s*n*n)
    stated = F(137, 512)
    assert short <= stated
    eps = 4*F(1, 128)/(1 - F(1, 128))
    lower = 1 + eps - 8*eps
    assert lower == F(99, 127)
    margin = 2*lower - 1 - stated
    assert margin > F(1, 4)
    return dict(points_per_draw=n, shift_tick=str(s), shell_points=shells,
                harmonic_bound=str(harmonic), short_bound=str(short),
                axis_lower=str(lower), stated_margin=str(margin))


def geometry():
    # Clear denominators for several differences at once on each smaller grid.
    examples = 0
    clearances = []
    for n in (2, 3, 5, 8):
        s = F(1, 128*n)
        diffs = [k*s for k in range(1, n)]
        factors = [a for d in diffs for a in
                   (1/d, 1/(1+d), d/(1-d*d), 4/(1-d*d))]
        width = lcm(*(a.denominator for a in factors))
        clearances.append(str(width))
        for d in diffs:
            q, m = width/d, width/(1+d)
            u, v = (1+d)/2, (1-d)/2
            r = v/2
            assert all(a.denominator == 1 for a in (q, m, m/(1-d), m/r))
            assert (u+v, u-v) == (1, d)
            assert (m, m*d-width) == (m, -m)
            assert (v+v, v-v) == (1-d, 0)
            assert (m - m/(1-d)*(1-d), -m) == (0, -m)
            assert (m - m/r*r, -m - m/r*r) == (0, -2*m)
            assert 2*u*m == width
            assert 2*v*m == (1-d)*m
            assert 2*r*m == r*(2*m)
            h = (u-v)/(v-r)
            first = (m/width)/(1-d)
            reference = 2*(m/width)/r
            assert first == 1/(1-d*d) and reference == 8*first
            assert (1+h)*first - h*reference >= F(99, 127)
            for y in (F(), d/2, d, -d):
                # Replace (p,v,w) by (p,qp-v,w). The determinant changes sign.
                assert q*d == width
                assert (q*s)*d*width == s*width**2
                assert ((q*s)/width)/d == s/d**2
                assert abs(q*y) <= width
                examples += 1
    return dict(geometries=examples, common_widths=clearances)


def fourier():
    # Real even arrays on the group (Z/4)^2. All cosine values are integral.
    cos = lambda k: (1, 0, -1, 0)[k % 4]
    pairs = [(i, j) for i in range(4) for j in range(4)]
    f = {(i, j): 3 + cos(i) - 2*cos(j) + 7*cos(i)*cos(j) for i, j in pairs}
    g = {(i, j): 5 - 4*cos(i) + cos(j) - 3*cos(i)*cos(j) for i, j in pairs}

    def coeff(arr, a, b):
        return F(sum(v*cos(i*a+j*b) for (i, j), v in arr.items()), 16)

    checks = 0
    for n in range(2, 8):
        w = [F(sum(1 for i in range(n) for j in range(n) if (i-j) % 4 == k),
               n*n) for k in range(4)]
        a = [sum(w[k]*cos(k*r) for k in range(4)) for r in range(4)]
        assert all(0 <= x <= 1 for x in a)
        lhs = sum(w[i]*w[j]*(g[i, j]-f[i, 0]-f[0, j]+f[0, 0]) for i, j in pairs)
        rhs = sum(a[i]*a[j]*(coeff(g, i, j)-coeff(f, i, j))
                  + (1-a[i])*(1-a[j])*coeff(f, i, j) for i, j in pairs)
        assert lhs == rhs
        checks += 1
    # Two-state exchange control at thermal powers 2 and 8.
    r = F(3, 4)
    ratio = (1 - r**4)/(1 - r**16)
    assert 0 < ratio < 1
    return dict(fourier_identities=checks, negative_sign_ratio=str(ratio))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    output = json.dumps(dict(shells=shell_bounds(), geometry=geometry(), signs=fourier()),
                        sort_keys=True, indent=2) + '\n'
    if args.write:
        path = Path(__file__).resolve().parents[1]/'data'/'wilson_residual_test.json'
        path.write_text(output, encoding='utf-8')
    print(output, end='')


if __name__ == '__main__':
    main()
