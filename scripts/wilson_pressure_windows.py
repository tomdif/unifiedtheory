#!/usr/bin/env python3
"""Exact finite checks for WILSON_PRESSURE_WINDOWS.md.

The data below exercise the scalar inequalities. The synthetic pressure
sequences make no claim to be Wilson partition functions.
"""
from fractions import Fraction as Q
import json

if not __debug__:
    raise RuntimeError("Use the regular interpreter to check inequalities")


def taper(j, length, strip):
    return min(Q(1), Q(max(0, min(j, length-j)-strip), strip))


def check_window(length, strip):
    assert 4*strip < length
    w = [taper(i, length, strip) for i in range(length+1)]
    assert w[0] == w[-1] == 0
    assert sum(w) >= length-4*strip
    assert all(abs(x-y) <= Q(1, strip) for x, y in zip(w, w[1:]))
    # Two alternating directions of motion and a nonzero end increment.
    delta = [Q((i*i+13*i+1) % 19, 23) for i in range(length+1)]
    z = [Q(0)]
    for i, step in enumerate(delta):
        z.append(z[-1]+(1 if i % 4 else -1)*step)
    shift = sum(u*(y-x) for u, x, y in zip(w, z, z[1:]))
    assert shift == sum((x-y)*v for x, y, v in zip(w, w[1:], z[1:]))
    assert abs(shift) <= sum(map(abs, z[1:-1]))/strip
    assert sum(abs(y-x) for x, y in zip(z, z[1:])) <= (
        2*sum(delta)-z[-1]+z[0])
    # All shifted windows of an arbitrary finite nonnegative sequence.
    # Extend with zeros. The tail recurrence includes the last term.
    a = [Q((7*i+3) % 11, 13) for i in range(3*length)]
    a[2*length] = Q(2*length)
    b = [Q(0)]*(len(a)+1)
    for j in reversed(range(len(a))):
        b[j] = a[j]+b[j+1]/16
    cap = max(sum(a[j:j+length]) for j in range(len(a)))
    assert sum(b[:length]) <= Q(16, 15)*cap
    shifted = sum(sum(a[r:r+length])*Q(1, 16)**r for r in range(len(a)))
    assert shifted == sum(b[:length])
    return 1


def main():
    old = Q(45, 136)
    new = Q(15, 16)
    assert new/old == Q(17, 6)
    rows = []
    for d, bound, sigma in [(Q(0), Q(9, 10), Q(1, 200)),
                             (Q(1, 2), Q(2, 5), Q(1, 50))]:
        threshold = new*(1-d)
        margin = (1-4*sigma)*(1-d)-Q(16, 15)*bound
        assert 0 < bound < threshold and margin > 0
        rows.append(dict(width_exponent=str(d), strict_threshold=str(threshold),
                         example_bound=str(bound), strip_fraction=str(sigma),
                         slope_margin=str(margin)))
    tests = sum(check_window(length, strip)
                for length in (9, 16, 25, 40, 57, 72, 101)
                for strip in range(1, (length-1)//4+1))
    # At most one square in an interval ending at n of length floor(sqrt(n)).
    # For k^2 <= n < (k+1)^2 the last two squares differ by 2*k-1.
    for k in range(2, 1001):
        assert k*k-(k-1)**2 > k
    print(json.dumps(dict(previous=str(old), pointwise_strict=str(new),
                          factor=str(new/old), finite_windows=tests,
                          examples=rows), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
