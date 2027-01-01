#!/usr/bin/env python3
"""Rational checks of the two-state example in WILSON_CYLINDER_REPEATS.md."""
from fractions import Fraction as F
from itertools import product
import json

I = (1, 0, 0, 1)


def mul(A, B):
    a, b, c, d = A
    x, y, z, w = B
    return (a*x+b*z, a*y+b*w, c*x+d*z, c*y+d*w)


def power(A, n):
    B = I
    while n:
        if n % 2:
            B = mul(B, A)
        n //= 2
        if n:
            A = mul(A, A)
    return B


def trace(A):
    return A[0]+A[3]


def det(A):
    return A[0]*A[3]-A[1]*A[2]


def loss(A, q):
    B = power(A, q)
    C = mul(B, A)
    return 1-trace(C)**2/(trace(B)*trace(mul(C, A)))


def require(prop):
    if not prop:
        raise ArithmeticError("Exact inequality failed")


def check(P, k, order):
    D, h, q = k**4, k**2, P//2
    s = 2*D
    x, a = 1-F(1, P*D), 1-F(1, k**order)
    T = ((1+x)/2, (1-x)/2, (1-x)/2, (1+x)/2)
    S = (T[0], a*T[1], a*T[2], a*a*T[3])
    require(all(a*a <= v/u <= 1 for u, v in zip(T, S)))
    A = mul(power(S, h), power(T, s-h))
    z = x**s
    require(A[0] >= T[0]**s and A[0]**2 >= z)
    require(det(A) == a**(2*h)*z)
    base, changed = loss(power(T, s), q), loss(A, q)
    require(base == z**q*(1-z)**2/((1+z**q)*(1+z**(q+2))))
    require(0 < changed <= a**(2*h*q))
    return dict(P=P, k=k, order=order, ordinary=float(base), changed=float(changed),
                upper=float(a**(2*h*q)))


if __name__ == "__main__":
    print(json.dumps([check(P, k, order) for P, k, order in
                      product((4, 8, 16), (2, 3, 4), (1, 2))], indent=2))
