"""Exact and numerical checks of WILSON_STAPLE_RELAXATION.md."""
from fractions import Fraction as Q
from itertools import product
from math import exp, pi, sqrt
from random import Random
import json
import sympy as sp

if not __debug__:
    raise RuntimeError('Run without -O for the checks')


def multiply(x, y):
    a, b, c, d = x
    u, v, w, z = y
    return (a*u-b*v-c*w-d*z, a*v+b*u+c*z-d*w,
            a*w-b*z+c*u+d*v, a*z+b*w-c*v+d*u)


def conj(q):
    return (q[0], *(-x for x in q[1:]))


def norm2(q):
    return sum(x*x for x in q)


def rational_unit(rng):
    a, b, c = (rng.randint(-5, 5) for _ in range(3))
    s = a*a+b*b+c*c
    return tuple(Q(x, 1+s) for x in (1-s, 2*a, 2*b, 2*c))


def triangular():
    rng = Random(17071)
    identity = (1, 0, 0, 0)
    count = 0
    for _ in range(96):
        u = rational_unit(rng)
        prefix = rotated = power = identity
        for _ in range(3):
            z = rational_unit(rng)
            assert norm2(u) == norm2(z) == 1
            new = multiply(multiply(multiply(conj(prefix), u), prefix), z)
            assert norm2(new) == 1
            rotated = multiply(rotated, new)
            power = multiply(u, power)
            prefix = multiply(prefix, z)
            assert rotated == multiply(power, prefix)
            count += 1
    return count


def geometry():
    result = []
    for n in (3, 4, 5):
        # Infinite time in the proof. Keep the two exterior walls disjoint.
        side = (6, n, n, n)

        def step(x, d, k=1):
            return tuple((u + k*(i == d)) % side[i] for i, u in enumerate(x))

        def plaquette(x, i, j):
            return frozenset(((x, i), (step(x, i), j), (step(x, j), i), (x, j)))

        faces = [plaquette(x, i, j) for x in product(*map(range, side))
                 for i in range(4) for j in range(i+1, 4)]
        origin = (0, 0, 0, 0)
        edge = (origin, 1)
        paths = [plaquette(x, 0, 1) for x in (origin, step(origin, 0, -1))]
        private = (paths[0] | paths[1]) - {edge}
        assert len(private) == 6
        exterior = [face for face in faces if face not in paths]
        assert all(len(face & private) <= 1 for face in exterior)
        assert all(sum(e in face for face in exterior) == 5 for e in private)
        assert sum(edge in face for face in exterior) == 4
        result.append([n, len(faces), len(private)])
    return result


def barrier():
    d = sp.symbols('d')
    B = sp.Matrix(3, 4, lambda i, j: multiply(tuple(sp.symbols('x:4')),
                                             conj(tuple(int(j == k) for k in range(4))))[i+1])
    x = sp.Matrix(sp.symbols('x:4'))
    assert (B.T*B - (x.dot(x)*sp.eye(4)-x*x.T)).applyfunc(sp.expand) == sp.zeros(4)
    assert Q(1, 2)*(1+Q(15, 9)) == Q(4, 3)
    assert Q(3, 8)-Q(4, 3)*Q(3, 8)**2 == Q(3, 16)
    radical = d**2*(1-d/4+d**2/32)
    assert sp.expand(sp.diff(radical, d)-d*(2-3*d/4+d**2/8)) == 0
    assert radical.subs(d, 2) == Q(5, 2)
    assert (Q(7, 4)-Q(1, 6))**2 > Q(5, 2)
    points = 0
    for i in range(1, 65):
        D = Q(2*i, 64)
        for j in range(1, 64):
            s = Q(j, 64)
            R2 = D*D*s*(1-s)
            value = 0
            for w, l in ((s, D*(1-s)), (1-s, D*s)):
                arg = l**2 - (Q(1, 2)-D/16)*l*R2
                assert arg >= 0
                value += 2*float(w)*(sqrt(arg)+float(R2/12))
            bound = float(s*(1-s))*(4*float(D)*sqrt(1-D/4+D**2/32)+float(D**2/6))
            assert value <= bound+1e-12 and bound < 7/4
            points += 1
    assert exp(exp(1)/10) < 2
    assert 3*pi**2/11-7/4 > 0.94
    return {'scalar_samples': points, 'barrier': '7/4', 'endpoint_radical': '5/2'}


def discrete_bridge():
    # One symmetric cap-like generator on a finite product with coupled endpoints.
    K = sp.Matrix([[0, 1, 0], [Q(1, 2), 0, Q(1, 2)], [0, 1, 0]])
    K = (K+K.T)/2
    K = K / 2
    K += sp.diag(*(1-sum(K.row(i)) for i in range(3)))
    eye = sp.eye(3)
    jump = sp.kronecker_product(K, eye)+sp.kronecker_product(eye, K)
    L = jump-2*sp.eye(9)
    alpha = sp.Matrix([1, 4, 1, 3, 7, 2, 6, 5, 3])
    beta = sp.Matrix([2, 5, 1, 1, 3, 4, 7, 2, 2])
    numerator = sp.Matrix([1, -2, 2, -8, 5, 6, 3, 8, -2])
    F = [numerator[i]/beta[i] for i in range(9)]
    da, db, dn = L*alpha, -L*beta, -L*numerator
    derivative = sum(da[i]*beta[i]*F[i]**2 + alpha[i]*(2*dn[i]*F[i]-db[i]*F[i]**2)
                     for i in range(9))
    loss = sum(alpha[i]*beta[j]*jump[i,j]*(F[i]-F[j])**2
               for i, j in product(range(9), repeat=2))
    assert derivative == loss > 0
    return str(loss)


if __name__ == '__main__':
    print(json.dumps({'prefix_equalities': triangular(), 'plaquette_tests': geometry(),
                      'lift': barrier(), 'bridge_identity': discrete_bridge()},
                     sort_keys=True, indent=2))
