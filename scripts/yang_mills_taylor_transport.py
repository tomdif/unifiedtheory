"""Validated high-order transport for a fixed Fourier connection.

For U'=Ua, U unitary, derivative norms obey B_0=1 and
B_{k+1}=sum_j binom(k,j) B_{k-j} G_j, where G_j >= sup |a^(j)|.
The degree-p Taylor step has operator error B_{p+1} h^(p+1)/(p+1)!.
Products of the nonunitary Taylor factors have error <= E/(1-E), E=sum eps.
Unlike an exponential product, their trace MUST NOT be used as the unitary
center in the sphere refinement. The returned trace interval encloses the
actual unitary transport and is a valid center for a subsequent PDE bound.
"""
from fractions import Fraction as F
from math import comb, factorial
import yang_mills_fourier_2d as a


def loop_enclosure(connection, subdivisions=16, order=10):
    if subdivisions < 1 or order < 1:
        raise ValueError('Positive subdivision count and Taylor order required')
    if any(t for vector in connection for poly in vector for _, _, t in poly):
        raise ValueError('Transport requires a fixed-time connection')
    derivative_bounds, local_errors = [], []
    h = F(1, subdivisions)
    for axis in range(2):
        vector = connection[axis]
        gs = []
        for _ in range(order+1):
            gs.append(a.vbound(vector))
            vector = [a.derivative(p, axis) for p in vector]
        bs = [F(1)]
        for k in range(order+1):
            bs.append(sum(F(comb(k, j))*bs[k-j]*gs[j] for j in range(k+1)))
        local_errors.append(bs[order+1]*h**(order+1)/factorial(order+1))
        derivative_bounds.append(list(map(str, gs)))
    error_sum = 2*subdivisions*sum(local_errors)
    if error_sum >= 1:
        raise ValueError('Taylor product error majorant requires E < 1')
    error = error_sum/(1-error_sum)
    product = [a.IV(1), a.IV(0), a.IV(0), a.IV(0)]
    for edge in range(4):
        axis, sign = edge % 2, 1 if edge < 2 else -1
        for index in range(subdivisions):
            s = F(index, subdivisions)
            x, y = [(s, F(0)), (F(1), s), (1-s, F(1)), (F(0), 1-s)][edge]
            trig_cache = {}
            generators = [[a.IV(0) for _ in range(4)] for _ in range(order)]
            for component, poly in enumerate(connection[axis]):
                for (kx, ky, _), (re, im) in poly.items():
                    angle = kx*x+ky*y
                    if angle not in trig_cache:
                        trig_cache[angle] = (a.trig(angle, False), a.trig(angle, True))
                    cosine, sine = trig_cache[angle]
                    wr, wi = sign*re, sign*im
                    frequency = sign*(kx if axis == 0 else ky)
                    for j in range(order):
                        generators[j][component+1] += (a.IV(wr)*cosine-a.IV(wi)*sine)*F(1, factorial(j))
                        wr, wi = -frequency*wi, frequency*wr
            coefficients = [[a.IV(1), a.IV(0), a.IV(0), a.IV(0)]]
            for k in range(order):
                terms = [a.qmul(coefficients[k-j], generators[j]) for j in range(k+1)]
                coefficients.append([sum((term[c] for term in terms), a.IV(0))*F(1, k+1)
                                     for c in range(4)])
            step = [sum((coefficients[j][c]*h**j for j in range(order+1)), a.IV(0))
                    for c in range(4)]
            product = a.qmul(product, step)
    lo, hi = product[0].bounds()
    return {'polynomial_product': (lo, hi),
            'trace': (max(F(-1), lo-error), min(F(1), hi+error)),
            'operator_path_error': error, 'trace_path_error': error,
            'derivative_bounds': derivative_bounds, 'order': order,
            'subdivisions_per_side': subdivisions}
