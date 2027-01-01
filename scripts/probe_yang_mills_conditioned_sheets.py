"""Finite checks of quaternion, infrared and angular estimates on Wilson sheets."""

from itertools import product
from math import acos, cos, exp, expm1, factorial, isclose, log, pi, sin, sqrt
from random import Random


def mul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def star(q):
    return (q[0], -q[1], -q[2], -q[3])


def unit(rng):
    q = [rng.gauss(0, 1) for _ in range(4)]
    norm = sqrt(sum(v*v for v in q))
    return tuple(v/norm for v in q)


def adj(q, v):
    return mul(mul(q, v), star(q))


def source(left, right, transport):
    out = adj(transport, (0, *right[1:]))
    return sum(left[k]*out[k] for k in range(1, 4))


def geometry_checks():
    rng = Random(44291)
    axis = (0, 1, 0, 0)
    delta = pi/4
    for length in (4, 16, 60, 256):
        bond = (cos(delta/length), sin(delta/length), 0, 0)
        loop = (1, 0, 0, 0)
        for _ in range(length):
            loop = mul(loop, bond)
        assert isclose(loop[1], sin(delta), abs_tol=1e-13)
        scalar = sqrt(5-4*cos(delta/length))
        assert scalar-1 <= (delta/length)**2+1e-15
        for _ in range(40):
            s = mul(unit(rng), unit(rng))
            left, right = unit(rng), unit(rng)
            obs = source(loop, loop, s)
            transformed = source(adj(left, loop), adj(right, loop),
                                 mul(mul(left, s), star(right)))
            assert isclose(obs, transformed, abs_tol=2e-13)
            assert isclose(obs, sin(delta)**2 * adj(s, axis)[1], abs_tol=2e-13)
            p, q, spin = unit(rng), unit(rng), unit(rng)
            image = mul(mul(p, spin), star(q))
            chord = sqrt(sum((u-v)**2 for u, v in zip(image, spin)))
            assert chord + 1e-13 >= 2*sin(abs(acos(p[0])-acos(q[0]))/2)
    # Exact fourth moment from the rotational orbit of a tetrahedral group.
    orbit = []
    for j in range(4):
        orbit.extend(tuple(sign if k == j else 0 for k in range(4))
                     for sign in (-1, 1))
    orbit.extend(tuple(x/2 for x in row) for row in product((-1, 1), repeat=4))
    values = [source(loop, loop, mul(s, u)) for s, u in product(orbit, repeat=2)]
    assert abs(sum(values)) < 1e-12
    assert isclose(sum(v*v for v in values)/len(values), 1/12, abs_tol=1e-13)
    connector = unit(rng)
    independent = [source(p, q, connector) for p, q in product(orbit, repeat=2)]
    assert abs(sum(independent)) < 1e-12
    assert isclose(sum(v*v for v in independent)/len(independent), 3/16, abs_tol=1e-13)
    print("Gauge transport, distributed twists, angular mismatch and both source variances passed.")


def infrared_checks():
    for n in (8, 16, 32, 64):
        lap = [4*sin(pi*k/n)**2 for k in range(n)]
        space = [lap[j]+lap[k] for j, k in product(range(n), repeat=2) if j or k]
        x_symbol = [sum(1/(w+v) for w in space)/n**2 for v in lap]
        assert max(x_symbol) < 1+log(n)
        assert sum(x_symbol)/n < 1
        for d in (1, 2, n//2):
            y_symbol = [0.0] + [
                4*sin(pi*j*d/n)**2/(lap[j]*n**2) for j in range(1, n)]
            assert max(y_symbol) <= d*d/n**2+1e-13
            assert isclose(sum(y_symbol)/n, d*(n-d)/n**3, abs_tol=1e-14)
    print("Space-time covariance trace and operator bounds passed through N=64.")


def radial_checks():
    # Scaled Bessel-free angular density from the exact S2 axis integral.
    for h in (0, 4, 48, 512, 4096):
        for center in (0.0, 0.02, 0.55, 1.57, 2.95, pi):
            vals = []
            count = 4096
            for j in range(count):
                theta = pi*(j+0.5)/count
                z = h*sin(theta)*sin(center)
                # exp(-z) sinh(z)/z is regular at zero.
                axis = -expm1(-2*z)/(2*z) if z > 0 else 1.0
                vals.append(sin(theta)**2 * exp(-2*h*sin((theta-center)/2)**2) * axis)
            integral = sum(vals)*pi/count
            assert max(vals)/integral < 2*sqrt(1+h)
    print("Exact radial density quadrature passed for central and tilted staples through h=4096.")


def thermal_trace_checks():
    # Noncommuting positive weights test both trace placements and bilateral Jensen.
    import numpy as np

    x = np.array([[1., 0.], [.8, .6], [0., 1.], [-.6, .8]])
    kinetic = np.exp(2*(x @ x.T))
    weight = np.diag([.8, 1.2, .7, .95])
    transfer = weight @ kinetic @ weight
    src = np.diag([1.0, -.8, .2, -.3])
    for period in (4, 7, 12):
        powers = [np.linalg.matrix_power(transfer, d) for d in range(period+1)]
        z = np.trace(powers[-1])
        f = src - np.trace(src @ powers[-1])/z * np.eye(len(x))
        b = weight @ powers[-2] @ weight
        corr = [np.trace(f @ p @ f @ powers[period-d])/z for d, p in enumerate(powers)]
        assert isclose(np.trace(b @ kinetic), z, rel_tol=1e-12)
        assert isclose(np.trace(b @ f @ f @ kinetic), corr[0]*z, rel_tol=1e-12)
        assert isclose(np.trace(b @ f @ kinetic @ f), corr[1]*z, rel_tol=1e-12)
        reverse_cost = np.trace(b @ kinetic @ f @ np.linalg.solve(kinetic, f @ kinetic))/z
        assert corr[0]**2 <= corr[1]*reverse_cost + 1e-11
        for d, c in enumerate(corr):
            assert c+1e-12 >= corr[0]*(corr[1]/corr[0])**min(d, period-d)
    print("Thermal trace identities and positive-time Jensen bounds passed on even and odd circles.")


def kinetic_shift_checks():
    # Positive power series for the original SU(2) one-link Bessel multipliers.
    def bessel(order, beta):
        term = (beta/2)**order / factorial(order)
        total = term
        k = 0
        while term > 1e-16*total:
            k += 1
            term *= (beta/2)**2/(k*(k+order))
            total += term
        return total

    for beta in (1, 4, 16, 64):
        values = [bessel(order, beta) for order in range(1, 54)]
        for j in range(51):
            assert values[j]/values[j+2] <= (1+2*(j+3)/beta)**2
            recurrence = 2*(j+2)/beta + values[j+2]/values[j+1]
            assert isclose(values[j]/values[j+1], recurrence, rel_tol=3e-14)
    print("One-link kinetic shifts passed for 51 consecutive SU(2) degrees.")


if __name__ == "__main__":
    geometry_checks()
    infrared_checks()
    radial_checks()
    thermal_trace_checks()
    kinetic_shift_checks()
