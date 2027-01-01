"""Finite checks for WILSON_CUT_ROTATIONS.md, including accepted motions."""
from fractions import Fraction as Q
from itertools import product
import json
from math import exp, log, pi, sqrt

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O for the checks")


def weights():
    checks = 0
    for h, k, p, q in product(range(1, 8), repeat=4):
        m = min(h*h, k*k)
        L = max(Q(1), Q(p, q))
        assert m*Q(p, h) <= h*p
        assert m*Q(p, h) <= L*k*q
        checks += 1
    return checks


def curvature():
    """Sum the exact velocities of the whole periodic spatial cube."""
    records = []
    for n in [3, 4, 5]:
        sites = list(product(range(n), repeat=3))

        def step(x, axis):
            return tuple((u + (j == axis)) % n for j, u in enumerate(x))

        vel = {(x, i): (3*x[0]+7*x[1]+13*x[2]+5*i+1) % 17
               for x in sites for i in range(3)}
        total = sum(t*t for t in vel.values())
        budget = 0
        incidences = 0
        for x, i, j in product(sites, range(3), range(3)):
            if i >= j:
                continue
            face = (vel[x, i], vel[step(x, i), j], vel[step(x, j), i], vel[x, j])
            assert sum(face)**2 <= 4*sum(z*z for z in face)
            incidences += sum(z*z for z in face)
            budget += sum(face)**2
        assert incidences == 4*total
        assert budget + 2*total <= 18*total
        records.append([n, len(vel), budget + 2*total, 18*total])
    return records


def path_flips():
    """Check inversion, the group law and the endpoint flip on SU(2)."""
    from wilson_staple_relaxation import conj, multiply, rational_unit
    from random import Random
    from math import cos, sin

    def close(x, y):
        return max(abs(a-b) for a, b in zip(x, y)) < 3e-12

    rng = Random(487324)
    identity = (1., 0., 0., 0.)

    def rotate(path, angle):
        prefix = identity
        orbit = []
        a = angle/len(path)
        rot = (cos(a), sin(a), 0., 0.)
        for q in path:
            left = multiply(multiply(conj(prefix), rot), prefix)
            orbit.append(multiply(left, q))
            prefix = multiply(prefix, q)
        return orbit, prefix

    count = 0
    for length in [1, 3, 8, 31, 73]:
        for _ in range(12):
            path = [tuple(map(float, rational_unit(rng))) for _ in range(length)]
            new, before = rotate(path, pi)
            old, after = rotate(new, -pi)
            assert close(after, tuple(-x for x in before))
            assert all(close(x, y) for x, y in zip(old, path))
            first, _ = rotate(path, pi/3)
            second, _ = rotate(first, 2*pi/3)
            assert all(close(x, y) for x, y in zip(second, new))
            count += 1
    return count


def circle():
    """Positive transfer with two wells. All extrapolated shifts permute the mesh."""
    n = 96
    x = (2*pi/n)*np.arange(n)
    u = x[:, None]
    v = x[None, :]
    rows = []
    count = 0
    for b in [2, 4, 6, 8]:
        log_kernel = b*(np.cos(u-v) + (np.cos(2*u)+np.cos(2*v))/2-2)
        kernel = np.exp(log_kernel)
        # Half-turn symmetry avoids numerically resolving the splitting of the wells.
        half = n//2
        even = kernel[:half, :half] + kernel[:half, half:]
        eig, vec = np.linalg.eigh(even)
        h = np.tile(abs(vec[:, -1]), 2)/sqrt(2)
        K = kernel/eig[-1]
        assert np.max(abs(K@h - h)) < 1e-13
        assert np.min(h) > 0 and abs(h@h - 1) < 1e-13
        law = h[:, None]*K*h[None, :]
        f = np.tanh(b*np.cos(x))
        f /= np.linalg.norm(h*f)
        loss = np.sum(law*(f[:, None]-f[None, :])**2)
        assert 0 < loss < 1
        ma = 0
        for step in [1, 2, 4, 6, 9]:
            d = 2*pi*step/n
            A = 3*b*d*d/2  # Absolute second derivative of log K at most 3*b.
            shift = (np.arange(n)+step) % n
            accept = np.minimum(h**2, h[shift]**2)
            form = np.sum(accept*(f-f[shift])**2)/4
            plus = np.minimum(1, (h[shift]/h)**2)
            minus = np.minimum(1, (np.roll(h, step)/h)**2)
            Mf = f + (plus*(f[shift]-f) + minus*(np.roll(f, step)-f))/4
            assert abs(np.dot(h**2*f, f-Mf)-form) < 2e-15
            ma = max(ma, form)
            for sign in [-1, 1]:
                U = -sign*b*d*(np.sin(u-v)+np.sin(2*u))
                for j in [1, 2, 3, 5, 7]:
                    r = 2*A*j
                    cost = exp(-A*j*j)
                    shifted = (np.arange(n)-sign*step*j) % n
                    assert np.min(log_kernel[shifted]-log_kernel+j*U+A*j*j) > -2e-12
                    bad = U < -r
                    pair = np.abs(f[:, None]*f[None, :])*law
                    assert np.sum(pair*bad) <= cost+2e-14
                    assert np.sum(law*bad*f[:, None]**2) <= loss+2*cost+2e-14
                    assert form <= (3+exp(A+r))*loss+4*cost+2e-14
                    weighted_accept = np.sum(f**2 * np.minimum(h**2, np.roll(h**2, -sign*step)))
                    assert weighted_accept >= exp(-2*(A+r))*max(0, 1-loss-2*cost)**2-2e-14
                    count += 1
            # The closed-form envelope is a separate numerical diagnostic.
            bound = 8*exp(-max(0, sqrt(log(1/loss))-sqrt(A))**2)
            assert form <= bound+2e-14
        rows.append(dict(b=b, loss=float(f'{loss:.7g}'), max_form=float(f'{ma:.7g}')))
    return dict(points=n, checks=count, transfers=rows)


if __name__ == '__main__':
    print(json.dumps(dict(weight_tests=weights(), curvature=curvature(),
                          circle=circle(), path_flips=path_flips()),
                     indent=2, sort_keys=True))
