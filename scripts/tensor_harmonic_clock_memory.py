"""Test a positive harmonic-screen clock and the optical memory it produces."""

from math import cos, pi, sin, sqrt

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.linalg import eigvalsh
from scipy.optimize import brentq


def screen_modes():
    n = 7
    identity = np.eye(n)
    diffs = [np.diff(identity, n=i, axis=0) for i in range(4)]
    third = [np.kron(diffs[i], diffs[3-i]) for i in range(4)]
    laplace = np.kron(diffs[2], identity[1:-1]) + np.kron(identity[1:-1], diffs[2])
    rows = np.vstack(third + [laplace])
    x, y = np.meshgrid(np.arange(n)-n//2, np.arange(n)-n//2, indexing="ij")
    modes = np.stack([np.ones_like(x), x, y, x*x-y*y, 2*x*y], axis=-1).reshape(-1, 5)
    assert np.linalg.matrix_rank(rows) == n*n - 5
    assert np.max(np.abs(rows @ modes)) == 0
    weights = np.array([1.])
    for _ in range(n//2):
        weights = np.convolve(weights, np.array([1., 4., 1.])/6)
    gram = modes.T @ (np.outer(weights, weights).reshape(-1, 1)*modes)
    np.testing.assert_allclose(gram[3:, 3:], 4*np.eye(2), atol=2e-14)
    print(f"Positive screen stiffness: nullity {n*n-np.linalg.matrix_rank(rows)}, "
          f"quadrupole norms {gram[3,3]:.8g}, {gram[4,4]:.8g}")


def probe_symbol():
    sx = np.array([[0, 1], [1, 0]], complex)
    sy = np.array([[0, -1j], [1j, 0]])
    sz = np.diag([1, -1])
    eye = np.eye(4)
    ax, ay, az = [np.kron(sx, p) for p in (sx, sy, sz)]
    beta = np.kron(sz, np.eye(2))
    right, left = (eye-az)/2, (eye+az)/2
    mass = .73
    rng = np.random.default_rng(78)
    error = 0
    for a, b in ((.23, 0.), (0., -.24), (.19, .13)):
        metric_time = eye+a*right+b*left
        for px, py, pz in rng.normal(size=(10, 3)):
            hopping = px*ax+py*ay+pz*az+mass*beta+pz*(a*right-b*left)
            energy = eigvalsh(hopping, metric_time)
            residual = ((1+a*b)*(energy**2-pz**2) + a*(energy-pz)**2
                        + b*(energy+pz)**2-px**2-py**2-mass**2)
            error = max(error, np.max(np.abs(residual)))
    assert error < 2e-13
    print(f"Measured massive probe polynomial, maximum residual {error:.3g}")


def pulse(t, theta):
    if not 0 < t < 1:
        return 0., 0., 0.
    d = t*(1-t)
    if d < .001:
        return 0., 0., 0.
    y = 2*t-1
    bump = np.exp(4-1/d)
    log_first = -y/d**2
    log_second = -2/d**2-2*y*y/d**3
    p = cos(theta)*y + 5*sin(theta)*y**3
    dp = 2*cos(theta) + 30*sin(theta)*y**2
    ddp = 120*sin(theta)*y
    return (bump*p, bump*(dp+log_first*p),
            bump*(ddp+2*log_first*dp+(log_first**2+log_second)*p))


def propagate(theta, epsilon, sample=False):
    def rhs(t, state):
        strength = epsilon*pulse(t, theta)[2]
        ex, ey, vx, vy = state[:4]
        radius = sqrt(max(ex*ey, 1e-20))
        return vx, vy, strength*ex, -strength*ey, -radius*((vx/ex-vy/ey)/2)**2
    sol = solve_ivp(rhs, (0., 1.), (1., 1., 0., 0., 0.), method="DOP853",
                    max_step=.035, rtol=2e-12, atol=2e-14)
    assert sol.success and sol.y[:2].min() > .4
    return sol if sample else sol.y[:, -1]


def closed_pulse():
    epsilon = .27
    def final_shape(theta):
        ex, ey = propagate(theta, epsilon)[:2]
        return ex-ey
    theta = brentq(final_shape, 0, pi, xtol=2e-11)
    ex, ey, vx, vy, integrated = propagate(theta, epsilon)
    np.testing.assert_allclose([ex, vx], [ey, vy], atol=3e-11)
    np.testing.assert_allclose(vx, integrated, atol=3e-11)
    assert vx < -.001
    leading = -quad(lambda t: pulse(t, theta)[1]**2, 0, 1)[0]
    ex0, ey0, vx0, vy0, force0 = propagate(theta, .001)
    np.testing.assert_allclose(force0/1e-6, leading, rtol=1e-5)
    print(f"Compact clock pulse: angle {theta:.8f}, final radius {sqrt(ex*ey):.9f}, "
          f"outgoing radius slope {vx:.9f}, shear closure {abs(vx-vy):.2g}")
    print(f"Weak-pulse slope/amplitude² {force0/1e-6:.9f}, "
          f"independent squared-shear integral {leading:.9f}")


def collision_curvature():
    # Compute Christoffels and Ricci independently of the warped-product formula.
    # a=x²-y² is harmonic and has nonzero gradient at the evaluation point.
    def metric(pos):
        a = pos[1]**2-pos[2]**2
        return np.diag([-1/(1+a)**2, 1., 1., 1/(1-a)**2])
    basis = np.eye(4)
    def christoffel(pos):
        inv = np.linalg.inv(metric(pos))
        dg = np.array([metric(pos+1e-24j*d).imag/1e-24 for d in basis])
        return np.einsum("il,jlk->ijk", inv,
                         dg+dg.transpose(2,1,0)-dg.transpose(1,0,2))/2
    pos = np.array([0., .63, .42, 0.])
    step = 1e-5
    con = christoffel(pos)
    dc = np.array([(christoffel(pos+step*d)-christoffel(pos-step*d))/(2*step) for d in basis])
    ric = (np.einsum("iijk->jk", dc)-np.einsum("kiji->jk", dc)
           + np.einsum("iil,ljk->jk", con, con)-np.einsum("ikl,lij->jk", con, con))
    direct = np.sum(np.linalg.inv(metric(pos))*ric)
    a = pos[1]**2-pos[2]**2
    expected = -2*(3+5*a*a)*4*(pos[1]**2+pos[2]**2)/(1-a*a)**2
    np.testing.assert_allclose(direct, expected, rtol=1e-8)
    print(f"Opposite-wave overlap: direct scalar curvature {direct:.9g}, expected {expected:.9g}")


if __name__ == "__main__":
    screen_modes()
    probe_symbol()
    closed_pulse()
    collision_curvature()
