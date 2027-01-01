"""Finite quaternion and SU(2) quadrature checks for the paired-link estimates."""

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import ive


def mul(p, q):
    return np.r_[p[0]*q[0]-p[1:]@q[1:],
                 p[0]*q[1:]+q[0]*p[1:]+np.cross(p[1:], q[1:])]


def adjoint(q):
    return np.column_stack([mul(mul(q, v), q*np.array([1, -1, -1, -1]))[1:]
                            for v in np.eye(4)[1:]])


def unit(v):
    return v/np.linalg.norm(v)


def test_group_identities():
    rng = np.random.default_rng(2801)
    conjugation = np.array([1, -1, -1, -1])
    for _ in range(60):
        a, b, x, z, g, h = [unit(rng.normal(size=4)) for _ in range(6)]
        transport = np.column_stack([mul(mul(x, v), z*conjugation) for v in np.eye(4)])
        rect = mul(mul(mul(x*conjugation, a), z), b*conjugation)[0]
        assert np.isclose(rect, a@transport@b)
        moved = np.column_stack([mul(mul(g, v), h*conjugation) for v in np.eye(4)])
        assert np.isclose(np.linalg.norm(moved-np.eye(4))**2, 8*(1-g[0]*h[0]))
        k1, k2, k3 = sorted(rng.uniform(0, 12, 3), reverse=True)
        k3 *= rng.choice([-1, 1])
        kvals = np.array([k1, k2, k3])
        precision = np.diag([0, k2+k3, k1+k3, k1+k2])
        assert np.isclose(kvals@np.diag(adjoint(x)), sum(kvals)-2*x@precision@x)
        direction = unit(rng.normal(size=3))
        w = mul(np.r_[0., direction], x)
        curvature = 4*(w@precision@w-x@precision@x)
        assert curvature >= 4*(min(precision.diagonal()[1:])-2*x@precision@x)-1e-12
        t = .34
        xp = np.cos(t)*x+np.sin(t)*w
        xm = np.cos(t)*x-np.sin(t)*w
        difference = 2*(xp@precision@xp+xm@precision@xm-2*x@precision@x)
        assert np.isclose(difference, np.sin(t)**2 * curvature)
    print("Pair energy, SO(4) action, signed singular values and constrained Hessian passed.")


def pair_partition(beta, transverse):
    # Remove the common exp(11 beta) before quadrature. Integrating a exactly
    # leaves the Haar radial angle of b and one Cartesian component of its axis.
    nodes, wt = leggauss(96)
    theta = (nodes+1)*np.pi/2
    u = np.cos(theta)[:, None]
    magnitude = np.sqrt((5+u)**2 + np.sin(theta[:, None])**2 *
                        (transverse**2 + (1-transverse**2)*nodes[None, :]**2))
    h = beta*magnitude
    scaled = 2*ive(1, h)/h * np.exp(beta*(5*u+magnitude-11))
    return np.sum(wt[:, None]*wt[None, :]*np.sin(theta[:, None])**2*scaled)/2


def test_pair_affinity():
    errors = []
    for beta in (4, 32, 256, 1024):
        original = pair_partition(beta, 1.)
        error = 0.
        for theta in (.4, 1.5, np.pi):
            ratio = pair_partition(beta, np.cos(theta/2))/original
            target = 35/(35+np.sin(theta/2)**2)
            assert 0 < ratio < 1
            error = max(error, abs(ratio-target))
        errors.append(error)
    assert all(a>b for a, b in zip(errors, errors[1:]))
    assert errors[-1] < 5e-5
    print(f"Original two-link affinity approached its analytic limit (max error {errors[-1]:.2g}).")


def test_angular_score_identity():
    # For an isotropic matrix-Fisher factor glued against a Haar frame,
    # the effective potential is constant. Both terms can be integrated.
    nodes, weights = leggauss(160)
    theta = (nodes+1)*np.pi/2
    s2 = np.sin(theta)**2
    c2 = np.cos(theta)**2
    for strength in (.2, 2, 15, 120):
        weight = weights*s2*np.exp(-2*strength*s2)
        hessian = 4*strength*(c2-s2/3)
        score_squared = 16*strength**2*c2*s2/3
        assert np.isclose(weight@hessian, weight@score_squared, rtol=2e-11)
    print("Angular Hessian and squared-score cancellation passed at four strengths.")


if __name__ == "__main__":
    test_group_identities()
    test_pair_affinity()
    test_angular_score_identity()
