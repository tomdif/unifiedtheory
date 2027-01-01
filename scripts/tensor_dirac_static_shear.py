#!/usr/bin/env python3
"""Filled massive sine band: static TT shear from the actual hopping and its bubble."""
import numpy as np
import scipy.linalg as la
from numpy.polynomial.legendre import leggauss


def bubble(z1, z2, x, y, mu):
    b, c = x*x+y*y, y*y-x*x
    e1, e2 = np.sqrt(b+z1*z1+mu*mu), np.sqrt(b+z2*z2+mu*mu)
    return -(b+(b*(b+mu*mu+z1*z2)-2*c*c)/(e1*e2))/(e1+e2)


def gradient(x, y, z, mu):
    b, c, z2 = x*x+y*y, y*y-x*x, z*z
    e = np.sqrt(b+z2+mu*mu)
    return (b*(1.5-2*z2)/(4*e**3)
            -3*(b*z2*(1-z2)+c*c*(1-2*z2))/(8*e**5)
            +5*c*c*z2*(1-z2)/(8*e**7))


def test_vertices():
    rng = np.random.default_rng(5862)
    p = rng.uniform(-np.pi, np.pi, size=(3, 45))
    x, y, z = np.sin(p)
    mu, k = .28, .0002
    raw = (bubble(np.sin(p[2]-k/2), np.sin(p[2]+k/2), x, y, mu)-bubble(z, z, x, y, mu))/k**2
    np.testing.assert_allclose(raw, gradient(x,y,z,mu), atol=2e-8)

    one = np.eye(2)
    sx = np.array([[0, 1], [1, 0]])
    sy = np.array([[0, -1j], [1j, 0]])
    sz = np.diag([1, -1])
    ax, ay, az = [np.kron(sx, s) for s in (sx, sy, sz)]
    beta = np.kron(sz, one)
    x,y = .37, -.58
    n = 18
    zgrid = 2*np.pi*np.arange(n)/n
    shift = np.roll(np.eye(n), -1, axis=0)
    hop = (shift-shift.T)/(2j)
    base = np.kron(hop, az)+mu*np.kron(np.eye(n), beta)
    def price(strain):
        mat = base + x*np.kron(np.diag(np.exp(-strain)),ax) + y*np.kron(np.diag(np.exp(strain)),ay)
        return la.eigvalsh(mat)[:2*n].sum()/n
    def curvature(profile, amp):
        return (price(amp*profile)+price(-amp*profile)-2*price(0*profile))/(2*amp**2*np.mean(profile**2))
    test = np.cos(zgrid)
    flat = np.ones(n)
    amp = .004
    measured = (4*(curvature(test, amp/2)-curvature(flat, amp/2))
                -(curvature(test, amp)-curvature(flat, amp)))/3
    predicted = np.mean(bubble(np.sin(zgrid), np.sin(zgrid+2*np.pi/n),x,y,mu)
                        -bubble(np.sin(zgrid), np.sin(zgrid),x,y,mu))
    np.testing.assert_allclose(measured,predicted,atol=1e-9)
    return measured, predicted


def difference(mu, order, background=0.):
    # Split [0,pi/2]^3 into three pyramids by the largest momentum component.
    # Each radial quadrature point is shared by all three masses before summation.
    t, wt = leggauss(3*order)
    uv, w = leggauss(order)
    u, v = np.meshgrid((uv+1)/2, (uv+1)/2, indexing="ij")
    t = (t+1)/2
    radii = (np.pi/2)*t*t
    weights = wt*(np.pi/2)*t*radii**2
    total = 0.
    for r, wr in zip(radii, weights):
        normal, a, b = np.sin(r), np.sin(r*u), np.sin(r*v)
        patch = np.zeros_like(u)
        for x,y,z in [(normal,a,b),(a,normal,b),(a,b,normal)]:
            x, y = np.exp(-background)*x, np.exp(background)*y
            patch += gradient(x,y,z,4*mu)-5*gradient(x,y,z,2*mu)+4*gradient(x,y,z,mu)
        total += wr * (w @ patch @ w)/4
    return total*(2/np.pi)**3/(12*mu**2*np.log(2))


if __name__ == "__main__":
    print("laboratory and interband energy differences", test_vertices())
    target = 1/(3*np.pi**2)
    for mu in (.08, .04, .02, .01, .005, .0025):
        result = difference(mu, 24)
        print(f"am={mu:.4f}  normalized coefficient={result:.10f}  cone prediction={target:.10f}")
    np.testing.assert_allclose(result, difference(.0025, 33), rtol=3e-8)
    assert abs(result/target-1) < .001
    skew = difference(.0025, 32, background=.45)
    print(f"constant shear h0=.45, am=.0025: {skew:.10f}")
    assert abs(skew/target-1) < .002
