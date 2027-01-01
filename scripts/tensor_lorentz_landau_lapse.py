"""Landau-level and proper-time responses of the measured two-clock plane."""

from math import factorial

import numpy as np
from numpy.polynomial import chebyshev, hermite
from scipy.special import eval_genlaguerre

from tensor_lorentz_plane_clock import energy, measured_berry, measured_clock_data


def tangent_response(berry, gradients):
    """All measured pairs, common isotropic inertia, with both affine lapse jets."""
    values, vectors = np.linalg.eigh(1j*berry)
    frequencies = values[values > 0]
    weights = []
    for vector in vectors[:, values > 0].T:
        frame = np.sqrt(2)*np.column_stack((vector.real, vector.imag))
        signed_field = (frame.T @ berry @ frame)[1, 0]
        weights.append(np.linalg.det(gradients @ frame)/signed_field)
    np.testing.assert_allclose(sum(weights), gradients[0] @ np.linalg.solve(berry, gradients[1]), atol=1e-13)
    ratios = frequencies/frequencies.min()
    response = np.array([np.dot(weights, -np.expm1(-.5*(t*ratios)**2)) for t in (0, 1, 4, 8)])
    np.testing.assert_allclose(response[-1], sum(weights), atol=1e-13)
    print(f"21 measured cyclotron pairs, strengths {frequencies.min():.6f} to {frequencies.max():.6f}; "
          f"affine time response at Omega_min tau = 0, 1, 4, 8: {response}")


def smooth_window(r):
    if r <= .10:
        return 1.
    if r >= .18:
        return 0.
    t = (r-.10)/.08
    a, b = np.exp(-1/t), np.exp(-1/(1-t))
    return b/(a+b)


class ClockPlane:
    """The Hamiltonian directions of the two measured lapses in 42 Fourier coordinates."""

    def __init__(self, sites, data):
        self.spacing = 2*np.pi/sites
        self.base, basis, self.lapses, gradients, berry = data
        velocities = np.linalg.solve(berry, gradients.T)
        frame = np.linalg.qr(velocities)[0]
        if frame[:, 0] @ berry @ frame[:, 1] > 0:
            frame[:, 1] *= -1
        self.field_modes = np.einsum("ia,izj->azj", frame, basis)
        self.field = -(frame.T @ berry @ frame)[0, 1]
        self.bracket = gradients[0] @ velocities[:, 1]
        self.base_energy = self.read(self.base)
        np.testing.assert_allclose(np.linalg.det(gradients @ frame)/self.field, self.bracket, atol=1e-11)
        # Interpolate the measured field to implement the local Darboux integral.
        self.radius = .23
        order = 4
        nodes = np.cos(np.arange(order+1)*np.pi/order)
        X, Y = np.meshgrid(nodes, nodes, indexing="ij")
        densities = np.array([self.density(x*self.radius, y*self.radius)
                              for x,y in zip(X.ravel(), Y.ravel())])
        vand = chebyshev.chebvander2d(X.ravel(), Y.ravel(), [order, order])
        self.coeff = np.linalg.solve(vand, densities).reshape(order+1, order+1)
        self.primitive = chebyshev.chebint(self.coeff, axis=1, lbnd=0.)
        assert densities.min() > .7*self.field
        for x, y in [(.101, -.037), (-.084, -.148), (.023, .113)]:
            np.testing.assert_allclose(self.field_value(x, y), self.density(x, y), atol=2e-8)

    def read(self, x):
        return np.array([energy(x, lapse, self.spacing) for lapse in self.lapses])

    def density(self, x, y):
        fields = self.base + x*self.field_modes[0] + y*self.field_modes[1]
        return -measured_berry(fields, self.field_modes, self.spacing)[0, 1]

    def field_value(self, x, y):
        return chebyshev.chebval2d(x/self.radius, y/self.radius, self.coeff)

    def symbol(self, q, p):
        root = np.sqrt(self.field)
        x, scaled_p = q/root, p/root
        cutoff = smooth_window(np.hypot(x, scaled_p))
        if cutoff == 0:
            return np.zeros(2)
        y = scaled_p
        for _ in range(4):
            integral = self.radius*chebyshev.chebval2d(x/self.radius, y/self.radius, self.primitive)
            y -= (integral-scaled_p*self.field)/self.field_value(x, y)
        assert max(abs(x), abs(y)) < self.radius
        fields = self.base + x*self.field_modes[0] + y*self.field_modes[1]
        return cutoff*(self.read(fields)-self.base_energy)


def landau_response(symbol, eps, nodes, level):
    """Apply both real multiplication operators to the same localized vacuum.

    The Gaussian probability is exp(-|z|²) d²z/pi. Complex Hermite
    polynomials separate the cyclotron index n and guiding-center index m.
    n=0 is the complete lowest band. Symmetric truncation pairs (n,m)/(m,n).
    """
    u, weights = hermite.hermgauss(nodes)
    z = (u[:, None]+1j*u[None, :]).ravel()
    weights = np.outer(weights, weights).ravel()/np.pi
    qp = np.sqrt(2*eps)*z
    values = np.array([symbol(v.real, v.imag) for v in qp])
    strengths = np.zeros(level+1)
    for n in range(level+1):
        for m in range(level+1):
            lo, hi = min(n, m), max(n, m)
            phase = (z if m >= n else z.conjugate())**(hi-lo)
            pol = phase*eval_genlaguerre(lo, hi-lo, abs(z)**2)
            pol *= (-1)**lo*np.sqrt(factorial(lo)/factorial(hi))
            f, g = (weights*pol) @ values
            strengths[n] += 2*(f.conjugate()*g).imag/eps
    return strengths


def check():
    # Exact analytic oscillator case tests orientation, normalization and leakage.
    affine = lambda q, p: np.array([2*q+p, -q+3*p])
    exact = landau_response(affine, .03, 9, 5)
    np.testing.assert_allclose(exact, [7., -7., 0., 0., 0., 0.], atol=1e-13)
    # Genuine quadratic symbols exercise the n=2 levels.
    jets = lambda q, p: np.array([2*q+p+(q*q-p*p)/2, -q+3*p+q*p])
    eps = .03
    second = landau_response(jets, eps, 9, 5)
    np.testing.assert_allclose(second[0], 7+eps, atol=1e-13)
    np.testing.assert_allclose(second.sum(), 0, atol=1e-13)

    for sites in (96, 384):
        data = measured_clock_data(sites, 3)
        _, _, _, gradients, berry = data
        tangent_response(berry, gradients)
        plane = ClockPlane(sites, data)
        errors = []
        for width in (.016, .008):
            eps = width**2*plane.field
            levels = landau_response(plane.symbol, eps, 10, 6)
            fine = landau_response(plane.symbol, eps, 13, 8)
            np.testing.assert_allclose(levels[:3], fine[:3], atol=1e-9)
            np.testing.assert_allclose(fine.sum(), 0, atol=1e-12)
            # A normalized Gaussian probe of standard deviation tau multiplies
            # each n by exp[-(n Omega tau)^2/2]. The zero-delay sum is raw.
            def filtered(omega_tau):
                return np.exp(-(omega_tau*np.arange(len(fine)))**2/2) @ fine
            errors.append(abs(fine[0]-plane.bracket))
            print(f"{sites} sites, width {width:.3f}, epsilon {eps:.3g}, raw {fine.sum():+.2e}, "
                  f"time-filtered (Omega tau = 1, 4) {filtered(1):.9f}, {filtered(4):.9f}, "
                  f"projected {fine[0]:.9f}, classical {plane.bracket:.9f}")
        assert errors[1] < .34*errors[0] and errors[1] < 1e-4


if __name__ == "__main__":
    check()
