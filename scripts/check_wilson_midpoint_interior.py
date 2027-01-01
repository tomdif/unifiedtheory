"""Finite diagnostics for whole-strip midpoint covariance comparisons."""
import itertools
import json

import numpy as np


if not __debug__:
    raise RuntimeError("Enable assertions")


def close(x, y, tol=2.e-9):
    assert np.allclose(x, y, rtol=tol, atol=tol), (x, y)


def positive(matrices):
    low = np.min(np.linalg.eigvalsh(matrices))
    assert low > -2.e-10, low


def spin_check():
    # Quaternion angle integral with density proportional to sin(theta)^2.
    theta = (np.arange(12000)+.5)*np.pi/12000
    cosine = np.cos(theta)
    rates = np.r_[0., np.geomspace(.0001, 500., 90)]
    for r in rates:
        density = np.sin(theta)**2 * np.exp(r*(cosine-1))
        density /= density.sum()
        radial = density @ (cosine-density @ cosine)**2
        transverse = density @ (1-cosine**2)/3
        assert radial*(1+r)**2 > .20 and transverse*(1+r) > .20
    return len(rates)


def multiply(a, b):
    left, right = a[..., 1:], b[..., 1:]
    real = a[..., :1]*b[..., :1] - (left*right).sum(axis=-1, keepdims=True)
    return np.concatenate([real, a[..., :1]*right+b[..., :1]*left
                            + np.cross(left, right)], axis=-1)


def gauge_check():
    # Q8 integration is exact on the constant, linear and quadratic coefficients.
    group = np.vstack((np.eye(4), -np.eye(4)))
    gauges = group[np.array(list(itertools.product(range(8), repeat=4)))]
    rng = np.random.default_rng(21)
    for _ in range(8):
        z, h = rng.normal(size=(2, 4, 4))
        z = z/np.linalg.norm(z, axis=1)[:, None]*rng.uniform(.2, 2., (4, 1))
        right = np.roll(gauges, -1, axis=1)*[1, -1, -1, -1]
        rotated = multiply(multiply(gauges, z), right)
        theta = (rotated*h).sum(axis=(1, 2))
        close(rotated.mean(axis=0), 0.)
        close((rotated*theta[:, None, None]).mean(axis=0),
              (z*z).sum(axis=1)[:, None]*h/4)
        close((rotated*theta[:, None, None]**2).mean(axis=0), 0.)
        frame_dot = (rotated*z).sum(axis=(1, 2))
        close(frame_dot.mean(), 0.)
        close(np.mean(frame_dot**2), np.sum(np.sum(z*z, axis=1)**2)/4)
        # Degree two coefficient of the log of the relative second moment.
        close(z.size/2 - (z*z).sum() + .5*np.mean(frame_dot**2),
              np.sum(((z*z).sum(axis=1)-4)**2)/8)
    return 8


def strip(b, seed):
    rng = np.random.default_rng(seed)
    X = np.array(list(itertools.product((-1., 1.), repeat=2)))/np.sqrt(2.)
    M = rng.uniform(.85, 1.15, len(X))
    Q = np.outer(M, M)*np.exp(b*(X @ X.T))
    Q /= np.linalg.eigvalsh(Q)[-1]
    k, l, T = 3, 1, 13
    power = lambda t: np.linalg.matrix_power(Q, t)
    v = np.sqrt(np.diag(power(T))/np.trace(power(T)))
    outer_weight = power(l) @ v
    pair = Q*np.outer(outer_weight, outer_weight)/(v @ power(k) @ v)
    close(pair.sum(), 1.)
    left = power(l)*v[:, None]/outer_weight[None, :]
    close(left.sum(axis=0), 1.)
    # Centering an interaction after any two additive subtractions.
    potential = rng.normal(size=len(X))
    U = X @ X.T - (potential[:, None]+potential[None, :])/2
    # Factoring the marked transfer through the shorter ring.
    for a in (-.35, 0., .4):
        mark = Q*np.exp(a*U)
        lhs = outer_weight @ mark @ outer_weight
        mid = np.linalg.norm(mark @ Q)
        rhs = np.sqrt(np.sum(power(k)*Q*np.exp(2*a*U)))
        assert lhs <= mid+1.e-12 and mid <= rhs+1.e-12
    Z = (X[:, None, :]+X[None, :, :]).reshape(-1, 2)
    nodes, weights = np.polynomial.hermite.hermgauss(44)
    obs = np.array(list(itertools.product(nodes, repeat=2)))*np.sqrt(2.)
    gamma = np.outer(weights, weights).ravel()/np.pi
    # Output rescaled to conditional mean sqrt(b) Z at every strength.
    distance = ((obs[:, None, :]-np.sqrt(b)*Z)**2).sum(axis=2)
    L0 = np.exp(.5*((obs*obs).sum(axis=1)[:, None]-distance))
    raw = L0*pair.ravel()
    r_h = raw.sum(axis=1)
    post_r = raw/r_h[:, None]
    mu = post_r @ Z / 2
    one = post_r.reshape(-1, 4, 4).sum(axis=2)
    close(post_r.reshape(-1, 4, 4), one[:, :, None]*one[:, None, :])
    u_mean = one @ U.T
    u_scalar = (one*u_mean).sum(axis=1)
    centered = U - u_mean[:, :, None] - u_mean[:, None, :] + u_scalar[:, None, None]
    dx = X[None, :, :]-mu[:, None, :]
    close(centered, dx @ dx.transpose(0, 2, 1))
    close(gamma @ r_h, 1.)

    def posterior(s):
        delta = 1-s/b
        L = (1-delta)*np.exp(.5*delta*distance)
        joint = raw*L
        density = joint.sum(axis=1)
        post = joint/density[:, None]
        mean = post @ Z
        close(gamma @ density, 1., 2.e-7)
        return post, mean, density

    def matrices(s):
        post, mean, density = posterior(s)
        law = post.reshape(-1, 4, 4)
        centered_z = Z[None, :, :]-mean[:, None, :]
        C = (centered_z.transpose(0, 2, 1)*post[:, None, :]) @ centered_z
        cross = X.T @ law @ X - .25*mean[:, :, None]*mean[:, None, :]
        positive(cross)
        if s == b:
            close(cross, 0.)
        given = post[:, None, :]*np.repeat(left, 4, axis=1)
        a_law = given.sum(axis=2)
        conditional = given/a_law[:, :, None]
        means = conditional @ Z
        diff = means-mean[:, None, :]
        K = (diff.transpose(0, 2, 1)*a_law[:, None, :]) @ diff
        resid = Z[None, None, :, :]-means[:, :, None, :]
        CA = (resid.transpose(0, 1, 3, 2)*conditional[:, :, None, :]) @ resid
        Cbar = (CA*a_law[:, :, None, None]).sum(axis=1)
        close(C, K+Cbar)
        positive(K)
        positive(Cbar-K+4*cross)
        v2 = (((CA-Cbar[:, None, :, :])**2).sum(axis=(2, 3))*a_law).sum(axis=1)
        rhs = v2 - ((K+2*Cbar)*K).sum(axis=(1, 2))
        w = gamma*density
        return w @ np.trace(K, axis1=1, axis2=2), w @ rhs, C

    for s in (.52*b, .8*b):
        step = 1.e-4*b
        derivative = (matrices(s+step)[0]-matrices(s-step)[0])/(2*step)
        close(derivative, matrices(s)[1], 8.e-7)
    matrices(b)
    for delta in (.01, .03, .0625):
        s = b*(1-delta)
        post, mean, density = posterior(s)
        _, _, cov = matrices(s)
        L = (1-delta)*np.exp(.5*delta*distance)
        ell = density/r_h
        for p in (8, -4):
            close(gamma @ (raw*L**p).sum(axis=1),
                  (1-delta)**p/(1-p*delta), 3.e-7)
        ratio = L[:, :, None]*L[:, None, :]/ell[:, None, None]
        prior2 = post_r[:, :, None]*post_r[:, None, :]
        close(prior2*ratio, ell[:, None, None]*post[:, :, None]*post[:, None, :])
        second = gamma @ (r_h*(prior2*ratio**2).sum(axis=(1, 2)))
        limit = np.sqrt((1-delta)**4/((1-8*delta)*(1+4*delta)))
        assert second <= limit+1.e-8
        residual = Z[None, :, :]-2*mu[:, None, :]
        dots = residual @ residual.transpose(0, 2, 1)
        replica_moment = (dots**2*post[:, :, None]*post[:, None, :]).sum(axis=(1, 2))
        assert np.max((cov**2).sum(axis=(1, 2))-replica_moment) <= 1.e-11
    return dict(b=b, full_gain=round(float(matrices(b)[0]), 8))


def main():
    results = dict(spin_rates=spin_check(), gauge_trials=gauge_check(),
                   strip_checks=[strip(b, i) for i, b in enumerate((.3, .62, .97))],
                   shared_output_trials=9, finite_difference_trials=6)
    print(json.dumps(results, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
