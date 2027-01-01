"""Finite checks of Gaussian observation, endpoint entropy, and transfer estimates."""

from fractions import Fraction
import json
from math import exp, log, sqrt

import numpy as np


if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")


def close(x, y, tol=3.e-9):
    assert np.allclose(x, y, atol=tol, rtol=tol), (x, y)


# All channel examples have a scalar observation with bounded scalar input.
nodes, weights = np.polynomial.hermite.hermgauss(152)
nodes = sqrt(2)*nodes
weights = weights / sqrt(np.pi)
abscissae, masses = np.polynomial.legendre.leggauss(48)
X = np.array([-1., -1., 1., 1.])
Y = np.array([-1., 1., -1., 1.])
Z = X + Y


def channel(p, s, feature):
    likelihood = np.exp(sqrt(s)*np.outer(nodes, Z) - .5*s*Z**2)
    joint = likelihood*p[None, :]
    density = joint.sum(axis=1)
    post = joint / density[:, None]
    close(weights @ density, np.sum(p))
    mean = post @ feature
    cov = post @ (Z[:, None]*feature) - (post @ Z)[:, None]*mean
    response = (weights*density) @ np.sum(cov**2, axis=1)
    variance = (weights*density) @ np.sum(mean**2, axis=1)
    return response, variance, mean, post


def integral(p, u, feature):
    result = .5*u*sum(w*channel(p, .5*u*(a+1), feature)[0]
                     for a, w in zip(abscissae, masses))
    close(result, channel(p, u, feature)[1]-np.linalg.norm(p @ feature)**2)
    return result


def channel_tests():
    rows = []
    for b, field in ((.35, .17), (.65, -.06), (1., .008)):
        N = 8
        Q = np.exp(b*X*Y+field*Z).reshape((2, 2))
        Q /= np.linalg.eigvalsh(Q)[-1]
        power = lambda k: np.linalg.matrix_power(Q, k)
        z = np.trace(power(N))
        v = np.sqrt(np.diag(power(N))/z)
        R = (np.outer(v, v)*Q).ravel()
        trial = (power(N-1)*Q/z).ravel()
        close(trial.reshape(2, 2).sum(axis=0), v**2)
        J = power(N)/z/np.outer(v, v)
        feature = power(N//2)/sqrt(z)/v[:, None]
        close(feature @ feature.T, J)
        A = np.repeat(feature, 2, axis=0)
        B = np.tile(feature, (2, 1))
        score = integral(R/R.sum(), b, A)
        close(score, R @ np.sum(A*B, axis=1)/R.sum()
              - np.linalg.norm(R @ A/R.sum())**2)
        _, _, estimator, posterior = channel(R, b, A)
        close(posterior[:, 0]*posterior[:, 3], posterior[:, 1]*posterior[:, 2])
        close(posterior[:, 1], posterior[:, 2])
        costR = R @ (1-J.ravel())
        ent = trial @ np.log(trial/R)
        assert ent <= log(np.trace(power(N-1))/z)+1.e-11
        assert costR <= 1-np.trace(power(N+1))/z+1.e-11
        loss = np.sum((estimator[:, None, :]-A[None, :, :])**2, axis=2)
        likelihood = np.exp(sqrt(b)*np.outer(nodes, Z) - .5*b*Z**2)
        close(weights @ (likelihood*loss) @ R, costR)
        for s in (b, b*.81):
            ratio = b/s
            scale = 1. if s == b else log(N)/4.
            # Density of N(sqrt(b) Z, ratio) relative to the standard Gaussian.
            relative = np.exp(.5*nodes[:, None]**2
                              - .5*(nodes[:, None]-sqrt(b)*Z)**2/ratio)/sqrt(ratio)
            close(weights @ relative, np.ones(len(Z)))
            divergence = ent+.5*(ratio-1.-log(ratio))
            close(ent+weights @ (relative*np.log(relative/likelihood)) @ trial,
                  divergence)
            delta = 1-s/b
            for p in (1.25, 2., 3.):
                power_law = ((1-delta)**p/(1-p*delta))**.5
                moment = weights @ (likelihood*(relative/likelihood)**p) @ R
                close(moment, R.sum()*power_law)
                bound = (4*power_law)**(1/p) * costR**(1-1/p)
                assert weights @ (relative*loss) @ R <= bound+1.e-9
            true_risk = 1-channel(trial, s, A)[1]
            predictor_risk = weights @ (relative*loss) @ trial
            assert true_risk <= predictor_risk+1.e-9
            assert scale*predictor_risk <= divergence+(exp(4*scale)-1)*costR/4+1.e-9
            response = integral(trial, s, A)
            close(response, 1.-v @ power(N) @ v/z-true_risk)
            rows.append(dict(b=b, s=round(s, 6), integral=round(float(response), 7),
                             true_risk=round(float(true_risk), 7)))
    # Symmetric prior and even feature for a nonzero derivative at the origin.
    p = np.exp(.34*X*Y)
    p /= p.sum()
    A = np.stack([X*Y, (X-Y)**2], axis=1)
    close(channel(p, 0., A)[0], 0.)
    slope = np.linalg.norm((p*Z**2) @ A-(p @ Z**2)*(p @ A))**2
    h = .00001
    extrap = (4*channel(p, h/2, A)[0]-channel(p, h, A)[0])/h
    close(extrap, slope, 1.e-7)
    return dict(ordinary_examples=rows, initial_derivative=round(float(slope), 7))


def quaternion_check():
    # Left multiplication by 1,i,j,k and their negatives.
    a, b, c, d = .71, .23, -.29, 1.01
    vectors = np.array([[a, b, c, d], [-b, a, -d, c],
                        [-c, d, a, -b], [-d, -c, b, a]])
    points = np.vstack((vectors, -vectors))
    close(points.mean(axis=0), 0.)
    close(points.T @ points/8, np.eye(4)*np.dot(vectors[0], vectors[0])/4)
    # A random coordinate weight on fixed radial values tests the factor four.
    z = np.vstack([k*points for k in (.7, 1., 1.2)])
    feature = np.repeat([1., -1., .25], 8)
    W = np.sum(z*z, axis=1)/2.-1.
    feature -= feature.mean()
    close(np.linalg.norm((z.T*feature) @ z/len(z))**2, (feature @ W/len(z))**2)


def transfer_test(n, N, seed):
    rng = np.random.default_rng(seed)
    raw = rng.uniform(.005, .12, (n, n))+np.eye(n)
    Q = raw @ raw.T
    Q /= np.linalg.eigvalsh(Q)[-1]
    q, h = np.linalg.eigh(Q)
    assert np.min(q) > 0
    power = lambda k: np.linalg.matrix_power(Q, k)
    z = np.trace(power(N))
    v = np.sqrt(np.diag(power(N))/z)
    psi = power(N//2)/sqrt(z)/v[:, None]
    J = psi @ psi.T
    close(np.diag(J), 1.)
    D = np.einsum("xi,xj,xf->ijf", h, h, psi)
    W = rng.normal(size=(4, n, n))
    W = (W + W.transpose(0, 2, 1))/2.
    pair = Q*power(N-1)/z
    W -= np.einsum("exy,xy->e", W, pair)[:, None, None]
    M = W*Q
    spectral = np.einsum("xi,exy,yj->eij", h, M, h)
    C = np.einsum("exy,xy,xf->ef", W, pair, psi)
    close(C, np.einsum("i,ijf,eji->ef", q**(N-1), D, spectral)/z)
    K = sum(np.outer(q**a, q**(N-2-a)) for a in range(N-1))
    cov = np.einsum("eij,fij,ij->ef", spectral, spectral, K)/z
    temporal = sum(np.einsum("eij,jk,fkl,li->ef", M, power(a), M, power(N-2-a))
                   for a in range(N-1))/z
    close(cov, temporal)
    assert np.linalg.eigvalsh(cov)[0] >= -1.e-10
    norm2 = np.sum(D**2, axis=2)
    close(norm2.sum(axis=1), np.ones(n))
    dual = np.sum(norm2*q[:, None]**(2*N-2)/K)/z
    assert np.sum(C**2) <= np.linalg.eigvalsh(cov)[-1]*dual+1.e-10
    signed = (q[:, None]-q[None, :])*q[:, None]**(N-1)*norm2/z
    close(np.sum(signed), np.sum(pair*(1-J)))
    assert -np.minimum(0., signed).sum() <= 1/N+1.e-10
    assert dual <= signed.sum()+1/N+1/(N-1)+1.e-10


def main():
    u = Fraction("0.10330")
    allowance = Fraction("0.09362")
    slack = u-allowance*(1+u)
    assert slack > 0
    checks = channel_tests()
    quaternion_check()
    count = 0
    for n in (2, 4, 7):
        for N in (4, 8, 16, 32):
            for seed in range(4):
                transfer_test(n, N, seed)
                count += 1
    checks.update(transfer_tests=count, threshold_slack=str(slack),
                  quaternion_second_moment=True, noise_moments=True)
    print(json.dumps(checks, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
