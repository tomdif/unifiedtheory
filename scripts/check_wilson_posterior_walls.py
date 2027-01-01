"""Finite transfer and Gaussian information diagnostics for shared temporal walls."""
from fractions import Fraction
import json

import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")

nodes, weights = np.polynomial.hermite.hermgauss(100)
nodes *= np.sqrt(2.)
weights /= np.sqrt(np.pi)
quad, mass = np.polynomial.legendre.leggauss(38)


def close(x, y):
    assert np.allclose(x, y, rtol=2.e-9, atol=3.e-10), (x, y)


def information(law):
    marginal = np.outer(law.sum(axis=1), law.sum(axis=0))
    return float(np.sum(law*np.log(law/marginal)))


def gaussian(law, signal, strength, second):
    # Columns of law index the remote pair. The second observation channel
    # is either an exact readout of the pair or an independent noisy readout.
    density = np.exp(np.sqrt(strength)*np.outer(nodes, signal)
                     -.5*strength*signal**2)
    noisy = density*weights[:, None]
    close(noisy.sum(axis=0), np.ones(len(signal)))
    channel = noisy if second else np.eye(len(signal))
    base = density @ law @ channel.T
    weighted = (density*signal) @ law @ channel.T
    conditional = weighted/base
    local = weighted.sum(axis=1)/base.sum(axis=1)
    joint = weights[:, None]*base
    square = np.sum(joint*(conditional-local[:, None])**2)
    return information(joint), float(square)


def integral(law, signal, upper, second=False):
    right = .5*upper*sum(w*gaussian(law, signal, .5*upper*(1+x), second)[1]
                         for x, w in zip(quad, mass))
    info = gaussian(law, signal, upper, second)[0]
    close(right, info if second else 2*info)
    return right


def test(N, seed):
    rng = np.random.default_rng(seed)
    b = rng.uniform(.5, 1.)
    raw = np.eye(3)+rng.uniform(.0004, .0016, size=(3, 3))
    Q = raw @ raw.T
    Q /= np.linalg.eigvalsh(Q)[-1]
    power = [np.linalg.matrix_power(Q, j) for j in range(N+1)]
    z = np.trace(power[N])
    Y = np.log(np.trace(power, axis1=1, axis2=2))
    m = N//2
    H = np.array([np.sum(power[t]*power[N-t]*np.log(power[t]))/z
                  for t in range(1, N+1)])
    d = H[:-1]-H[1:]
    assert d.min() >= -1.e-10 and np.max(np.diff(d)) <= 1.e-10
    delta = Y[N//4]-Y[N]
    assert np.max(d[N//4-1:]) <= 8*delta/N+1.e-10
    cut = information(power[m]**2/z)
    close(cut, Y[N]+2*H[m-1]-2*H[-1])
    assert Y[N] <= cut+1.e-10
    assert cut <= 2*Y[m]-Y[N]+1.e-10
    signal = np.array([-.85, .03, .68])
    signal = np.add.outer(signal, signal).ravel()
    levels = [N//4, 3*N//8, m-1]
    pair = {}
    amounts = {}
    for lag in levels:
        # Index order x, y, u, v around the periodic chain.
        pair[lag] = np.einsum("xy,yu,uv,vx->xyuv", Q, power[lag],
                              power[N-1-2*lag], power[lag]).reshape(9, 9)/z
        close(pair[lag].sum(), 1.)
        exact = information(pair[lag])
        close(exact, Y[N]+2*H[lag-1]-H[-2]-H[2*lag])
        amounts[lag] = integral(pair[lag], signal, b)
        assert amounts[lag] <= 4*Y[lag]-2*Y[N]+1.e-10
    close(information(pair[m-1])-cut, 2*(d[m-2]-d[-1]))
    for l, j in zip(levels, levels[1:]):
        # Transition from the two nearer walls to the two farther walls.
        edges = np.einsum("uw,wh,hv->uvwh", power[j-l],
                          power[N-1-2*j], power[j-l]).reshape(9, 9)
        bridge = edges/edges.sum(axis=1)[:, None]
        close(pair[l] @ bridge, pair[j])
        assert -1.e-10 <= amounts[l]-amounts[j] <= 32*delta*(j-l)/N+1.e-10
        # Directly verify the squared change at a trial strength.
        s = .7*b
        L = np.exp(np.sqrt(s)*np.outer(nodes, signal)-.5*s*signal**2)
        base = L @ pair[l]
        near = ((L*signal) @ pair[l])/base
        far = ((L*signal) @ pair[j])/(L @ pair[j])
        change = np.sum(weights[:, None, None]*base[:, :, None]*bridge
                        *(near[:, :, None]-far[:, None, :])**2)
        close(change, gaussian(pair[l], signal, s, False)[1]
              - gaussian(pair[j], signal, s, False)[1])
    twin = integral(pair[m-1], signal, b, second=True)
    assert 0 <= twin <= .5*amounts[m-1]+1.e-10
    return dict(N=N, cut_information=round(cut, 7),
                at_remote_pair=round(float(amounts[m-1]), 7),
                both_noisy=round(float(twin), 7))


def split_transfer(N, b, field):
    x = np.array([-1., 1.])
    signal = np.add.outer(x, x).ravel()
    M = np.exp(field*x)
    Q = np.outer(M, M)*np.exp(b*np.outer(x, x))
    root = np.linalg.eigvalsh(Q)[-1]
    Q /= root
    M /= np.sqrt(root)
    A = np.sqrt(weights[:, None])*M*np.exp(np.sqrt(b)*np.outer(nodes, x)
                                            -.5*b*x**2)
    close(A.T @ A, Q)
    R = A @ A.T
    m = N//2
    power = lambda t: np.linalg.matrix_power(Q, t)
    z = np.trace(power(N))
    delta = np.log(np.trace(power(N//4))/z)
    cut = information(power(m)**2/z)
    bridge = A @ power(m-1) @ A.T
    close(bridge, np.linalg.matrix_power(R, m))
    close(np.sum(bridge**2), z)
    observed = information(bridge**2/z)
    pair = np.einsum("xy,yu,uv,vx->xyuv", Q, power(m-1),
                     Q, power(m-1)).reshape(4, 4)/z
    close(gaussian(pair, signal, b, True)[0], observed)
    assert abs(cut-observed) <= 16*delta/N+1.e-10
    return dict(N=N, b=b, cut=round(cut, 9), observed=round(observed, 9))


def main():
    # Alternating power series with the last included power even is a lower bound.
    x = Fraction("0.10330")
    lower = sum((-1)**(j+1)*x**j/j for j in range(1, 11))
    assert lower > Fraction("0.09830")
    rows = [test(N, seed) for N in (16, 32, 64) for seed in (1, 2)]
    split = [split_transfer(N, b, .004) for N in (16, 32) for b in (1.1, 1.5)]
    print(json.dumps(dict(examples=rows, split_transfer=split, log_threshold_verified=True,
                          gaussian_integrals=4*len(rows)), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
