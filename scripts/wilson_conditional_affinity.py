#!/usr/bin/env python3
"""Finite checks for WILSON_CONDITIONAL_AFFINITY.md."""
import argparse
from itertools import product
import json
from math import exp, floor, log, sqrt
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")

TOL = 2e-10


def close(x, y):
    assert np.allclose(x, y, atol=TOL, rtol=TOL), (x, y)


def rounded(x):
    return round(float(x), 9) or 0.0


def kl(p, q):
    assert np.all(p > 0) and np.all(q > 0)
    return (p*np.log(p/q)).sum()


def reset(pi, rate, t):
    h = np.sqrt(pi)
    proj = np.outer(h, h)
    return proj + exp(-rate*t)*(np.eye(len(pi))-proj)


def site(energy, activity, t):
    return reset([1-activity, activity/2, activity/2], energy, t)


def channel(k, s, u):
    t = k(u)*k(s-u)
    return t / np.diag(k(s))[:, None]


def kernel(k, s, r, u):
    return np.sqrt((k(r)**2) @ channel(k, s, u))


def transfer_check(step, s=16, r=2, u=3, m=3):
    """Count triples, evaluate the two conditional laws and sum decorated rings."""
    assert np.all(step > 0)
    close(step, step.T)
    assert np.linalg.eigvalsh(step).min() > -TOL
    close(np.linalg.norm(step, 2), 1.)
    k = lambda n: np.linalg.matrix_power(step, n)
    z = lambda n: np.trace(k(n))
    mu = np.diag(k(s))/z(s)
    mu2 = np.outer(mu, mu)
    h = np.sqrt(mu)
    long = channel(k, s, u)
    close(long.sum(axis=1), 1.)
    close(mu[:, None]*long, long.T*mu)

    def triple(v, w):
        return k(v)[:, :, None]*k(w)[None, :, :]*k(s-v-w)[:, None, :]/z(s)

    def increment(v, w):
        p = triple(v, w)
        return kl(p, p.sum(1)[:, None, :]*p.sum(0)[None, :, :]/mu[None, None, :])

    def delta(v):
        pair = k(v)*k(s-v)/z(s)
        return np.sum(pair*np.log(k(s-v)/np.diag(k(s))[:, None]))

    err = lambda v: log(z(s-v)/z(s))
    for v in (r, u, r+u):
        assert -TOL <= delta(v) <= err(v)+TOL

    b = kernel(k, s, r, u)
    p = triple(r, u)
    trial = k(r)[:, :, None]**2*long[None, :, :]/z(2*r)
    rho, nu = p.sum(1), trial.sum(1)
    close(rho.sum(0), mu)
    close(rho.sum(1), mu)
    close(trial.sum(), 1.)
    close(nu, b**2/z(2*r))
    tau = np.sqrt(nu*mu2)
    tau /= tau.sum()
    cond = kl(p, trial*rho[:, None, :]/nu[:, None, :])
    j = increment(r, u)
    gm = 2*log(h @ b @ h)
    go = 2*log(np.linalg.norm(b, 2))
    heat = log(z(2*r))
    close(j, gm+2*(delta(r+u)-delta(u))-2*kl(rho, tau)-cond)
    close(j+kl(p, trial)+kl(rho, mu2), heat+2*(delta(r+u)-delta(u)))

    scaled = tau.copy()
    for _ in range(10000):
        scaled *= (mu/scaled.sum(1))[:, None]
        scaled *= (mu/scaled.sum(0))[None, :]
        if np.max(np.abs(scaled.sum(1)-mu)) < 1e-13:
            break
    close(scaled.sum(0), mu)
    close(scaled.sum(1), mu)
    fixed = heat-kl(scaled, nu)-kl(scaled, mu2)
    assert min(np.diff([j-2*err(r+u), fixed, gm, go, heat])) >= -TOL
    assert go >= -TOL
    assert np.all(kernel(k, s, r+1, u) <= step @ b + TOL)
    inc = [increment(i, 1) for i in range(r, r+u)]
    assert np.max(np.diff(inc)) <= TOL
    close(sum(inc), j+delta(u)-u*delta(1))
    assert sum(inc) <= fixed+2*err(r+u)+TOL
    assert err(r+u) <= (r+u)/(s-2*r)*(heat-log(z(s)))+TOL

    normed = k(r)/np.sqrt(mu2)
    mean = normed @ long.T
    second = normed**2 @ long.T
    base = (mu2*mean).sum()
    var = second-mean**2
    assert var.min() >= -TOL
    defect = (mu2*var/(np.sqrt(second)+mean)).sum()
    close(base, h @ k(r) @ h)
    close(2*log(1+defect/base), gm-2*log(base))
    assert -TOL <= -log(base) <= err(r)+TOL

    # Integrate each private z by summing the conditional midpoint law.
    n = len(mu)
    decorated = np.zeros((n, n))
    for x, xp, zz in product(range(n), repeat=3):
        weights = k(r)[x]*k(r)[xp]*long[:, zz]
        prob = weights/weights.sum()
        ratio = k(r)[x]/k(r)[xp]
        egamma = sqrt((prob @ ratio)*(prob @ (1/ratio)))
        assert egamma >= 1-TOL
        decorated[x, xp] += weights.sum()*egamma
    close(decorated, b @ b.T)
    close(np.diag(decorated), np.diag(k(2*r)))
    assert np.all(decorated+TOL >= k(2*r))
    total = 0.
    for cut in product(range(n), repeat=m):
        total += np.prod([decorated[cut[i-1], cut[i]] for i in range(m)])
    close(total, np.trace(np.linalg.matrix_power(b @ b.T, m)))
    psi = log(total/z(2*r*m))
    assert abs(psi/m-go) <= heat/m+TOL
    return {name: rounded(value) for name, value in
            dict(J=j, marginal=fixed, reference=gm, operator=go, trace=heat,
                 variance_ratio=defect/base, bridge_pressure=psi/m).items()}


def label_checks():
    """Two translation labels suffice to check the relabelled product identities."""
    p, t, r = 10, 2, 3
    factors = [lambda v: reset([.5, .5], 1/sqrt(p), v),
               lambda v: site(.25, .2, v), lambda v: site(.8, .03, v)]
    states = list(product(range(2), range(3), range(3)))
    perm = [states.index((g, y[g], y[1-g])) for g, *y in states]
    shift = [states.index((1-g, b, a)) for g, a, b in states]

    def joint(v):
        a, b, c = [f(v) for f in factors]
        return np.kron(a, np.kron(b, c))[np.ix_(perm, perm)]

    close(joint(t) @ joint(p-t), joint(p))
    close(joint(t)[np.ix_(shift, shift)], joint(t))
    parts = [kernel(f, p, r, t) for f in factors]
    b = kernel(joint, p, r, t)
    close(b, np.kron(parts[0], np.kron(parts[1], parts[2]))[np.ix_(perm, perm)])
    close(log(np.linalg.norm(b, 2)), sum(log(np.linalg.norm(a, 2)) for a in parts))
    obs = np.array([[0, 1, -1][y0] for g, y0, y1 in states])
    jointlaw = joint(t)*joint(p-t)/np.trace(joint(p))
    corr = obs @ jointlaw @ obs
    a = lambda v: .5+.5*exp(-v/sqrt(p))
    same = 2*a(t)*a(p-t)/(1+exp(-sqrt(p)))

    def cov(e, alpha):
        return (alpha*(exp(-t*e)+exp(-(p-t)*e))
                +2*(1-alpha)*exp(-p*e))/(1+2*exp(-p*e))

    close(corr, same*(cov(.25, .2)+cov(.8, .03))/2)
    assert np.all(jointlaw > 0)
    close(np.trace(joint(p)), (1+exp(-sqrt(p)))*(1+2*exp(-p*.25))*(1+2*exp(-p*.8)))
    return dict(states=len(states), correlation=rounded(corr), same_label=rounded(same))


def activity_checks():
    # The continuous majorant sup_{t>=0} (sqrt(t)-tE) = 1/(4E)
    # gives d(E) <= the envelope for the integer clocks in the note.
    size = 16**3
    acc, discrepancy, selected = 0., [], 0
    for j in range(1, size+1):
        e = (j/size)**(1/3)
        d = exp(-1/(4*e))
        after = acc+d
        take = floor(after)-floor(acc)
        assert take in (0, 1)
        selected += take
        acc = after
        discrepancy.append(acc-selected)
        for q in (1, 2, 5, 11, 31, 100):
            assert d*exp(-q*e) <= exp(-sqrt(q))*(1+TOL)
    assert min(discrepancy) >= 0 and max(discrepancy) < 1
    for p, e in product((6, 12, 20), (.04, .37, 1.)):
        k = lambda t: site(e, exp(-p*p), t)
        close(np.trace(k(p)), 1+2*exp(-p*e))
        assert np.max(np.abs(channel(k, p, 1)-np.eye(3))) < 1e-10
        assert np.max(np.abs(kernel(k, p, 2, 1)-np.diag([1., exp(-2*e), exp(-2*e)]))) < 1e-7
    columns = {}
    for q in (32, 64, 128):
        e = 1/q
        alpha = .25*exp(-1/e)
        pi = np.array([1-alpha, alpha/2, alpha/2])
        a = exp(-e)
        b = np.sqrt(a*site(e, alpha, q)**2+(1-a)*np.outer(np.diag(site(e, alpha, 2*q)), pi))
        normsq = b[:, 0] @ b[:, 0]
        assert normsq >= (1-alpha)**2+2*(1-a)*(1-alpha)*exp(-2*q*e)-TOL
        assert normsq >= 1+.2/q
        assert 2*log(np.sqrt(pi) @ b @ np.sqrt(pi)) <= 10*sqrt(alpha)+TOL
        columns[str(q)] = rounded(q*log(normsq))
    return dict(labels=size, selected=selected, nearly_diagonal_sites=9,
                q_times_log_squared_column_norm=columns)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    features = np.array([[2., .3, .5], [.4, 1., .8], [.2, .7, 1.5]])
    mat = features @ features.T
    steps = [mat/np.linalg.norm(mat, 2), site(.08, .03, 1), site(.43, .45, 1),
             np.outer(np.sqrt([.2, .8]), np.sqrt([.2, .8]))]
    data = dict(scope="Finite probability identities and positive time transfers only.",
                transfers=[transfer_check(step) for step in steps],
                translation=label_checks(), activity=activity_checks())
    result = json.dumps(data, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_conditional_affinity.json").write_text(result)
    print(result, end="")

