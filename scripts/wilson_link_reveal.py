#!/usr/bin/env python3
"""Finite ring and moment checks for WILSON_LINK_REVEAL.md."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import ceil, exp, log
from pathlib import Path
import json
import os

for env in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[env] = '1'
import numpy as np

DATA = Path(__file__).resolve().parents[1]/'data'/'wilson_link_reveal.json'


def check(condition, name):
    if not condition:
        raise ArithmeticError(name)


def close(a, b, name):
    check(np.allclose(a, b, rtol=2e-9, atol=3e-13), name)


def quadrature(n):
    u, w = np.polynomial.legendre.leggauss(n)
    return (1+u)/2, w/2


def information(joint):
    base = joint.sum(axis=0, keepdims=True)*joint.sum(axis=1, keepdims=True)
    return float((joint*np.log(joint/base)).sum())


def one_mask(joint, states, selected, nodes, weights):
    """V, W, J at a fixed mask. Integrate over all possible revealed values."""
    missing = np.where(~selected)[0]
    if not len(missing):
        return np.zeros(3)
    labels = states[:, selected] @ (1 << np.arange(selected.sum()))
    totals = np.zeros(3)
    for label in np.unique(labels):
        take = labels == label
        block = joint[take]
        p_r = block.sum()
        totals[0] += p_r*information(block/p_r)
        mu0 = block.sum(axis=1)/p_r
        for col in block.T:
            mu1 = col/col.sum()
            mu = mu0[None, :] + nodes[:, None]*(mu1-mu0)[None, :]
            scores = np.zeros_like(mu)
            rate = 0.
            for e in missing:
                values = states[take, e]
                pm = mu @ values
                diff = float((mu1-mu0) @ values)
                ae = np.where(values[None, :] == 1, diff/pm[:, None], -diff/(1-pm[:, None]))
                close((mu*ae).sum(axis=1), 0, 'centered single-site score')
                scores += ae
                rate += weights @ ((1-nodes)*(mu*ae**2).sum(axis=1))
            totals[1] += col.sum()*rate
            totals[2] += col.sum()*(weights @ ((1-nodes)*(mu*scores**2).sum(axis=1)))
    v, w, j = totals
    check(w*w <= v*j+1e-13, 'projection bound per mask')
    check(j <= len(missing)*w+1e-13, 'diagonal bound')
    return totals


def pairing(joint, states, h, masks, bad, xy, purity):
    """Opposite-cut matching, including every pair of disclosure masks."""
    # At fixed endpoints y,y' sum prefix losses for one copy. For swapped
    # outputs the two independent copies have the same affinity, squared.
    p = joint.sum(axis=0)
    paths = joint/p
    one = xy/p
    center = np.sqrt(one).T @ np.sqrt(one)
    close(p @ (center**2) @ p, purity, 'exact matching')
    affinities = []
    unweighted = []
    for mask, fail in zip(masks, bad):
        prefix = np.zeros(len(paths), dtype=int)
        affinity = np.ones_like(center)
        cost = np.zeros_like(center)
        stopped = np.zeros_like(center)
        active = np.ones((1, len(p), len(p)), dtype=bool)
        for j in np.flatnonzero(mask):
            new = 2*prefix+states[:, j]
            marg = np.array([np.bincount(new, weights=c, minlength=2*(1+prefix.max()))
                             for c in paths.T]).T
            block = marg.reshape((-1, 2, len(p)))
            old = block.sum(axis=1)
            rooted = np.sqrt(block/old[:, None, :])
            loss = 1-np.einsum('ijk,ijl->ikl', rooted, rooted)
            cost += np.einsum('ij,ijk->jk', old, loss)
            average = (old[:, :, None]+old[:, None, :])/2
            overlap = np.sqrt(old[:, :, None]*old[:, None, :])
            active &= (2*overlap > average)
            stopped += (active*average*loss).sum(axis=0)
            active = np.repeat(active, 2, axis=0)
            affinity -= np.einsum('ij,ik,ijk->jk', np.sqrt(old), np.sqrt(old), loss)
            close(affinity, np.sqrt(marg).T @ np.sqrt(marg), 'prefix expansion')
            prefix = new
        check(np.all(1-affinity <= 2*stopped+1e-12), 'stopped upper')
        check(np.all(stopped <= 2*(1-affinity)+1e-12), 'stopped converse')
        if not fail:
            check(np.all(affinity <= center+1e-12), 'successful masks dominate')
        affinities.append(affinity)
        unweighted.append(p @ cost @ p)
    ps = np.array([.95**mask.sum()*.05**(~mask).sum() for mask in masks])
    avg = np.einsum('i,ijk->jk', ps, affinities)
    paired_loss = 1-p @ (avg**2) @ p
    check(ps[~bad].sum()**2*(1-purity) <= paired_loss+1e-12, 'two independent masks')
    check(1-p @ avg @ p <= ps @ unweighted+1e-12, 'remove prefix weight')
    check(1-purity <= 2*(ps @ unweighted)/ps[~bad].sum()+1e-12, 'ordinary ring bound')
    return len(masks)**2


def ring(gap_ratio, angle, h, s):
    """An exact enumerated binary Markov ring, with quadrature for u and t."""
    f = np.array([np.cos(angle), np.sin(angle)])
    K = gap_ratio*np.eye(2)+(1-gap_ratio)*np.outer(f, f)
    z = lambda m: 1+gap_ratio**m
    ext = np.linalg.matrix_power(K, s-h)
    m = 2*h+1
    states = np.array(list(product(range(2), repeat=m)))
    internal = np.prod(K[states[:, :-1], states[:, 1:]], axis=1)
    joint = internal[:, None]*ext[states[:, 0]]*ext[states[:, -1]]/z(2*s)
    close(joint.sum(), 1, 'ring law')
    xy = np.array([joint[states[:, h] == i].sum(axis=0) for i in range(2)])
    close(xy, np.linalg.matrix_power(K, s)**2/z(2*s), 'opposite cuts')
    delta = log(z(2*s-2*h)/z(2*s))
    check(information(xy) >= log(z(2*s))-1e-13, 'affinity lower bound')
    check(information(joint)-information(xy) <= 2*delta+1e-13, 'bridge cost')

    # Check the precise conditional likelihood moment on one side of the cut.
    ph = np.linalg.matrix_power(K, h)
    ps = np.linalg.matrix_power(K, s)
    moment = sum(ph[x, w]*ext[w, y]*ps[x, y]/z(2*s)
                 * ext[w, y]*f[x]/(ps[x, y]*f[w])
                 for x, w, y in product(range(2), repeat=3))
    close(moment, exp(delta), 'relative clock moment')

    nodes, weights = quadrature(56)
    masks = np.array(list(product((False, True), repeat=m)))
    size = masks.sum(axis=1)
    vwj = np.array([one_mask(joint, states, mask, nodes, weights) for mask in masks])
    T = log(20.)
    # A hidden path requires the middle and an entire arm to be missing.
    eta = (2*20.**(-h)-20.**(-2*h))/20
    bad = ~masks[:, :h+1].any(axis=1) | ~masks[:, h:].any(axis=1)
    close((.95**size*.05**(m-size))[bad].sum(), eta, 'separator probability')

    def evaluate(t):
        q = exp(-t)
        prob = (1-q)**size*q**(m-size)
        v, w, j = prob @ vwj
        if t > 0:
            derivative = (prob*(size*q/(1-q)-(m-size))) @ vwj[:, 0]
            close(w, -derivative, 'disclosure derivative')
        check(w*w <= v*j+1e-13, 'projected rate')
        return v, w, j

    v0 = evaluate(0.)[0]
    vt = evaluate(T)[0]
    close(v0, information(joint), 'initial information')
    check(vt <= eta*v0+2*delta+1e-13, 'final information')
    a = 0.
    for t, weight in zip(*quadrature(80)):
        _, w, j = evaluate(t*T)
        a += T*weight*j/w
    check(exp(-a)*v0 <= vt+1e-13, 'integrating factor')
    check((exp(-a)-eta)*log(z(2*s)) <= 2*delta+1e-13, 'trace bound')
    pairs = pairing(joint, states, h, masks, bad, xy, z(4*s)/z(2*s)**2)
    return dict(ratio=gap_ratio, angle=angle, h=h, s=s, masks=len(masks), mask_pairs=pairs,
                A=round(float(a), 8), retained_minus_bad=round(float(exp(-a)-eta), 8))


def tail_checks():
    # Real finite distributions with near and far channels, no Wilson input.
    rng = np.random.default_rng(53012)
    grid = np.array(list(product(range(3), repeat=4)))
    channels = np.eye(3)[grid].astype(float)
    cases = 0
    for _ in range(32):
        mu = rng.uniform(.1, 1, len(grid))
        mu /= mu.sum()
        a = rng.normal(size=len(grid))
        a -= mu @ a
        full, low, tail = [], [], []
        for k in range(4):
            prob = mu @ channels[:, k]
            full.append(channels[:, k] @ ((mu*a @ channels[:, k])/prob))
            x = grid[:, k] - mu @ grid[:, k]
            x /= np.sqrt(mu @ x**2)
            low.append(x*((mu*a) @ x))
            y = grid[:, k]**2 - mu @ grid[:, k]**2
            y = y-x*(mu @ (x*y))
            tail.append(y/np.sqrt(mu @ y**2))
        delta = max(np.sqrt(np.sum((mu*tail[k] @ channels[:, j])**2/(mu @ channels[:, j])))
                    for k, j in product(range(4), repeat=2) if k != j)
        def rates(listing):
            b = np.array(listing)
            return mu @ (b*b).sum(axis=0), mu @ b.sum(axis=0)**2
        w, j = rates(full)
        wd, jd = rates(low)
        check(abs((j-w)-(jd-wd)) <= 6*delta*w+1e-13, 'off-diagonal remainder')
        check(j/w <= 1+6*delta+max(jd-wd, 0)/wd+1e-13, 'polynomial ratio')
        cases += 1
    for n, b in product((1024, 10000, 1000000), (0., .5, 2., 10., 100.)):
        h = ceil(48*log(n))
        N, eps = (8*h+3)*n**3, n**-2
        alpha = 1/(64*(1+b))
        d = ceil(2/alpha*(54*b+4*log(9/alpha)+log(2*N/eps)))
        check(log(2)+54*b-alpha*d/2+4*log(1+2/np.expm1(alpha/2)) <= log(eps/N),
              'series tail budget')
        check(54/340*n**3*(17/20)**h <= n**-4, 'path count')
    return cases


def stationary(q, h, angle):
    """One-sided slab, exact conditioning, and all masks on a binary chain."""
    root = np.array([np.cos(angle), np.sin(angle)])
    K = q*np.eye(2)+(1-q)*np.outer(root, root)
    P = K*root[None, :]/root[:, None]
    m = h+1
    paths = np.array(list(product(range(2), repeat=m)))
    marginal = root**2
    probs = marginal[paths[:, 0]]*np.prod(P[paths[:, :-1], paths[:, 1:]], axis=1)
    close(probs.sum(), 1, 'stationary law')
    f = paths[:, 0]-marginal[1]
    norm2 = probs @ f**2
    bound2 = np.max(f**2)
    records = []
    for mask in np.array(list(product((False, True), repeat=m))):
        labels = paths[:, mask] @ (1 << np.arange(mask.sum()))
        for label in np.unique(labels):
            take = labels == label
            prob = probs[take]
            total = prob.sum()
            prob = prob/total
            g = f[take]-(prob @ f[take])
            var = prob @ g**2
            unobs = paths[take][:, ~mask]
            gain, lam = 0., 0.
            if unobs.shape[1]:
                means = prob @ unobs
                standardized = (unobs-means)/np.sqrt(means*(1-means))
                gram = (standardized.T*prob) @ standardized
                lam = np.linalg.eigvalsh(gram)[-1]
                gain = np.sum(((prob*g) @ standardized)**2)
            check(gain <= lam*var+1e-11, 'conditional Gram bound')
            records.append((mask.sum(), total, var, gain, lam))
    count, total, var, gain, lam = np.asarray(records).T
    T = log(20.)
    bad = 20.**(-m)
    for a in (1.25, lam.max()):
        e = 0.
        for u, weight in zip(*quadrature(64)):
            t, r = T*u, exp(-T*u)
            pm = total*(1-r)**count*r**(m-count)
            close((pm*(count*r/(1-r)-(m-count))) @ var, -(pm @ gain),
                  'stationary mask derivative')
            e += weight*T*exp(a*t)*(pm @ np.maximum(lam-a, 0))
        lower = (exp(-a*T)-bad)*norm2-exp(-a*T)*e*bound2
        check((1-q**h)*norm2 >= lower-1e-12, 'stationary gap comparison')
    check(exp(-lam.max()*T) > bad, 'positive stationary comparison')
    return len(records)


def rare_gate():
    """A rare but long sequence with a large spurious unstopped cost."""
    rho = .01
    a = 2*np.sqrt(rho*(1-rho))
    rows = []
    for length in (4, 8, 64, 4096):
        gate = 1./length
        # Conditional on opening the gate, opposite pins interchange
        # Bernoulli(rho) and Bernoulli(1-rho) at every step.
        aff = 1-gate+gate*a**length
        purity = (1+aff**2)/2
        full = length*gate*(1-a)/2
        stop = gate*(1-a)/2
        check(a < .4, 'exit on first biased link')
        check((1-2*stop)**2 <= purity and stop <= 2*(1-purity), 'rare gate comparison')
        if length <= 8:
            states = np.array(list(product((0, 1), repeat=length)))
            prob = np.prod(np.where(states, rho, 1-rho), axis=1)
            close(1-gate+gate*np.sqrt(prob*prob[::-1]).sum(), aff, 'complete gate')
        rows.append(dict(length=length, purity=round(float(purity), 9),
                         U=round(float(full), 9), stopped=round(float(stop), 9)))
    check(rows[-1]['U'] > .4 and rows[-1]['stopped'] < .0001, 'late losses removed')
    return rows


def retained_information():
    """A hard filter hides dependence from every ternary linear feature."""
    x = Fraction(414, 10000)
    check((1-x+x*x/2-x**3/6)*Fraction(199, 200)**4 > Fraction(940218, 10**6),
          'rounded retained budget')
    rows = []
    for depth, agreement in product((1, 2, 5, 7), (.5, .7, .9)):
        # Y is a fair pin, the first observed bit agrees with Y with the
        # stated probability, and the remaining symbols are iid uniform.
        states = np.array(list(product((0, 1), product((-1, 0, 1), repeat=depth))),
                          dtype=object)
        bit = states[:, 0].astype(int)
        ternary = np.array(states[:, 1].tolist())
        p = np.where(bit[:, None] == np.arange(2), agreement, 1-agreement)/(2*3**depth)
        # Reject Y=1 if every ternary symbol is nonzero. Every ternary
        # conditional mean is still zero on every surviving prefix.
        g = p.copy()
        g[(ternary != 0).all(axis=1), 1] = 0
        kappa = -log(g.sum())
        g /= g.sum()
        marg = g.sum(axis=0, keepdims=True)*g.sum(axis=1, keepdims=True)
        take = g > 0
        info = float(g[take] @ np.log(g[take]/marg[take]))
        first = np.stack([g[bit == i].sum(axis=0) for i in range(2)])
        fitted = information(first)
        gram = np.sqrt(g).T @ np.sqrt(g)
        purity = float(np.sum(gram**2))
        check(0 < info-fitted <= kappa+1e-12, 'conditional entropy correction')
        check(purity >= exp(-2*(fitted+kappa))-1e-12, 'retained purity')
        for j in range(depth):
            labels = bit*3**j+(ternary[:, :j]+1) @ (3**np.arange(j))
            for col in g.T:
                close(np.bincount(labels, weights=col*ternary[:, j]), 0,
                      'zero moments after conditioning')
        rows.append(dict(depth=depth, agreement=agreement, penalty=round(kappa, 9),
                         omitted=round(float(info-fitted), 9)))
    return rows


def entropy_caps():
    """Equation (21) on a ternary alphabet, including boundary minimizers."""
    def fit(m, B):
        theta = log((m+np.sqrt(4-3*m*m))/(2*(1-m)))
        u = min(max(-B, theta), B)
        z = 1+exp(u)+exp(-u)
        var = (z-1)/z-((exp(u)-exp(-u))/z)**2
        return log(z/3)-m*u, var, abs(theta) > B

    count, boundary = 0, 0
    for B, weight, m, n in product((1., 2., 6.), (.05, .35, .8),
                                    (-.995, -.35, .7), (.16, .81, .98)):
        R = 4*B
        c = (R-1+exp(-R))/R**2
        h, sigma, hit = fit(weight*m+(1-weight)*n, B)
        hm, _, hit_m = fit(m, B)
        hn, _, hit_n = fit(n, B)
        gain = h-weight*hm-(1-weight)*hn
        cap = weight*(1-weight)*(m-n)**2/(4*c*sigma)
        check(-1e-12 <= gain <= cap+1e-12, 'conditional entropy covariance cap')
        count += 1
        boundary += int(hit or hit_m or hit_n)
    check(0 < boundary < count, 'boundary cases included')
    return dict(cases=count, boundary=boundary)


def run():
    rows = [ring(q, a, h, 5 if h == 1 else 7)
            for q, a, h in product((.35, .65, .85), (.61, .785), (1, 2))]
    useful = sum(r['retained_minus_bad'] > 0 for r in rows)
    check(useful > 0, 'at least one positive contraction')
    pins = sum(stationary(q, h, .61) for q, h in product((.25, .65, .9), (1, 2, 3, 4)))
    return dict(stationary_pin_patterns=pins, mask_pairs=sum(r['mask_pairs'] for r in rows),
                rare_gate=rare_gate(), hard_filter=retained_information(),
                entropy_caps=entropy_caps(),
                scope='Finite transfer and comparison examples only. No Wilson purity is measured.',
                rings=rows, masks=sum(r['masks'] for r in rows), positive_comparisons=useful,
                polynomial_examples=tail_checks())


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    out = json.dumps(run(), sort_keys=True, indent=2)+'\n'
    if args.write:
        DATA.write_text(out)
    else:
        print(out, end='')
