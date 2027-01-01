"""Finite checks for WILSON_THERMAL_EXTENSION.md. No continuum mass estimate."""
if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')

import argparse
import itertools
import json
import math
import os
from pathlib import Path

for name in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[name] = '1'

import numpy as np


OUTPUT = Path(__file__).resolve().parents[1] / 'data' / 'wilson_thermal_extension.json'


def rounded(x):
    return float(f'{x:.9g}')


def cost(z, volume):
    return np.minimum(1., np.sqrt(np.maximum(z, 0.) / volume))


class Law:
    """A list of atoms with named observations, including deterministic overlaps."""

    def __init__(self, weights, **labels):
        weights = np.ravel(weights)
        keep = weights > 0
        self.p = weights[keep] / weights.sum()
        self.labels = {name: np.ravel(vals)[keep] for name, vals in labels.items()}
        self.cache = {'': 0.}
        assert abs(self.p.sum() - 1) < 1e-12

    def log_mass(self, labels):
        key = ''.join(sorted(set(labels)))
        if key not in self.cache:
            index = np.zeros(len(self.p), dtype=np.int64)
            for name in key:
                x = self.labels[name]
                index = index * (x.max() + 1) + x
            self.cache[key] = np.log(np.bincount(index, self.p)[index])
        return self.cache[key]

    def info(self, a, b, c=''):
        mass = self.log_mass
        return mass(a+b+c) + mass(c) - mass(a+c) - mass(b+c)

    def mean(self, value):
        return float(self.p @ value)


def transfer(beta):
    # Two spatial center spins coupled within a time slice.
    spins = np.array(list(itertools.product((-1, 1), repeat=2)))
    field = spins[:, 0] * spins[:, 1]
    kernel = np.exp(beta * (spins @ spins.T + (field[:, None]+field[None, :])/2))
    return kernel / np.linalg.eigvalsh(kernel)[-1]


def powers(kernel, period):
    out = [np.eye(len(kernel))]
    for _ in range(period):
        out.append(out[-1] @ kernel)
    return out


def cut_checks(kernel, q, period=28):
    """Check (1), (3), (4), (8), (9) by summing the joint law of all used cuts."""
    l = q + 2
    assert l < period / 4
    volume = period**3
    power = powers(kernel, period)
    count = len(kernel)
    trace = np.trace(power[period])
    times = list(range(l+1)) + [l+period//2]
    names = 'abcdefg'[:l+1]+'z'
    indices = np.indices((count,)*len(times)).reshape(len(times), -1)
    weight = np.ones(indices.shape[1])
    for j, t in enumerate(times):
        h = (times[(j+1) % len(times)]-t) % period
        weight *= power[h][indices[j], indices[(j+1) % len(times)]]
    assert abs(weight.sum()-trace) < 1e-12
    law = Law(weight, **dict(zip(names, indices)))
    x, y, z = indices[0], indices[q], indices[q+1]
    i = law.info('a', names[q], names[q+1])
    formula = np.log(power[q][x, y]*power[period][z, z] /
                     (power[q+1][x, z]*power[period-1][y, z]))
    assert np.max(np.abs(formula-i)) < 2e-12
    risk = law.mean(cost(i, volume))
    j_mean = law.mean(i)
    assert risk <= math.sqrt((j_mean+1/math.e)/volume)
    root_moment = law.mean(np.exp(i/2))
    trace_bound = np.trace(power[q]) / math.sqrt(trace)
    assert root_moment <= trace_bound + 1e-11
    for t in (0.125, 2., 10., 100., volume):
        assert j_mean <= math.sqrt(t*volume)*risk + (t+2)*trace_bound*math.exp(-t/2)+1e-11
    total = law.info('a', names[q], names[l]+'z')
    summed = np.zeros_like(total)
    eps = 1 / math.sqrt(math.e * volume)
    for j in range(q, l):
        step = law.info('a', names[j], names[j+1]+'z')
        left = law.info('a', names[j], names[j+1])
        correction = law.info('z', names[j], names[j+1])
        assert np.max(abs(step - left + correction)) < 2e-12
        assert law.mean(cost(left, volume)) <= risk + eps
        assert law.mean(cost(-correction, volume)) <= eps
        summed += step
    assert np.max(abs(total-summed)) < 2e-12
    assert law.mean(cost(total, volume)) <= (l-q)*(risk+2*eps)
    return dict(q=q, period=period, J=rounded(j_mean), R=rounded(risk),
                exp_half=rounded(root_moment), exp_half_bound=rounded(trace_bound))


def record_checks(beta, h, colors):
    """Two spins. Only one per slab is visible. Sum hidden trajectories exactly."""
    kernel = transfer(beta)
    period, r, u = 28, 8, 5
    t = r+u
    power = powers(kernel, period)
    states = np.array(list(itertools.product((0, 1), repeat=2)))

    def segment(bits, color):
        mat = np.diag((states[:, color] == bits[0]).astype(float))
        for bit in bits[1:]:
            mat = (mat @ kernel) * (states[:, color] == bit)
        return mat

    words = list(itertools.product((0, 1), repeat=h+1))
    a = np.array([segment(w, colors[0]) for w in words])
    b = np.array([segment(w, colors[1]) for w in words])
    paths = list(itertools.product((0, 1), repeat=2*h+1))
    l = np.array([segment(w[:h+1], colors[2]) for w in paths])
    d = np.array([segment(w[h:], colors[2]) for w in paths])
    first = np.einsum('axj,bjy->xayb', a @ power[r-2*h], b)
    second = power[u-h] @ l
    third = d @ power[period-t-h]
    joint = np.einsum('xayb,ryc,rcx->xaybcr', first, second, third)
    assert abs(joint.sum() - np.trace(power[period])) < 1e-11
    labels = dict(zip('xaybcr', np.indices(joint.shape)))
    law = Law(joint, **labels)
    info, mean = law.info, law.mean
    left = info('x', 'y', 'c')
    right = info('a', 'b', 'r')
    added = [info('x', 'r', 'c'), info('x', 'c', 'yr'),
             info('x', 'yb', 'ar'), info('a', 'y', 'br')]
    sub = [info('x', 'r', 'yc'), info('x', 'c', 'r'),
           info('a', 'y', 'xr'), info('xa', 'b', 'yr')]
    assert np.max(abs(left-right-sum(added)+sum(sub))) < 2e-11
    for term in added + sub:
        mu = mean(term)
        assert mu >= -1e-12
        assert (mean(abs(term))-mu)**2 <= 2*mu + 1e-12

    def H(j):
        return float((power[j]*power[period-j]*np.log(power[j])).sum()/np.trace(power[period]))

    tau = h*(H(r-2*h)-H(r-2*h+1)-H(period-1)+H(period))
    hidden = 4*beta*math.tanh(beta)**(h-1)
    assert mean(sum(added)) <= 2*tau+6*hidden+1e-10
    T = 7*tau+14*hidden
    total = mean(sum(added+sub))
    assert total <= T + 1e-10
    l1 = mean(abs(left-right))
    assert l1 <= total + 4*math.sqrt(max(0., total)) + 1e-10
    assert l1 <= T + 4*math.sqrt(T) + 1e-10
    volume = period**3
    assert abs(mean(cost(left, volume))-mean(cost(right, volume))) <= math.sqrt(l1/volume)+1e-10
    return dict(beta=beta, h=h, colors=colors, atoms=len(law.p),
                mean_absolute_log_difference=rounded(l1),
                sum_of_eight_means=rounded(total), upper_bound=rounded(T+4*math.sqrt(T)))


def sign_checks(beta, count=10):
    """Replace two cuts by independent draws given the same two exterior cuts."""
    kernel = transfer(beta)
    q, l, period = 2, 4, 24
    power = powers(kernel, period)
    joint = np.einsum('xy,yz,zw,wx->xyzw', power[q], power[l-q],
                      power[period//2], power[period//2-l])
    joint /= joint.sum()
    c = joint.sum(axis=(0, 1))
    prod = joint.sum(axis=0, keepdims=True)*joint.sum(axis=1, keepdims=True)/c
    z = np.log(joint/prod)
    bits = np.array(list(itertools.product((-1, 1), repeat=count)))
    sites = np.arange(count)
    means = .48*np.cos((np.arange(4)[:, None]+1)*(sites[None, :]+.4))
    readings = np.sign(means)
    draws = np.prod((1+means[:, None, :]*bits[None, :, :])/2, axis=2)
    assert np.max(abs(draws.sum(axis=1)-1)) < 1e-12
    conditional = np.einsum('xyzw,xk->zwk', joint, draws)/c[:, :, None]
    A = float(2**count*np.sum(c[:, :, None]*conditional**2))
    scores = np.abs(readings @ bits.T / count)
    actual = np.einsum('xyzw,xk->yk', joint, draws)
    null = np.einsum('xyzw,xk->yk', prod, draws)
    for t in np.linspace(0, 1, 101):
        bad = joint[z > count*t*t/8].sum()
        assert null[scores > t].sum() <= math.sqrt(2*A)*math.exp(-count*t*t/4) + 1e-11
        assert actual[scores > t].sum() <= bad+math.sqrt(2*A)*math.exp(-count*t*t/8)+1e-11
    raw = float(np.sum(actual*scores))
    upper = float(np.sum(joint*cost(z, count/8)))+2*math.sqrt(math.pi*A/count)
    assert raw <= upper + 1e-10
    # Here the right readings are already signs, so no second draw is needed.
    tally = ((readings @ bits.T + count)/2).astype(int)
    hist = np.bincount(tally.ravel(), weights=actual.ravel(), minlength=count+1)
    fair = np.array([math.comb(count, k)/2**count for k in range(count+1)])
    assert np.all(hist > 0) and abs(hist.sum()-1) < 1e-12
    volume = period**3
    count_risk = float(hist @ cost(np.log(hist/fair), volume))
    conditional_risk = float((joint*cost(z, volume)).sum())
    eps = 1/math.sqrt(math.e*volume)
    assert raw <= 2*math.sqrt(volume/count)*count_risk+2*math.sqrt(math.pi/count)+1e-11
    assert count_risk <= conditional_risk+2*eps+math.sqrt((math.log(A)+1/math.e)/volume)+1e-11
    return dict(beta=beta, signs=count, second_moment=rounded(A),
                agreement_histogram=[rounded(x) for x in hist], count_risk=rounded(count_risk),
                mean_absolute_score=rounded(raw), tail_thresholds=101)


def product_sign_checks(count=256, lam=.32):
    """Independent binary rings. Both readings are the spin on its own cut."""
    q, l, period = 2, 3, 24
    volume = period**3
    assert l == q+1 and l < period/4 and count <= volume
    spin = np.array([-1., 1.])
    kernel = (1 + lam * np.outer(spin, spin)) / 2
    power = powers(kernel, period)
    # The two exterior cuts z,w are at times l and l + period/2.
    joint = np.einsum('xy,yz,zw,wx->xyzw', power[q], power[l-q],
                      power[period//2], power[period//2-l])
    joint /= joint.sum()
    c = joint.sum(axis=(0, 1))
    left = joint.sum(axis=1)
    right = joint.sum(axis=0)
    null = left[:, None, :, :] * right[None, :, :, :] / c
    A = float(2*np.sum(left**2 / c))**count

    def binomial(n, p):
        law = np.array([math.comb(n, j)*p**j*(1-p)**(n-j) for j in range(n+1)])
        assert abs(law.sum()-1) < 1e-12
        return law

    def agreements(pair):
        return binomial(count, float(np.trace(pair.sum(axis=(2, 3)))))

    hist = agreements(joint)
    independent = agreements(null)
    fair = binomial(count, .5)
    scores = 2*np.arange(count+1)/count - 1
    correlation = (lam**q + lam**(period-q)) / (1 + lam**period)
    assert abs(hist @ scores - correlation) < 1e-12 and A >= 1
    raw = float(hist @ abs(scores))
    count_risk = float(hist @ cost(np.log(hist/fair), volume))
    for t in np.linspace(0, 1, 101):
        tail = independent[abs(scores) > t].sum()
        assert tail <= math.sqrt(2*A)*math.exp(-count*t*t/4) + 1e-13

    # With z at q+1, the one-spin information in (1) depends only on
    # agreements x=y and y=z. Sum the exact four-category multinomial law
    # by conditioning first on the number of agreements x=y.
    single = joint.sum(axis=3)
    ratio = np.log(single*single.sum(axis=(0, 1)) /
                   (single.sum(axis=1)[:, None, :] * single.sum(axis=0)))
    cells = np.zeros((2, 2))
    logs = np.zeros_like(cells)
    for x, y, z in np.ndindex(single.shape):
        i, j = int(x == y), int(y == z)
        if cells[i, j]:
            assert abs(ratio[x, y, z]-logs[i, j]) < 1e-12
        cells[i, j] += single[x, y, z]
        logs[i, j] = ratio[x, y, z]
    assert np.max(abs(hist-binomial(count, cells[1].sum()))) < 1e-12

    def group(n, i):
        law = binomial(n, cells[i, 1]/cells[i].sum())
        k = np.arange(n+1)
        return law, k*logs[i, 1] + (n-k)*logs[i, 0]

    risk = 0.
    for k, mass in enumerate(hist):
        p, a = group(k, 1)
        r, b = group(count-k, 0)
        risk += mass * (p @ cost(a[:, None]+b, volume) @ r)
    eps = 1/math.sqrt(math.e*volume)
    transport = (l-q)*(risk+2*eps)
    score_upper = math.sqrt(8*volume/count)*transport + 2*math.sqrt(math.pi*A/count)
    hist_upper = 2*math.sqrt(volume/count)*count_risk + 2*math.sqrt(math.pi/count)
    risk_upper = transport + 2*eps + math.sqrt((math.log(A)+1/math.e)/volume)
    assert 0 < float(hist @ scores) <= raw <= min(score_upper, hist_upper)
    assert max(score_upper, hist_upper) < 1
    assert 0 < count_risk <= risk_upper < 1
    return dict(model='independent binary rings', signs=count, period=period, q=q, l=l,
                one_spin_ratio=lam, second_moment=rounded(A), R=rounded(risk),
                count_risk=rounded(count_risk), count_risk_upper=rounded(risk_upper),
                correlation=rounded(hist @ scores), mean_absolute_score=rounded(raw),
                score_upper_6=rounded(score_upper), score_upper_6a=rounded(hist_upper))


def rare_block(period, delta=2):
    q = math.ceil(math.log(period))
    n = period**3//q
    rho = period**(-delta/2)

    def h(t):
        return math.fsum((1+a*math.exp(-t/q))*(1+a*math.exp(-(period-t)/q))
                         / (2*(1+math.exp(-period/q))) * math.log((1+a*math.exp(-t/q))/2)
                         for a in (-1, 1))

    j = h(q)-h(q+1)-h(period-1)+h(period)
    limit = math.atanh(math.exp(-1))*math.exp(-1)
    mean = rho*n*j
    assert .7*limit < q*j < 1.1*limit
    return dict(P=period, delta=delta, q=q, spins=n, R_upper=rounded(rho),
                J=rounded(mean), J_over_D249_scale=rounded(mean/period**(3-delta)),
                q_times_one_spin_J=rounded(q*j))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='Update the checked JSON record')
    args = parser.parse_args()
    rows = (.17, .53, 1.1)
    result = dict(
        scope='Finite transfer examples and scalar arithmetic only. No Wilson power saving or continuum gap.',
        cuts=[dict(beta=b, **cut_checks(transfer(b), q)) for b in rows for q in (2, 3)],
        records=[record_checks(b, h, colors) for b in rows for h in (1, 2)
                 for colors in ((0, 1, 0), (1, 1, 0))],
        signs=[sign_checks(b) for b in rows],
        product_signs=product_sign_checks(),
        comparison=[rare_block(k) for k in (128, 1024, 65536, 2**24, 2**32)],
        limit_q_times_one_spin_J=rounded(math.atanh(math.exp(-1))*math.exp(-1)))
    output = json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + '\n'
    if args.write:
        OUTPUT.write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
