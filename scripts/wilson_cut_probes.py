#!/usr/bin/env python3
"""Finite numerical tests of the greedy Wilson cut probes on positive transfers."""
import argparse
import json
from pathlib import Path

import numpy as np

TOL = 1e-9
OUTPUT = Path(__file__).resolve().parents[1] / "data" / "wilson_cut_probes.json"


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def close(a, b, label):
    check(np.max(np.abs(a - b)) < TOL, label)


def psd(x, label):
    close(x, x.T, label + " symmetry")
    check(np.min(np.linalg.eigvalsh(x)) >= -TOL, label)


def null_basis(x):
    _, values, vt = np.linalg.svd(x, full_matrices=True)
    return vt[np.count_nonzero(values > 1e-11):].T


def transfer(n, model):
    i = np.arange(1., n+1)
    a = np.stack([1 + (i*j % 11)/11 for j in (2, 3, 7)], axis=1)
    p = np.diag(1 + i/(n*4)) + model*(a @ a.T)/(10*n)
    p /= np.linalg.eigvalsh(p)[-1]
    check(np.min(p) > 0, "strict positivity")
    psd(p, "transfer")
    return p


def test(n, model, t, power, steps):
    p = transfer(n, model)
    vals, vec = np.linalg.eigh(p)
    check(vals[0] > 0 and 0 < t and t % 2 == 0, "clock and energies")
    close(vals[-1], 1., "Perron normalization")
    pt = np.linalg.matrix_power(p, t)
    d = np.diag(pt)
    d2 = np.diag(pt @ pt)
    z, z2 = d.sum(), d2.sum()
    pi, pi2 = d/z, d2/z2
    root = np.sqrt(pi)
    gram = (pt / np.sqrt(np.outer(d, d)))**power
    spec, basis = np.linalg.eigh(gram)
    check(spec[0] > 0, "feature rank")
    v = basis * np.sqrt(spec)
    close(v @ v.T, gram, "feature Gram")
    close(np.diag(gram), 1., "unit features")
    a = v.T @ (pi[:, None]*v)
    close(a.trace(), 1., "trace normalization")
    weighted = root[:, None]*gram*root[None, :]
    if power == 1:
        close(weighted, pt/z, "linear weighted Gram")
    else:
        opposite = pt**2 / d2[:, None]
        close(opposite.sum(axis=1), 1., "opposite kernel")
        features = (vec[:, :, None]*vec[:, None, :]).reshape(n, n*n)
        energy = np.log(vals)[:, None] - np.log(vals)[None, :]
        weights = vals[:, None]**(2*t) / z2
        full = (features*(weights*np.exp(-t*energy)).ravel()) @ features.T
        close(full, pt**2/z2, "signed Laplace identity")
        thresholds = (-0.05, 0., 0.03, 0.2)
        bands = [(theta, (features*(weights*(energy <= theta)).ravel()) @ features.T)
                 for theta in thresholds]
    pins = []
    q = np.eye(n)
    predicted = 1.
    records = []
    for k in range(steps+1):
        b = q @ a @ q
        norm = np.linalg.eigvalsh(b)[-1]
        err = 2/(k+2)
        check(norm <= err + TOL, "operator residual")
        potential = np.trace(np.linalg.solve(np.eye(n) - k*b/2, b))
        close(potential, predicted, "rank-one update identity")
        check(-TOL <= potential <= 1 + TOL, "potential")
        if pins:
            cols = gram[:, pins]
            small = gram[np.ix_(pins, pins)]
            approx = cols @ np.linalg.pinv(small, rcond=1e-13) @ cols.T
        else:
            approx = np.zeros_like(gram)
        close(approx, v @ (np.eye(n)-q) @ v.T, "Nystrom projection")
        ritz = root[:, None]*approx*root[None, :]
        residual = weighted-ritz
        psd(ritz, "Ritz positivity")
        psd(residual, "lower sandwich")
        psd(err*np.eye(n)-residual, "upper sandwich")
        hs2 = np.sum(residual**2)
        close(np.linalg.eigvalsh(residual), np.linalg.eigvalsh(b), "residual spectrum")
        check(hs2 <= err*residual.trace()+TOL and hs2 <= err+TOL, "HS residual")
        if power == 1 and k:
            mu = np.linalg.eigvalsh(ritz)[::-1]
            check(mu[0] > 0, "Ritz denominator")
            check(np.all(vals[::-1]**t <= (mu+err)/mu[0]+TOL), "Ritz ratio")
            check(np.all(vals[::-1]**t >= mu/(mu[0]+err)-TOL), "Ritz lower bound")
            check(mu[0]-TOL <= 1/z <= mu[0]+err+TOL, "trace bracket")
        if power == 2:
            center = null_basis(pi2[None, :])
            constraints = np.vstack([pi2, opposite[pins]])
            zero = null_basis(constraints)
            check(zero.shape[1] > 0, "nontrivial zero-probe space")
            close(constraints @ zero, 0., "center and opposite means")
            approx_form = pi[:, None]*approx*pi[None, :]
            close(approx_form @ zero, 0., "vanishing pin form")
            # D has norm at most one on the original ring. Use that same
            # ring for fourth moments of each test column, including rare cuts.
            rem = (z**2/z2) * (pi[:, None]*(gram-approx)*pi[None, :])
            psd(np.diag(pi2)-rem, "longer ring contraction")
            readings = np.column_stack([center, zero, np.eye(n)-pi2[None, :]])
            losses = np.sum(readings * (rem @ readings), axis=0)
            fourth = np.sqrt((z**2/z2)*err * (pi2 @ (readings**4)))
            check(np.all(losses <= fourth + TOL), "fourth moment residual")
            for theta, mass in bands:
                factor = np.exp(t*theta)*z**2/z2
                excess = factor*(approx_form+err*np.diag(pi))-mass
                psd(center.T @ excess @ center, "all centered signed bands")
                psd(zero.T @ (factor*err*np.diag(pi)-mass) @ zero, "zero-probe band")
        records.append(dict(pins=k, potential=round(float(potential), 8),
                            residual_norm=round(float(norm), 8), hs_squared=round(float(hs2), 8)))
        if k == steps:
            break
        mid = np.eye(n)-(k+1)*b/2
        check(np.linalg.eigvalsh(mid)[0] > 0, "next resolvent exists")
        r = np.linalg.inv(mid)
        w = v @ q
        rw = w @ r
        scores = np.full(n, -np.inf)
        for i in range(n):
            if i not in pins:
                den = rw[i] @ w[i]
                check(den > 0, "greedy denominator")
                scores[i] = (rw[i] @ b @ rw[i])/den
        pick = int(np.argmax(scores))
        check(scores[pick] >= np.trace(r @ b)-potential-TOL, "potential decrease")
        predicted = np.trace(r @ b)-scores[pick]
        pins.append(pick)
        direction = w[pick] / np.linalg.norm(w[pick])
        q -= np.outer(direction, direction)
        close(q @ q, q, "orthogonal projection")
    return dict(size=n, model=model, time=t, entrywise_power=power,
                selected=pins, initial=records[0], final=records[-1])


def rare_control(n, t=4):
    # Symmetry exchanges any two excited sites left out of the pin list.
    p = np.diag([1.] + [n**(-1/t)]*n) + 1e-6*np.ones((n+1, n+1))/n
    p /= np.linalg.eigvalsh(p)[-1]
    pt = np.linalg.matrix_power(p, t)
    diagonal = np.diag(pt @ pt)
    ratio = pt.trace()**2/diagonal.sum()
    check(ratio < 4.01, "rare control trace")
    pi = diagonal/diagonal.sum()
    f = np.zeros(n+1)
    f[-2:] = [-1, 1]
    f /= np.sqrt(pi @ f**2)
    close(pi @ f, 0., "rare centered")
    close((pt**2 @ f / diagonal)[:-2], 0., "rare zero responses")
    vals, vec = np.linalg.eigh(p)
    energy = np.log(vals)[:, None]-np.log(vals)[None, :]
    coeff = vec.T @ (f[:, None]*vec)
    mass = vals[:, None]**(2*t)*coeff**2/diagonal.sum()
    close(mass.sum(), 1., "rare total mass")
    low = float(mass[energy <= .01].sum())
    check(low > .99999 and pi @ f**4 > n*n/3, "rare limitation")
    return dict(excited=n, pins=n-1, ratio=round(float(ratio), 7),
                fourth_moment=round(float(pi @ f**4), 4), band=round(low, 9))


def record():
    steps = 6
    cases = [test(n, model, t, power, steps) for n, model in ((9, .4), (12, 1.2))
             for t in (2, 4, 8) for power in (1, 2)]
    return dict(scope="Floating-point finite transfer checks only. No Wilson integral or mesh limit.",
                tolerance=TOL, greedy_updates=len(cases)*steps,
                centered_band_checks=len(cases)//2*(steps+1)*4,
                zero_probe_band_checks=len(cases)//2*(steps+1)*4,
                rare_controls=[rare_control(n) for n in (4, 16, 64)], examples=cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    text = json.dumps(record(), indent=2, sort_keys=True, allow_nan=False) + "\n"
    if args.write:
        OUTPUT.write_text(text)
    print(text, end="")
