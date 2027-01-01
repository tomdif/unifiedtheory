"""Check cut memory against exact time-chain matrices and refined Gaussian mode sums."""
import argparse
from collections import Counter
import json
from math import ceil, cosh, exp, log, pi, sqrt, tanh
from pathlib import Path

import mpmath as mp
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1]/"data/wilson_gaussian_cut_memory.json"


def rounded(x):
    return float(f"{float(x):.9g}")


def near(x, y):
    assert np.allclose(x, y, rtol=5e-9, atol=2e-11), (x, y)


def time_check(p, d, a, mass, k, counts):
    # Sample the complete inverse precision, without reducing the steps to AR(1).
    length = p*d
    lam = mass**2+4*d**2*np.sum(np.sin(np.pi*np.array(k)/length)**2)
    ident = np.eye(length)
    step = np.roll(ident, 1, axis=0)
    precision = (2+lam/d**2)*ident-step-step.T
    cov = np.linalg.inv(precision)[::a*d, ::a*d]
    xx, xy, yy = cov[::2, ::2], cov[::2, 1::2], cov[1::2, 1::2]
    whiten = np.linalg.solve(np.linalg.cholesky(xx), xy)
    whiten = np.linalg.solve(np.linalg.cholesky(yy), whiten.T).T
    sv = np.linalg.svd(whiten, compute_uv=False)
    energy = 2*d*np.arcsinh(sqrt(lam)/(2*d))
    u = np.abs(np.cos(2*np.pi*a*np.arange(len(sv))/p))/cosh(a*energy)
    near(sv, np.sort(u)[::-1])
    counts["time_matrices"] += 1
    # Generate the exact linear conditional means for one full sweep.
    predict = xy@np.linalg.solve(yy, xy.T)@np.linalg.inv(xx)
    for j in (1, 2, 5):
        cross = np.linalg.matrix_power(predict, j)@xx
        block = np.block([[xx, cross.T], [cross, xx]])
        sign, ld = np.linalg.slogdet(block)
        assert sign > 0
        info = np.linalg.slogdet(xx)[1]-.5*ld
        near(info, -.5*np.log1p(-u**(4*j)).sum())
        counts["entropy_determinants"] += 1


def spatial_multiplicities(k):
    # Multiplicity by squared radius, including signs, on [-k,k]^3.
    r, n = np.unique(np.arange(-k, k+1, dtype=np.int64)**2, return_counts=True)
    w = np.zeros(3*k*k+1, dtype=np.int64)
    pairs = (r[:, None]+r).ravel()
    pair_weights = (n[:, None]*n).ravel()
    for x, count in zip(r, n):
        w += np.bincount(pairs+x, pair_weights*count, minlength=len(w)).astype(np.int64)
    assert w.sum() == (2*k+1)**3
    used = np.flatnonzero(w)
    return used, w[used]


def modes(p, a, regime, j, space, counts):
    k = p//2
    if regime == "fixed":
        mass, b, chi = .75, a*tanh(a*.75)/.75, 0.
    elif regime == "crossover":
        mass, b, chi = .5/sqrt(j), a*a, exp(-.5*a*a)
    else:
        mass, b, chi = 1/p, a*a, 1.
    radii, w = space
    energy = np.sqrt(mass**2+(2*pi/p)**2*radii)
    space_power = np.cosh(a*energy)**(-4*j)
    freq, mult = np.unique(np.abs(np.arange(-p//(4*a), p//(4*a))), return_counts=True)
    assert mult.sum() == p//(2*a) and p % (4*a) == 0
    time_power = np.cos(2*pi*a*freq/p)**(4*j)
    r2 = time_power[:, None]*space_power[None, :]
    assert r2.min() >= 0 and r2.max() < 1
    info = -.5*(mult@np.log1p(-r2)@w)
    variance = mult@r2@w
    assert variance <= 2*info*(1+1e-11)
    log_diag = mult@(-.5*np.log1p(-r2*r2)+r2/(1+r2))@w
    assert info <= log_diag*(1+1e-11) and log_diag <= 2*info*(1+1e-11)
    # Deterministic series tail in exact arithmetic, independent of roundoff.
    x = exp(-8*pi*a*j/p)
    base = 2*exp(-2*pi*a*(k+1)/p)
    assert base**(4*j) < .5
    tail = (p//(2*a))*(24*(k+1)**2+2)*base**(4*j)*(1+x)/(1-x)**3
    assert 0 < tail < info*1.e-10
    rho = 1/cosh(a*mass)
    series = float(mp.polylog(3, chi)/chi) if chi else 1.
    leading = p**4*rho**(4*j)*series/(128*pi**2*a*b**1.5*j**2)
    counts["refined_sums"] += 1
    return dict(side=p, spacing=a, sweeps=j, regime=regime, mass=rounded(mass),
                information=rounded(info), log_return_mean=rounded(log_diag),
                variance=rounded(variance), ratio_to_asymptotic=rounded(info/leading),
                omitted_information_bound=rounded(tail))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    for p in (8, 16):
        for d in (1, 2, 4):
            for a in (1, 2):
                for mass in (.75, 1/p):
                    for k in ((0, 0, 0), (1, 0, 1), (1, 2, 3)):
                        time_check(p, d, a, mass, k, counts)
    examples = []
    for p in (64, 128, 256):
        space = spatial_multiplicities(p//2)
        j = ceil(4*log(p))
        for a in (1, 2):
            for regime in ("fixed", "crossover", "regulator"):
                examples.append(modes(p, a, regime, j, space, counts))
    result = {"scope": "Free Gaussian scalar. Floating point. Tail bound excludes roundoff.",
              "counts": counts, "examples": examples}
    record = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
