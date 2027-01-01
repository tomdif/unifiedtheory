#!/usr/bin/env python3
"""Finite checks of the Fourier and box identities in WILSON_BALANCED_COUNTS.md."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import erf, exp, pi, sqrt
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def axial():
    """Compare the contact-subtracted positive axial multiplier in two ways."""
    checks = Counter()
    grid = [Fraction(j, 32) for j in range(1, 17)]
    grid.extend([Fraction(1, 1024), Fraction(1, 10**6)])
    grid.sort()

    def difference(n, r, u):
        return (4*(1-u)*(1-r**n)*(1-r**2)
                / (((1-r)**2 + 4*r*u)*(1+r)**2))

    for n in (4, 8, 12, 16, 32):
        for r in [Fraction(j, 12) for j in range(13)]+[Fraction(9999, 10000)]:
            values = [u*difference(n, r, u) for u in grid]
            assert difference(n, r, Fraction(1)) == 0
            for j, a in enumerate(values):
                for b in values[j:]:
                    assert 0 <= a <= 2*b
                    checks["rational_comparisons"] += 1
            # At r=0 the first and last terms survive, including 0**0.
            terms = np.array([0.]+[float(r**(j-1)+r**(n-1-j)) for j in range(1, n)])
            direct = np.fft.fft(terms)
            assert np.max(np.abs(direct.imag)) < 1e-12
            for j in range(1, n):
                u = np.sin(pi*j/n)**2
                assert abs(direct[j]-direct[n//2]-difference(n, float(r), u)) < 1e-10
                checks["nonzero_fourier_modes"] += 1
    return dict(checks)


def flows():
    """The divergence normalization, single-line bound and raw contrast correction."""
    checks = Counter()
    types = tuple(combinations(range(4), 2))
    pairs = [(a, b) for a, b in combinations(types, 2) if set(a) & set(b)]
    assert len(pairs) == 12
    for a, b in combinations(types, 2):
        assert set(a) & set(b) or any(set(a) & set(c) and set(c) & set(b) for c in types)
    for n in (4, 8, 12):
        shape = (n,)*4
        x = np.indices(shape)
        phase = np.exp(-2j*pi*x/n)
        rows = 1-phase
        lam = (np.abs(rows)**2).sum(axis=0)
        assert np.allclose(lam, 4*(np.sin(pi*x/n)**2).sum(axis=0))
        inverse = np.zeros(shape)
        np.divide(1, lam, where=lam > 0, out=inverse)
        # Geometric estimate in the three transverse directions.
        assert np.max(inverse.mean(axis=(1, 2, 3))) <= 2
        for a, b in pairs:
            i, = set(a)-set(b)
            j, = set(b)-set(a)
            mark = (1+phase[j], -(1+phase[i]))
            assert np.max(abs(mark[0]+rows[j]-2)) < 1e-12
            assert np.max(abs(mark[1]-rows[i]+2)) < 1e-12
            checks["contrast_modes"] += n**4
        for h in (2, 3, 5, 7):
            field = np.array([((x[a]+x[(a+1) % 4]**2+a) % h == 0).astype(float)
                              for a in range(4)])
            charge = sum(f-np.roll(f, 1, axis=a) for a, f in enumerate(field))
            assert charge.sum() == 0
            fft = np.fft.fftn(charge, norm="ortho")
            minimum_flow = np.conj(rows)*inverse*fft
            assert np.max(abs((rows*minimum_flow).sum(axis=0)-fft)) < 1e-10
            energy = np.sum(inverse*abs(fft)**2)
            assert np.isclose(energy, np.sum(abs(minimum_flow)**2))
            assert energy <= np.sum(field**2)+1e-8
            checks["minimum_flow_cases"] += 1
            line = np.zeros(shape)
            line[:, 1, 2, 3] = 2*(np.arange(n) % h == 0)-1
            ft = np.fft.fftn(line, norm="ortho")
            ft1 = np.fft.fft(line[:, 1, 2, 3], norm="ortho")
            assert np.allclose(abs(ft)**2, abs(ft1[:, None, None, None])**2/n**3)
            assert np.sum(inverse*abs(ft)**2) <= 2*n
            checks["line_cases"] += 1
    return dict(checks)


def dirichlet():
    """Use the actual three-step four-dimensional forest and deep faces."""
    length = 3
    axes = range(4)
    vertices = list(product(range(length+1), repeat=4))

    def step(x, a):
        return tuple(x[i]+int(i == a) for i in axes)

    edges = [(x, a) for x, a in product(vertices, axes)
             if x[a] < length and all(0 < x[i] < length for i in axes if i != a)]
    free = [(x, a) for x, a in edges if a != 3 or x[3] == length-1]
    assert len(free) == (3*length+1)*(length-1)**3
    index = {e: j for j, e in enumerate(free)}
    curl, deep = [], []
    for x, (i, j) in product(vertices, combinations(axes, 2)):
        if max(x[i], x[j]) == length:
            continue
        row = np.zeros(len(free))
        for e, sign in [((x, i), 1), ((step(x, i), j), 1),
                        ((step(x, j), i), -1), ((x, j), -1)]:
            if e in index:
                row[index[e]] = sign
        if min(x) > 0 and max(step(step(x, i), j)) < length:
            deep.append(len(curl))
        curl.append(row)
    curl = np.asarray(curl)
    few = curl[deep]
    q = few @ np.linalg.solve(curl.T @ curl, few.T)
    assert np.allclose(q, q.T) and np.linalg.eigvalsh(q)[-1] <= 1+1e-10
    diag = np.diag(q)
    assert diag.min() >= 1/16
    rho = q/np.sqrt(np.outer(diag, diag))
    assert np.max((rho**2).sum(axis=1)) <= 16
    for k in range(1, 33):
        values = np.linalg.eigvalsh(rho**k)
        assert values[0] >= -1e-10 and values[-1] <= 16+1e-10
    return dict(length=length, interior_edges=len(edges), free_edges=len(free),
                deep_faces=len(deep), hermite_degrees=32)


def shifts():
    """Check evenness and a second-order bound for noncentral Gaussian balls."""
    def cdf(r, u):
        if u == 0:
            return erf(r/sqrt(2))-sqrt(2/pi)*r*exp(-r*r/2)
        return ((erf((r-u)/sqrt(2))+erf((r+u)/sqrt(2)))/2
                +(exp(-.5*(r+u)**2)-exp(-.5*(r-u)**2))/(sqrt(2*pi)*u))

    count = 0
    for q, threshold, shift in product((1/16, 1/8, .5, 1), (.12, .5, 1.5),
                                       (1/512, 1/64, 1/8, .5, 1, 5)):
        r, u = sqrt(2*threshold/q), shift/sqrt(q)
        assert abs(cdf(r, u)-cdf(r, -u)) < 1e-12
        # Standard normal density's second directional derivative has L1 norm <= 2.
        assert abs(cdf(r, u)-cdf(r, 0)) <= min(1, u*u)+1e-11
        count += 1
    return dict(shifted_gaussian_balls=count)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = dict(scope="Finite Fourier, Dirichlet curl and Gaussian identities only.",
                axial=axial(), flows=flows(), dirichlet=dirichlet(), shifts=shifts())
    result = json.dumps(data, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_balanced_counts.json").write_text(result)
    print(result, end="")
