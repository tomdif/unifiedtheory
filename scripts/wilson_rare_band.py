#!/usr/bin/env python3
"""Finite positive-transfer checks for WILSON_RARE_BAND.md, not a Wilson simulation."""
import json
import math
from pathlib import Path
import sys

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled.")

TOL = 2e-10


def close(x, y):
    assert math.isclose(float(x), float(y), rel_tol=TOL, abs_tol=TOL), (x, y)


def transfer(dim, instance):
    """Strictly positive symmetric matrices, with varying, positive eigenvalues."""
    i, j = np.indices((dim, dim)) + 1
    a = (i*i + 3*j*j + (7+instance)*i*j + 5*instance) % 41 + 1
    s = a @ a.T / (41*dim)**2 + np.diag(np.arange(dim) / (10*dim))
    eig, basis = np.linalg.eigh(np.eye(dim) + (1+instance)*s/4)
    eig /= eig[-1]
    assert eig[0] > 0 and np.min((basis*eig) @ basis.T) > 0
    return eig, basis


def test_mark(dim, instance, width):
    """Include nonsymmetric, complex and rare endpoint marks, plus cut readings."""
    i, j = np.indices((dim, dim))
    if instance % 3 == 0:
        return ((i == 0) & (j == int(width > 0))).astype(float)
    a = (3*i + 5*j + instance + 2*i*j) % 17 - 8
    return a if instance % 3 == 1 else a + 1j*((2*i - 3*j + instance) % 11 - 5)


def odd_check(n, r, lam, u, f, tr, z):
    """Check the signed minors, all gap splits among consecutive copies, and (6)."""
    dim = len(lam)
    m = n // r
    v = u*lam**((n-r)/2)
    i, j = np.indices((dim, dim))
    signs = np.triu(1-2*((i*j+i+r) % 2), 1)
    signs -= signs.T.copy()
    minors = v @ signs @ v.T
    minors = (minors-minors.T)/2
    average = (abs(f)+abs(f.T))/2
    odd = average*np.sign(minors)
    insertion = u.T @ (tr*odd) @ u
    assert np.max(abs(insertion + insertion.T)) < TOL
    pair = lam[:, None]*lam
    a = pair**((n-2*r)/4)*insertion
    close(np.sum(tr*average*abs(minors)), np.sum(signs*pair**(n/4)*a))
    norm2 = np.sum(a*a)
    assert norm2 <= z/(m-1) + TOL
    t_back = (u*lam**(n-r)) @ u.T
    total = m*np.sum(tr*t_back*odd**2)
    for step in range(1, m):
        gap = (step-1)*r
        other = n-2*r-gap
        corr = np.sum(insertion*insertion.T * lam[:, None]**gap * lam**other)
        assert corr <= -norm2 + TOL
        total += 2*(m-step)*corr
    assert total >= -TOL
    return m-1


def thermal_checks():
    """Check both touchings, the damped identity, and (5), (8), (9)."""
    cases = gaps = bands = cuts = 0
    for n in (8, 16, 32):
        for dim in (2, 5, 13):
            for instance in range(10):
                lam, u = transfer(dim, instance)
                energies = -np.log(lam)
                signed = energies[:, None]-energies
                z = np.sum(lam**n)
                zhalf = np.sum(lam**(n//2))
                for r in range(n//2):
                    tr = (u*lam**r) @ u.T if r else np.eye(dim)
                    back = (u*lam**(n-r)) @ u.T
                    law = tr*back/z
                    close(law.sum(), 1)
                    f = test_mark(dim, instance, r)
                    f = f - np.sum(law*f)
                    f /= np.sqrt(np.sum(law*abs(f)**2))
                    insertion = u.T @ (tr*f) @ u
                    square = abs(insertion)**2
                    nu = square * lam**(n-2*r) / z
                    assert nu.sum() <= 1 + TOL
                    assert np.sum(square * lam[:, None]**(n-2*r)) <= z + TOL
                    delta2 = np.sum(square*(lam[:, None]*lam)**(n-r))/z
                    close(delta2, np.sum(nu*np.exp(-n*energies-(n-r)*signed)))
                    cost = z*np.sum(law*abs(f))
                    if r:
                        cost += zhalf*np.sqrt(3*z/(n//r-1))
                        gaps += odd_check(n, r, lam, u, f, tr, z)
                    else:
                        cuts += 1
                    assert np.sqrt(z*delta2) <= cost + TOL
                    alpha = (n-2*r)/(n-r)
                    assert np.sum(nu*lam[:, None]**(n*alpha)) <= delta2**alpha + TOL
                    for theta in (0., 1/n):
                        selected = signed <= theta
                        outer = n*energies <= 1
                        assert nu[selected & outer].sum() <= np.exp(1+(n-r)*theta)*delta2 + TOL
                        assert nu[outer, :].sum() <= (math.e*delta2)**alpha + TOL
                        for extra in (n//2, n, 2*n):
                            longer = square*lam**(n+extra-2*r) / np.sum(lam**(n+extra))
                            bound = (np.exp((n-r)*theta)*delta2)**min(1, extra/n)
                            assert longer[selected].sum() <= z/np.sum(lam**(n+extra))*bound + TOL
                            bands += 1
                    cases += 1
    return dict(marked_slabs_and_cuts=cases, cuts=cuts, odd_gap_splits=gaps,
                longer_period_bands=bands)


def modes(p):
    return np.array([[math.sqrt(1-p*p), -p], [p, math.sqrt(1-p*p)]])


def rare_cut():
    """A rare event with strictly positive signal and a nonvacuous bound in (4)."""
    n = 64
    theta = 0.5/n
    res = []
    for p in (1e-2, 1e-3, 1e-4):
        # Independent slow and fast two-state factors. Record their joint second state.
        u = np.kron(modes(math.sqrt(0.5)), modes(p))
        lam = np.kron([1., math.exp(-theta)], [1., 0.3])
        z = np.sum(lam**n)
        heat = (u*lam**(n//2)) @ u.T
        law = heat**2/z
        mark = np.array([0., 0., 0., 1.])
        q = float(mark @ law.sum(axis=1))
        tau = 4*abs(float(law[-1, -1])-q*q)
        center = mark-q
        a = u.T @ (center[:, None]*u)
        close(np.sum(a*a*(lam[:, None]*lam)**(n//2))/z, tau/4)
        gamma = np.exp(theta*n/2)*np.sqrt(z*tau)
        assert np.linalg.norm(a[np.ix_([0, 2], [0, 2])], 2) <= gamma + TOL
        pi = u[:, 0]**2
        stationary = pi[-1]
        normalized = (mark-stationary)/np.sqrt(stationary*(1-stationary))
        projected = u[:, [0, 2]].T @ (u[:, 0]*normalized)
        mass = float(projected @ projected)
        close(mass, p*p/(2-p*p))
        assert 0 < mass < 64*gamma < 1
        res.append(dict(stationary_probability=round(float(stationary), 12),
                        stationary_band_mass=round(mass, 13),
                        stationary_upper_bound=round(float(64*gamma), 13)))
    return res


def two_state_limits():
    """Evaluate the two obstructions in section 5 using exact eigenvectors."""
    out = []
    for n in (8, 16, 32, 64):
        p = math.exp(-n)
        u = modes(p)
        h = u[:, 0]
        ring = (u*[1., math.exp(-n)]) @ u.T
        q = ring[1, 1]/np.trace(ring)
        f = (np.array([0., 1.])-q)/np.sqrt(q*(1-q))
        high = (u[:, 1] @ (f*u[:, 1]))**2 * math.exp(-n)/np.trace(ring)
        close(high, math.exp(-n)*(1-p*p-q)**2/((1+math.exp(-n))*q*(1-q)))
        r = n//4
        short = (u*[1., math.exp(-2*r/n)]) @ u.T
        back = (u*[1., math.exp(-2*(n-r)/n)]) @ u.T
        assert 0 < 2*short[0, 1]*back[0, 1]/(1+math.exp(-2)) < 2*p*p
        prob = 2*h[0]*h[1]*short[0, 1]
        f = (1-np.eye(2)-prob)/np.sqrt(prob*(1-prob))
        entry = (h @ (short*f) @ u[:, 1])**2
        close(entry, (1-2*p*p)**2*p*p*(1-p*p)*(1-math.exp(-.5))**2/(prob*(1-prob)))
        assert abs(1-high) < 3*p+TOL and abs(entry-(1-math.exp(-.5))/2) < 2*p*p+TOL
        out.append(dict(n=n, thermal_static_mass=round(float(high), 12),
                        stationary_transition_mass=round(float(entry), 12)))
    return out


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("usage: wilson_rare_band.py [--write]")
    result = dict(thermal=thermal_checks(), rare_cut=rare_cut(), obstructions=two_state_limits())
    record = json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + "\n"
    if sys.argv[1:]:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_rare_band.json").write_text(record)
    sys.stdout.write(record)
