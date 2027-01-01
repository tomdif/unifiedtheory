#!/usr/bin/env python3
"""Finite checks for the growing rank proof. No simulation of a Wilson limit."""
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import sys

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to keep the checks enabled.")


def rates():
    radius, angle, retained = Q(3, 20), Q(1, 8), 160 // 4
    costs = [Q(7, 8) - 4*radius, retained*(radius-angle) - 4*radius, 2*radius]
    cov = min(2*angle, *costs)
    assert costs == [Q(11, 40), Q(2, 5), Q(3, 10)] and cov == Q(1, 4)
    # Inverse determinant moment 1/7 and Holder exponents 8/7, 8.
    assert Q(1, 8)*Q(8, 7) == Q(1, 7)
    gram = Q(1, 8)/2
    cutoff = cov/4/(1+gram)
    tv = gram*cutoff
    assert cov/4 - cutoff == tv == Q(1, 272)
    assert tv/29 == Q(1, 7888)
    # For the improved estimate balance the two exponents (k, L) in each term.
    tau = (Q(-32, 35), Q(-4, 35))
    noise = (Q(31, 64)*tau[0], Q(31, 64)*tau[1]-Q(1, 16))
    costs2 = [(1+tau[0]*gram, tau[1]*gram),
              (Q(1, 2)+noise[0]-Q(31, 32)*tau[0], noise[1]-Q(31, 32)*tau[1]),
              (Q(1, 2)-noise[0], -Q(1, 8)-noise[1])]
    assert costs2 == [(Q(33, 35), -Q(1, 140))]*3
    k_exponent = -costs2[0][1]/costs2[0][0]
    assert k_exponent == Q(1, 132) and k_exponent/29 == Q(1, 3828)
    return dict(difference_costs=list(map(str, costs)), covariance=str(cov),
                gram=str(gram), cutoff=str(cutoff), total_variation=str(tv),
                bare_coefficient=str(tv/29), sharp_tv_powers=list(map(str, costs2[0])),
                allowed_rank_power_in_b=str(k_exponent/29))


def clocks():
    checks = modes = 0
    for n in (16, 32, 64, 128):
        x = np.arange(n)
        for b in (0.2, 0.6, 0.8, 0.96):
            decay = (b**x + b**(n-x))/(1-b**n)
            for H in (1, 2, 5):
                h1 = -decay.copy()
                h0 = H*decay*np.cos(2*np.pi*3*x/n)
                h1[0], h0[0] = 2*decay.sum(), 2*H*decay.sum()
                u, v = np.fft.fft(h0), np.fft.fft(h1)
                assert np.max(abs(u.imag)+abs(v.imag)) < 1e-10
                assert np.all(u[0].real-u.real <= H*(v.real-v[0].real)+1e-10)
                checks += n
        for m in range(1, n//2):
            t = 2*math.pi*m/n
            q = math.ceil((math.pi/6)/min(t, math.pi-t))
            assert abs(1-np.exp(2j*q*t)) >= 1-1e-12
            modes += 1
    return dict(shifted_angles=checks, step_choices=modes)


def matrices():
    # Synthetic Jacobian, Hessian and a local derivative of the spectral cutoff.
    rng = np.random.default_rng(261230255)
    checks = 0
    for k in (1, 2, 4, 8):
        for t in (0.125, 0.25, 0.5):
            for _ in range(20):
                J = rng.normal(size=(k, k+3))
                J *= math.sqrt(2*t)/np.linalg.svd(J, compute_uv=False)[-1]
                H = rng.normal(size=(J.shape[1], *J.shape))
                H *= math.sqrt(k)/np.linalg.norm(H)
                M = J @ J.T
                w, U = np.linalg.eigh(M)
                assert abs(w[0]-2*t) < 1e-10
                D = H @ J.T
                D = D + D.transpose(0, 2, 1)
                assert np.linalg.norm(D) <= 2*math.sqrt(k)*np.linalg.norm(J)+1e-9
                inv = np.linalg.inv(M)
                dchi = (U[:, 0] @ D @ U[:, 0])/(2*t)
                DB = dchi[:, None, None]*inv - 0.5*(inv @ D @ inv)
                div = np.einsum('iab,bi->a', DB, J)
                assert np.linalg.norm(div) <= 4*math.sqrt(k)*np.linalg.norm(J)**2/t**2
                # Derivative of the left inverse transpose, including the projection.
                R = inv @ J
                P = J.T @ R
                dR = inv @ H @ (np.eye(k+3)-P) - R @ H.transpose(0, 2, 1) @ R
                assert np.linalg.norm(dR - (inv @ H - inv @ D @ R)) <= 1e-8
                assert np.linalg.norm(dR @ J.T + R @ H.transpose(0, 2, 1)) <= 1e-8
                checks += 1
    return checks


def slabs():
    cases = 0
    for L in range(2, 100):
        for d in (16*L, 16*L+2, 17*L, 32*L):
            for theta in (0, Q(1, 8*L), Q(1, d)):
                j = 8*L
                assert min(j, d-j) >= 4*L and j*theta <= 1
                cases += 1
    return cases


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("usage: wilson_growing_rank.py [--write]")
    result = dict(rates=rates(), clocks=clocks(), derivative_cases=matrices(),
                  slab_cases=slabs())
    output = json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if sys.argv[1:]:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_growing_rank.json").write_text(output)
    sys.stdout.write(output)
