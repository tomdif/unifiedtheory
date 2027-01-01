#!/usr/bin/env python3
"""Finite checks for the information identities and recurrence. No Wilson fit."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O to enable the certificate checks.")


def check_models():
    # Generate deterministic, strictly positive joint laws. A two-step chain
    # through a latent midpoint is positive and reversible with nonuniform pi.
    worst = 0.0
    cases = 0
    for n in (3, 5, 9, 16):
        i, j = np.indices((n+2, n))
        pair = 1.0/(1+((2*i+3*j) % 7)) + 7*(i == j)
        pair /= pair.sum()
        pi = pair.sum(axis=0)
        mid = pair.sum(axis=1)
        cond = pair / mid[:, None]
        p = (pair.T @ cond)/pi[:, None]
        symmetric = np.sqrt(pi[:, None]/pi[None, :])*p
        eigen = np.linalg.eigvalsh(symmetric)
        assert -1e-14 < eigen[0] and abs(eigen[-1]-1) < 1e-13
        for k in (1, 2, 5, 12):
            g = np.linalg.matrix_power(p, k)/pi[None, :]
            for step, px, u in ((2, pi, p @ g), (1, mid, cond @ g), (0, pi, g)):
                mass = px[:, None]*pi[None, :]
                a = np.sum(mass*u**2)
                q = mass*u**2/a
                qx = q.sum(axis=1)
                qy = q.sum(axis=0)
                mutual = np.sum(q*np.log(q/(qx[:, None]*qy[None, :])))
                norm = np.linalg.svd(np.sqrt(q), compute_uv=False)[0]
                worst = max(worst, abs(norm-1/np.sqrt(a)), abs(a-sum(eigen**(2*k+step))))
                affinity = np.sqrt(q*qx[:, None]*qy[None, :]).sum()
                assert np.exp(-mutual/2) <= affinity+1e-13 <= norm+2e-13
                for size in (1, 2, 3, 7):
                    row, column = np.indices((len(px), size))
                    channel = 1.0 + 5*(row % size == column)
                    channel /= channel.sum(axis=1)[:, None]
                    omega = px[:, None]*channel
                    pw = omega.sum(axis=0)
                    post = omega/pw[None, :]
                    avg = post.T @ u
                    square = post.T @ (u**2)
                    qwy = channel.T @ q
                    qw = qwy.sum(axis=1)
                    qxw = qx[:, None]*channel
                    coarse = np.sum(qwy*np.log(qwy/(qw[:, None]*qy[None, :])))
                    defect = np.sum(qxw*np.log(qxw/(post*qw[None, :])))
                    ent = np.sum(q*np.log(u**2))-np.sum(qwy*np.log(square))
                    retained = np.sum(pw[:, None]*pi[None, :]*avg**2)
                    worst = max(worst, abs(ent-(mutual-coarse+defect)))
                    assert np.log(a) <= coarse+ent+1e-12
                    assert retained <= min(size, a)+1e-12
                    assert 1-1e-12 <= retained and defect >= -1e-12
                    cases += 1
    assert worst < 1e-12
    return dict(cases=cases, tolerance="1e-12", endpoints_and_midpoint=True)


def recurrence():
    count = 0
    for k in [*range(1, 513), 10**6, 10**15]:
        for tau in (Q(0), Q(k, 32), Q(k, 16)):
            for p, budget in ((3, Q(9, 16)), (4, Q(0))):
                slack = (1+tau)-tau*Q(k+1, k)**p-budget
                assert slack >= 0
                if p == 3 and k == 1 and tau == Q(1, 16):
                    assert slack == 0
                count += 1
    return dict(exact_recurrence_checks=count, maximum_clock=10**15)


def sharp_pin():
    # Polynomial identity of WILSON_SHARP_PIN.md and the two elementary lower bounds.
    cases = 0
    for j in range(81):
        h = Q(j, 8)
        for t in range(-12, 13):
            z = h*t/12
            u = h*h-z*z
            a = u-3*z
            b = 2*(1+h)**2
            delta_a = (2*z+3)*3*z-2*u
            inner = -(2*z+3)*u
            density = (b-a)**2+delta_a+2*inner
            assert density == (b-a)**2+6*z*z+9*z-(4*z+8)*u
            if z >= 0:
                lower = h**4+4*h**3+12*h**2+16*h+4
            else:
                lower = h**4+h*(2*h*h-3*h+4)+Q(5, 8)
            assert density >= lower > 0
            cases += 1
    return dict(exact_samples=cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Discrete reversible chains, scalar recurrence and pin algebra.",
                  models=check_models(), recursion=recurrence(), pin=sharp_pin())
    result = json.dumps(record, indent=2, sort_keys=True, allow_nan=False)+"\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_bridge_entropy.json").write_text(result)
    print(result, end="")
