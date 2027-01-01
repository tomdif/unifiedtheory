#!/usr/bin/env python3
"""Finite tests for WILSON_WALL_BIT.md and WILSON_WAVE11_REVIEW.md."""
from argparse import ArgumentParser
from itertools import permutations, product
from math import acos, pi
from pathlib import Path
import json
import os

for env in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[env] = '1'
import numpy as np

DATA = Path(__file__).resolve().parents[1]/'data'/'wilson_wall_bit.json'


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def close(a, b, label):
    check(np.allclose(a, b, rtol=2e-11, atol=1e-13), label)


def rings():
    # Directly glue four arcs, then independently glue the two reflected halves.
    count = 0
    budgets = 0
    for dim, s, h in product((2, 3, 5), (2, 4), (0, 1, 3)):
        v = np.arange(1, dim+1, dtype=float)
        transfer = np.diag(1-v/(20*dim)) + np.outer(v, v)/(20*v.dot(v))
        transfer /= np.linalg.eigvalsh(transfer)[-1]
        delta = 2*s+4*h

        def kernel(t):
            return np.linalg.matrix_power(transfer, t)

        def z(t):
            return np.trace(kernel(t))

        logz = [np.log(z(j*delta)) for j in range(10)]
        second = []
        for j in range(4, 9):
            period = delta*j
            d = (period-2*s)//2
            ell = d-2*h
            mu = kernel(ell)*kernel(period-ell)/z(period)
            aux = kernel(ell)**2/z(2*ell)
            close([mu.sum(), aux.sum()], 1, 'probability of inner cuts')
            ratio = z(period-delta)*z(period+delta)/z(period)**2
            close(np.sum(mu**2/aux), ratio, 'second moment')
            second.append(np.log(ratio))
            kd, ks, half = kernel(d), kernel(s), kernel(s//2)
            joint = np.einsum('xy,zw,yw,xz->xyzw', kd, kd, ks, ks).reshape(dim**2, -1)/z(period)
            bridge = np.einsum('ux,xy,yv->xyuv', half, kd, half).reshape(dim**2, -1)
            mid = bridge.sum(axis=0)**2/z(period)
            bridge /= bridge.sum(axis=0)
            close(joint, (bridge*mid) @ bridge.T, 'independent mirror copies')
            close(joint.sum(axis=1), (kd*kernel(period-d)/z(period)).ravel(), 'marginal')
            event = np.arange(dim**2) % 3 == 0
            p = event @ bridge
            close(joint[event][:, ~event].sum(), (p*(1-p)) @ mid, 'conditional mismatch')
            count += 1
        check(min(second) >= -1e-13, 'convexity')
        close(sum(second), logz[3]-logz[4]+logz[9]-logz[8], 'clock telescope')
        check(sum(second) <= logz[2]+1e-13, 'clock budget')
        budgets += 1
    return dict(rings=count, clock_budgets=budgets)


def bit_and_dual():
    # Independent correlated Rademacher pairs. Odd majority is exactly balanced.
    r = 0.5
    p = np.ones((1, 1))
    for n in range(1, 128):
        q = np.zeros((n+1, n+1))
        for i, j in product((0, 1), repeat=2):
            q[i:i+n, j:j+n] += p*(1 + (r if i == j else -r))/4
        p = q
    close(p[:64, :].sum(), 0.5, 'fair majority')
    err = 2*p[:64, 64:].sum()
    check(abs(err-acos(r)/pi) < 0.002, 'majority example')
    for rate, rare in product((0.25, 0.75, 0.9999), (0.5, 0.01, 0.0001)):
        prob = np.array([1-rare, rare])
        cov = rate*(np.diag(prob)-np.outer(prob, prob))
        w = 2*rate*prob[::-1]
        slack = np.diag(w*prob)-cov
        check(np.linalg.eigvalsh(slack)[0] >= -1e-14, 'diagonal majorant')
        sign = np.array([1., -1.])
        close(sign @ cov @ sign, prob @ w, 'attainment')
        close(prob @ w, 4*rate*rare*(1-rare), 'rare signal')
    return dict(dual_examples=9, mismatch_127=round(float(err), 10),
                limiting_angle=round(acos(r)/pi, 10))


def four_twists(basis):
    # Multiplication by 1,i,j,k on the imaginary components via conjugation.
    # The four-dimensional test space consists of one scalar and a triplet.
    chars = np.array([[1, 1, 1, 1], [1, 1, -1, -1],
                      [1, -1, 1, -1], [1, -1, -1, 1]])
    grid = list(map(tuple, (basis*4).astype(int)))
    group = [np.eye(16)[[grid.index(tuple(row*g)) for row in grid]] for g in chars]
    projectors = [sum(s*g for s, g in zip(row, group))/4 for row in chars]
    close(sum(projectors), np.eye(16), 'four projections')
    rng = np.random.default_rng(20261222)
    cases = 0
    for j in range(12):
        if j < 2:
            A = np.diag([1, 3, 3, 3] if j == 0 else [4, 1, 1, 1])/16.
        else:
            A = rng.integers(-6, 7, size=(4, 4))/128.
        B = basis @ A @ basis.T
        check((B+1/16).min() > 0, 'nonsymmetric joint distribution')
        rho = np.linalg.norm(B, 2)
        for k in range(1, 5):
            D = np.linalg.matrix_power(B @ B.T, k//2)
            if k % 2:
                D = D @ B
            S = np.array([[np.trace(g @ D @ h @ D.T) for h in group] for g in group])
            direct = np.array([[np.linalg.norm(a @ D @ b) for b in projectors] for a in projectors])
            close(chars @ S @ chars.T / 16, direct**2, 'sixteen twisted integrals')
            cap = np.linalg.norm(direct, 2)
            check(rho**k <= cap+1e-13 and cap <= np.sqrt(S[0, 0])+1e-13, 'block comparison')
            if j < 2:
                H, J = S[0, 0], S[1, 0]
                close(max(H+3*J, H-J)/4, rho**(2*k), 'two central integrals')
            cases += 1
    return cases


def traces():
    # The last three coordinates carry the ordinary 3D rotation representation.
    # The cube rotations suffice for these finite models.
    grid = list(product((-1, 1), repeat=4))
    n = len(grid)
    basis = np.asarray(grid)/np.sqrt(n)
    group = []
    for perm in permutations(range(3)):
        for signs in product((-1, 1), repeat=3):
            mat = np.diag(signs) @ np.eye(3, dtype=int)[list(perm)]
            if np.linalg.det(mat) > 0:
                indices = [grid.index((row[0], *(mat @ row[1:]))) for row in grid]
                group.append(np.eye(n)[indices])
    check(len(group) == 24, 'rotation count')
    cases = 0
    for signal in ([1, 3, 3, 3], [4, 2, 2, 2], [1, 1, 2, 4], [4, 1, 3, 1]):
        rates = np.asarray(signal)/16.
        centered = (basis*rates) @ basis.T
        raw = centered+1/n
        check(raw.min() > 0, 'positive likelihood')
        close(raw.sum(axis=0), 1., 'uniform marginals')
        c = np.linalg.svd(basis[:, :2].T @ centered @ basis[:, :2], compute_uv=False)
        for k in (1, 2, 3, 4):
            A = np.linalg.matrix_power(centered @ centered.T, k)
            trace = np.trace(A)
            cycle = np.linalg.matrix_power(raw @ raw.T, k)
            close(np.trace(cycle)-1, trace, 'uncentered cycle')
            exact = rates.max()**(2*k)
            check(c[0]**(2*k) <= exact+1e-14 and
                  exact <= trace-c[1]**(2*k)+1e-14, 'feature remainder')
            if k == 1 and signal == [1, 1, 2, 4]:
                check(c[0] < 1/8 < rates.max(), 'omitted feature')
            mean_A = sum(g @ A @ g.T for g in group)/len(group)
            U = sum(np.trace(A @ g) for g in group)/len(group)
            V = sum(np.trace(A @ g @ A @ g.T) for g in group)/len(group)
            close(np.trace(A @ A)-V, np.linalg.norm(A-mean_A)**2, 'rotation loss')
            cap = max(U, (trace-U)/3)
            close(cap, np.linalg.eigvalsh(mean_A)[-1], 'multiplicity on test span')
            check(exact <= cap+np.linalg.norm(A-mean_A)+1e-14, 'arbitrary pins')
            if len(set(signal[1:])) == 1:
                close(sum(np.trace(cycle @ g) for g in group)/len(group)-1, U, 'twist')
                close(exact, cap, 'central pins')
            cases += 1
    return dict(cycle_tests=cases, rotations=len(group), twisted_block_checks=four_twists(basis),
                missed_by_two_features=0.25,
                compression_in_that_case=0.0625)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = dict(scope='Finite algebra and comparison models only. No Wilson gap estimate.',
                  **rings(), **bit_and_dual(), **traces())
    out = json.dumps(record, sort_keys=True, indent=2)+'\n'
    if args.write:
        DATA.write_text(out)
    else:
        print(out, end='')
