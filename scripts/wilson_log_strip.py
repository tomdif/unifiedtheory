#!/usr/bin/env python3
"""Tests of log-strip constants, transfer order and small hidden-spin observations."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import os

for env in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[env] = '1'
import numpy as np
from flint import arb, ctx

DATA = Path(__file__).resolve().parents[1] / 'data' / 'wilson_log_strip.json'


def require(condition, tag):
    if not condition:
        raise ArithmeticError(tag)


def constants():
    ctx.prec = 150
    require(1-Q(20, 39)**2 > Q(17, 20)**2, 'direction')
    require(Q(2, 3)*Q(19, 10)*Q(9, 20)**2/2 > Q(1, 10), 'angular tail')
    require(1+Q(45, 4*600) < Q(81, 80)**2, 'radial plus tangential')
    a, d = Q(9, 40), Q(1, 3)
    require(Q(81, 80) <= a*Q(45, 10) and Q(81, 80) <= d*Q(32, 10), 'couplings')
    cases = 0
    for m in range(4, 101):
        z = [Q(4)**(i+1-m) for i in range(m)]
        z[1] = z[2]/3
        for tau in (Q(0), Q(1, 10**10), Q(1)):
            v = [2*x+8*tau for x in z]
            require(v[m-1] >= 2 and v[1] >= d*v[2]+2*tau, 'end barrier')
            for i in range(2, m-1):
                require(v[i] >= a*(v[i-1]+v[i+1])+4*tau, 'inner barrier')
            cases += 1
    decay = 3*arb(4).log()-3
    require(decay > arb(115)/100 and decay-arb(3)/4 > arb(39)/100, 'exponents')
    return dict(barrier_cases=cases, c=3, log_n_decay_floor_1e9=int(
        (decay*10**9).lower().floor().unique_fmpz()))


def finite_products():
    # On the centered line of the two-state transfer the eigenvalue is x.
    x, y = Q(1, 2), Q(3, 4)
    require(y >= x and 1-y < 1-x, 'order reverses for gap')
    n = 0
    gaps = {}
    for k in range(21):
        def energy(j, scale):
            return Q(2)**(j-scale)+Q(2)**(-j)
        gaps[k] = min(energy(j, k) for j in range(1, 17))
        for j in range(1, 17):
            require(energy(j, k+1)/2 < energy(j, k), 'singleton comparison')
            n += 1
    require(gaps[0] == Q(5, 2) and gaps[20] == Q(1, 512), 'finite Walsh truncation')
    return dict(singleton_checks=n, physical_gaps={str(k): str(gaps[k]) for k in [0, 10, 20]})


def symmetric(a):
    return (a+a.T)/2


def top(a):
    return float(np.linalg.eigvalsh(symmetric(a))[-1])


def observation_test():
    # A visible and a hidden two-state spin, coupled within each cut.
    # The examples test disintegration and the operator sandwich only.
    records = comparisons = nonvacuous = 0
    eye = np.eye(4)
    projections = [np.diag([1., 1., 0., 0.]), np.diag([0., 0., 1., 1.])]
    for field, ratio in product((1.25, 2., 3.), (1.5, 3., 6.)):
        a = np.array([[3., 1.], [1., 3.]])
        b = np.array([[ratio, 1.], [1., ratio]])
        w = np.array([field, 1., 1., field])
        transfer = np.kron(a, b)*np.outer(w, w)
        eig, basis = np.linalg.eigh(transfer)
        p, u, q = transfer/eig[-1], np.abs(basis[:, -1]), eig[-2]/eig[-1]
        center = eye-np.outer(u, u)
        require(np.linalg.norm(p@u-u) < 1e-12, 'Perron normalization')
        for h in (3, 5, 8):
            bad = np.zeros((4, 4))
            moment = np.zeros_like(bad)
            rows = []
            omega = 0.
            for word in product((0, 1), repeat=h+1):
                op = projections[word[0]]
                for label in word[1:]:
                    op = op@p@projections[label]
                mass = u@op@u
                require(mass > 0., 'positive conditional law')
                rows.append((op@u)/np.sqrt(mass))
                moment += op
                if all(i != j for i, j in zip(word, word[1:])):
                    bad += op
                else:
                    sub = op[2*word[0]:2*word[0]+2, 2*word[-1]:2*word[-1]+2]
                    omega = max(omega, abs(np.log(sub[0, 0]*sub[1, 1]/(sub[0, 1]*sub[1, 0]))))
                records += 1
            require(np.linalg.norm(moment-np.linalg.matrix_power(p, h)) < 1e-11, 'total law')
            err = np.linalg.norm(bad, 2)+np.expm1(omega)
            gram = np.array(rows).T@np.array(rows)
            require(np.linalg.norm(gram@u-u) < 1e-11, 'mean preservation')
            require(top(gram) <= 1+1e-11, 'conditional expectation contracts')
            require(top(moment-gram) <= err+1e-11, 'good/bad comparison')
            for s in (0, 1, 2, 3, 10):
                half = center@((basis*(eig/eig[-1])**(s/2))@basis.T)
                rho = top(half@gram@half.T)
                require(q**(s+h)-err-1e-11 <= rho <= q**s+1e-11, 'record sandwich')
                comparisons += 1
                nonvacuous += int(q**(s+h) > err)
    require(nonvacuous >= 20, 'nontrivial bounds tested')
    return dict(records=records, sandwich_tests=comparisons, positive_lower_tests=nonvacuous)


def run():
    return dict(constants=constants(), order=finite_products(), hidden_spin=observation_test(),
                scope='Arithmetic and finite model tests. No SU(2) gap estimate from simulation.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    text = json.dumps(run(), sort_keys=True, indent=2)+'\n'
    if parser.parse_args().write:
        DATA.write_text(text)
    else:
        print(text, end='')
