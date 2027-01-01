#!/usr/bin/env python3
"""Independent full-singlet audit of the restored constant-current square.

Finite-order central Gaussian coefficient only; not a physical spectral gap.
Compare oscillator algebra with independently differentiated Gaussian moments.
"""
import json
import math
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

ROOT = Path(__file__).resolve().parents[1]


def cross(v):
    x, y, z = v
    return np.array([[0., -z, y], [z, 0., -x], [-y, x, 0.]])


def basis(m):
    out = []
    for i in range(m):
        s = np.zeros((m, m)); s[i, i] = 1.
        out.append(s)
    for i in range(m):
        for j in range(i + 1, m):
            s = np.zeros((m, m)); s[i, j] = s[j, i] = 1 / math.sqrt(2)
            out.append(s)
    return np.array(out)


def currents(n):
    delta = 4 * math.sin(math.pi / n)**2
    sigma = 1 / math.sqrt(delta * (delta + 4))
    q = math.exp(-2 * math.asinh(math.sqrt(delta) / 2))
    m = 6 if n == 2 else 12
    # Each axis has two transverse polarizations and a real cos/sin pair.
    # At n=2 the sine mode is absent and every current is identically zero.
    cs = []
    for mu in range(3):
        j = np.zeros((m, m))
        if n > 2:
            for pol in range(2):
                k = 4 * mu + 2 * pol
                j[k, k + 1] = -1.; j[k + 1, k] = 1.
        for a in range(3):
            c = 4 * sigma * math.sin(2 * math.pi / n) / math.sqrt(n**3)
            cs.append(c * np.kron(j, cross(np.eye(3)[a])))
    return m, sigma, q, np.array(cs)


def bilinear_st(c, x, y):
    return sum(np.trace(c @ x[i] @ c @ y[j])
               for i, j in ((3, 0), (0, 3), (1, 2), (2, 1)))


def wick_entry(s, t, cs, q):
    """Mixed derivative of E sum_i (M_i(v)-M_i(u))^2 /128."""
    s = np.kron(s, np.eye(3)); t = np.kron(t, np.eye(3))
    eye = np.eye(len(s)); rho = q*q
    st = 4*rho*(s@t+t@s)
    u = [eye, 2*s, 2*rho*t, st]
    v = [eye, 2*rho*s, 2*t, st]
    uv = [q*eye, 2*q*s, 2*q*t, 4*q*(s@t+rho*t@s)]
    vu = [x.T for x in uv]
    # Tr(C_i covariance)=0, including all jets, by color trace.
    moment = sum(2*bilinear_st(c, u, u)+2*bilinear_st(c, v, v)
                 -4*bilinear_st(c, uv, vu) for c in cs)
    return -float(moment)/(128*6*rho)


def run(n, rng):
    m, sigma, q, cs = currents(n); rho = q*q
    bs = basis(m)
    ws = np.array([np.kron(s, np.eye(3))/math.sqrt(3) for s in bs])
    csum = sum(c@c for c in cs)
    casimir = 32*sigma*sigma*math.sin(2*math.pi/n)**2/n**3
    casimir_error = float(np.linalg.norm(csum-casimir*np.eye(3*m), 2))
    vacuum_amplitudes = math.sqrt(2)*np.einsum('aij,bji->ab', cs, ws)
    action = np.einsum('ij,bjk->bik', csum, ws)+np.einsum('bij,jk->bik', ws, csum)
    operator = -(1-rho)/16*np.einsum('aij,bij->ab', ws, action)
    operator += (1-rho)**2/(64*rho)*(vacuum_amplitudes.T@vacuum_amplitudes)
    expected = -4*sigma*sigma*(1-rho)*math.sin(2*math.pi/n)**2/n**3
    operator_error = float(np.linalg.norm(operator-expected*np.eye(len(bs)), 2))
    cases = []
    for trial in range(4):
        s, t = rng.normal(size=(2, m, m))
        s = (s+s.T)/2; s /= np.linalg.norm(s)
        t = (t+t.T)/2; t /= np.linalg.norm(t)
        value = wick_entry(s, t, cs, q)
        prediction = expected*np.trace(s@t)
        error = abs(value-prediction)
        assert error < 2e-12
        cases.append(dict(trial=trial, wick_value=value,
                          operator_value=float(prediction), error=float(error)))
    assert max(casimir_error, operator_error,
               float(np.max(abs(vacuum_amplitudes)))) < 2e-12
    return dict(side=n, cluster_dimension=len(bs), coefficient=expected,
                casimir_error=casimir_error, full_operator_error=operator_error,
                pair_annihilation_error=float(np.max(abs(vacuum_amplitudes))),
                independent_wick_checks=cases)


def main():
    rng = np.random.default_rng(2026111605)
    with threadpool_limits(limits=1):
        rows = [run(n, rng) for n in (2, 3, 4, 8, 16, 64)]
    result = dict(status='PASS', checks=30, scope='central coefficient only', rows=rows)
    path = ROOT/'tmp/ym-singlet-current-operator-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], checks=result['checks'],
                         max_operator_error=max(x['full_operator_error'] for x in rows),
                         max_wick_error=max(y['error'] for x in rows for y in x['independent_wick_checks']))))


if __name__ == '__main__':
    main()
