#!/usr/bin/env python3
"""Connected, vacuum-subtracted fixed-box Wilson transfer coefficients.

No finite-beta spectrum, uniform remainder, or continuum mass is computed.
The first singlet cluster, including its degeneracy, is retained in full.
"""
import argparse
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_pinned_transfer import geometry

ROOT = Path(__file__).resolve().parents[1]
PERMS = [(p, (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3)))
         for p in itertools.permutations(range(3))]


def jmul(a, b):
    """Jets (value, ds, dt, dst), with derivatives rather than factorials."""
    return np.array([a[0]*b[0], a[1]*b[0]+a[0]*b[1],
                     a[2]*b[0]+a[0]*b[2],
                     a[3]*b[0]+a[1]*b[2]+a[2]*b[1]+a[0]*b[3]])


def detjet(G):
    result = np.zeros(G.shape[:-2])
    for p, sign in PERMS:
        result += sign*jmul(jmul(G[..., 0, p[0]], G[..., 1, p[1]]), G[..., 2, p[2]])
    return result


def real_fourth_moment(G):
    """E Re[prod exp(t a_i)]_4, for three independent color copies."""
    result = np.zeros(G.shape[:-2])
    def prod(i, j, k, ell):
        return jmul(G[..., i, j], G[..., k, ell])
    for i in range(4):
        result += (15/24)*prod(i, i, i, i)
    for i, j in itertools.combinations(range(4), 2):
        result += (9*prod(i, i, j, j)+6*prod(i, j, i, j))/4
        result += (15/6)*(prod(i, i, i, j)+prod(j, j, i, j))
    for triple in itertools.combinations(range(4), 3):
        for i in triple:
            j, k = [t for t in triple if t != i]
            result += (9*prod(i, i, j, k)+6*prod(i, j, i, k))/2
    result += 9*prod(0, 1, 2, 3)-3*prod(0, 2, 1, 3)+9*prod(0, 3, 1, 2)
    return result


def model(n):
    d = geometry(n); D = d['D'].toarray(); J = d['J']
    Q = linalg.qr(D, mode='full')[0][:, D.shape[1]:]
    lam, rotation = linalg.eigh(Q.T@(d['curl'].T@d['curl'])@Q)
    modes = Q@rotation; r = len(lam); interior = D.shape[1]
    lift = J@linalg.inv(modes.T@J)
    alpha = 1+lam/2; omega = np.sqrt(alpha*alpha-1)
    q = 1/(alpha+omega); sigma = 1/(2*omega)
    if interior:
        gram = D.T@D
        R = linalg.solve(gram, D.T@lift, assume_a='pos')
        eigen, vec = linalg.eigh(gram)
        gauge_noise = (vec/np.sqrt(eigen))@vec.T
    else:
        R = np.empty((0, r)); gauge_noise = np.empty((0, 0))
    dimension = 2*r+interior
    u = np.zeros((len(d['keys']), dimension)); v = u.copy()
    z = np.zeros((interior+1, dimension))
    u[:d['count'], :r] = lift*np.sqrt(sigma)
    v[:d['count'], :r] = lift*(q*np.sqrt(sigma))
    v[:d['count'], r:2*r] = lift*np.sqrt(q)
    z[:interior, :r] = R*((1-q)*np.sqrt(sigma))
    z[:interior, r:2*r] = -R*np.sqrt(q)
    z[:interior, 2*r:] = gauge_noise
    signs = np.array([1, 1, -1, -1])
    words = np.concatenate((u[d['faces']]*signs[None, :, None],
                            v[d['faces']]*signs[None, :, None],
                            np.stack((z[d['source'][:d['count']]], v[:d['count']],
                                      -z[d['target'][:d['count']]], -u[:d['count']]), axis=1)))
    weights = np.r_[np.full(2*len(d['faces']), .5), np.ones(d['count'])]
    triples = words[:, :3]+words[:, 1:]
    # This numerical cluster detection is diagnostic, not a proof of multiplicity.
    m = int(np.count_nonzero(abs(lam-lam[0]) < 1e-9))
    bases = []
    for i in range(m):
        S = np.zeros((m, m)); S[i, i] = 1; bases.append(S)
    for i, j in itertools.combinations(range(m), 2):
        S = np.zeros((m, m)); S[i, j] = S[j, i] = 1/math.sqrt(2); bases.append(S)
    fields = np.concatenate((u[:d['count']], v[:d['count']], z[:interior]))
    haar = np.r_[np.full(2*d['count'], 1/6), np.full(interior, 1/3)]
    return dict(n=n, geometry=d, r=r, m=m, q=q, sigma=sigma, lam=lam,
                words=words, weights=weights, triples=triples, bases=bases,
                fields=fields, haar=haar, u=u, v=v, z=z, modes=modes, lift=lift)


def covjets(left, right, A, B, data, pairs=False):
    r, m, q = data['r'], data['m'], data['q'][0]
    lu = left[..., :m]; ru = right[..., :m]
    lv = q*lu+math.sqrt(1-q*q)*left[..., r:r+m]
    rv = q*ru+math.sqrt(1-q*q)*right[..., r:r+m]
    expr = 'pik,qjk->pqij' if pairs else 'pik,pjk->pij'
    dot = lambda a, b: np.einsum(expr, a, b, optimize=True)
    return np.array([dot(left, right), 2*dot(lu@A, ru), 2*dot(lv@B, rv),
                     4*q*(dot(lu@A@B, rv)+dot(lv@B@A, ru))])


def direct_entry(A, B, data, chunk=64):
    words, weights, triples = data['words'], data['weights'], data['triples']
    quartic = float(weights@real_fourth_moment(covjets(words, words, A, B, data))[3])
    determinant_sum = 0.
    for start in range(0, len(triples), chunk):
        G = covjets(triples[start:start+chunk], triples, A, B, data, pairs=True)
        determinant_sum += float(weights[start:start+chunk]@detjet(G)[3]@weights)
    fields = data['fields'][:, None, :]
    haar = float(3*data['haar']@covjets(fields, fields, A, B, data)[3, :, 0, 0])
    denominator = 6*data['q'][0]**2
    return np.array([-3*determinant_sum/denominator, -quartic/denominator, haar/denominator])


def minors(A, indices):
    ans = np.zeros(len(indices))
    for p, sign in PERMS:
        ans += sign*A[0, indices[:, p[0]]]*A[1, indices[:, p[1]]]*A[2, indices[:, p[2]]]
    return ans


def exterior_action(S, coefficients, indices, index_lookup):
    """dGamma(S) on wedge^3 R^r; S is supported on the soft modes."""
    out = np.zeros_like(coefficients)
    for column, triple in enumerate(indices):
        for position, j in enumerate(triple):
            if j >= len(S):
                continue
            for i in range(len(S)):
                if S[i, j] == 0:
                    continue
                replaced = list(triple); replaced[position] = i
                if len(set(replaced)) != 3:
                    continue
                sign = (-1)**sum(replaced[a] > replaced[b] for a in range(3) for b in range(a+1, 3))
                out[index_lookup[tuple(sorted(replaced))]] += sign*S[i, j]*coefficients[column]
    return out


def mixing_matrix(data):
    r, m, q = data['r'], data['m'], data['q']; softq = q[0]; rho = softq**2
    indices = np.array(sorted({tuple(sorted((s, i, j)))
                              for s in range(m)
                              for i, j in itertools.combinations([i for i in range(r) if i != s], 2)}))
    lookup = {tuple(t):i for i, t in enumerate(indices)}
    eigen = np.prod(q[indices], axis=1)
    c = np.zeros(len(indices)); noise = np.zeros((len(data['bases']), len(indices)))
    for word, weight in zip(data['triples'], data['weights']):
        A = word[:, :r]; N = word[:, r:r+m]
        c -= weight*minors(A, indices)
        for k, S in enumerate(data['bases']):
            for row in range(3):
                replaced = A.copy(); replaced[row] = 0; replaced[row, :m] = (N@S)[row]
                noise[k] -= weight*minors(replaced, indices)
    act = lambda S, f: exterior_action(S, f, indices, lookup)
    b = np.array([(2*rho/math.sqrt(6))*act(S, c)+
                  (2*softq*math.sqrt(1-softq**2)/math.sqrt(6))*d
                  for S, d in zip(data['bases'], noise)])
    size = len(data['bases']); quintic = np.zeros((size, size)); cubic = quintic.copy()
    for i, A in enumerate(data['bases']):
        for j, B in enumerate(data['bases']):
            quintic[i, j] = -2*c@act(A@B+B@A, c/(1-eigen))
            cubic[i, j] = -(6/rho)*np.sum(b[i]*b[j]/(rho-eigen))
    assert np.max(abs(quintic-quintic.T)) < 2e-10
    assert linalg.eigvalsh(quintic+cubic)[-1] < 2e-10
    return dict(quintic=quintic, cubic=cubic, c=c, b=b, indices=indices,
                denominators=eigen, noise=noise)


def coefficient(n):
    data = model(n); mix = mixing_matrix(data); size = len(data['bases'])
    direct = np.zeros((3, size, size)); symmetry_error = 0.
    for i, A in enumerate(data['bases']):
        for j, B in enumerate(data['bases']):
            direct[:, i, j] = direct_entry(A, B, data)
    symmetry_error = float(np.max(abs(direct-direct.transpose(0, 2, 1))))
    assert symmetry_error < 3e-9
    total = direct.sum(axis=0)+mix['quintic']+mix['cubic']
    eigen = linalg.eigvalsh((total+total.T)/2)
    if n == 1:
        exact = math.sqrt(3)/3-5/12-8*math.sqrt(15)/135
        assert abs(eigen[0]-exact) < 3e-12
    return dict(side=n, quotient_dimension=data['r'], interior_gauges=len(data['geometry']['inside']),
                minimum_frequency_squared=float(data['lam'][0]), spatial_minimum_multiplicity=data['m'],
                singlet_cluster_dimension=size, Gaussian_energy=float(-2*math.log(data['q'][0])),
                complete_coefficient_eigenvalues=eigen.tolist(), lowest_energy_coefficient=float(eigen[0]),
                direct_cubic_square_matrix=direct[0].tolist(), direct_quartic_matrix=direct[1].tolist(),
                direct_Haar_matrix=direct[2].tolist(), connected_quintic_matrix=mix['quintic'].tolist(),
                cubic_resolvent_matrix=mix['cubic'].tolist(), total_matrix=total.tolist(),
                connected_triples=len(mix['indices']), all_triples=math.comb(data['r'], 3),
                Hermitian_error=symmetry_error,
                cubic_mixing_eigenvalues=linalg.eigvalsh(mix['quintic']+mix['cubic']).tolist())


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--sides', type=int, nargs='+', default=[1, 2, 3])
    args = parser.parse_args()
    with threadpool_limits(limits=1):
        rows = []
        for n in args.sides:
            row = coefficient(n); rows.append(row)
            print(json.dumps(row), flush=True)
    path = ROOT/'tmp/ym-connected-cubic-diagnostic.json'
    path.write_text(json.dumps(dict(status='DIAGNOSTIC', boxes=rows,
        limitations=['Floating-point Gaussian coefficient calculation, not interval certification.',
                     'Fixed pinned boxes; no uniform growing-box remainder or continuum lower mass.',
                     'No finite-beta Wilson spectrum or new Lean proof.']), indent=2)+'\n')


if __name__ == '__main__':
    main()
