#!/usr/bin/env python3
"""Local transverse-slice coefficient, including the quotient Jacobian.

This is a fixed-box coordinate change of the pinned Wilson transfer.
It does not assert global gauge fixing or a continuum spectral gap.
"""
import argparse
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import (ROOT, model as tree_model,
    direct_entry, mixing_matrix, minors, exterior_action)


def transverse_model(n):
    data = tree_model(n); d = data['geometry']; r = data['r']
    D = d['D'].toarray(); H = abs(D); G = D.T@D; Q = data['modes']
    q, sigma = data['q'], data['sigma']; interior = len(d['inside'])
    dimension = 2*r+interior
    u = np.zeros((len(d['keys']), dimension)); v = u.copy()
    z = np.zeros((interior+1, dimension))
    u[:d['count'], :r] = Q*np.sqrt(sigma)
    v[:d['count'], :r] = Q*(q*np.sqrt(sigma))
    v[:d['count'], r:2*r] = Q*np.sqrt(q)
    if interior:
        ev, vec = linalg.eigh(G)
        z[:interior, 2*r:] = (vec/np.sqrt(ev))@vec.T
        inverse_D = linalg.solve(G, D.T, assume_a='pos')
        projection = D@inverse_D
        M = H@inverse_D
        metric = np.diag((1+2*np.diag(projection))/3)-M*M.T
    else:
        projection = np.zeros((d['count'], d['count'])); M = projection.copy()
        metric = np.eye(d['count'])/3
    signs = np.array([1, 1, -1, -1])
    words = np.concatenate((u[d['faces']]*signs[None, :, None],
                            v[d['faces']]*signs[None, :, None],
                            np.stack((z[d['source'][:d['count']]], v[:d['count']],
                                      -z[d['target'][:d['count']]], -u[:d['count']]), axis=1)))
    triples = words[:, :3]+words[:, 1:]
    fields = np.concatenate((u[:d['count']], v[:d['count']], z[:interior]))
    data.update(u=u, v=v, z=z, words=words, triples=triples, fields=fields,
                metric=metric, plus_incidence=H, projector=projection, mixed_incidence=M)
    return data


def transverse_haar(A, B, data):
    Q = data['modes'][:, :data['m']]
    return float(4*data['sigma'][0]*np.trace(A@B@(Q.T@data['metric']@Q)))


def spatial_vertex(data, mix):
    # In the transverse slice E_z A3_temporal=0, and K1 is precisely
    # -1/2(V3 K0+K0 V3), where V3 is the spatial cubic polynomial.
    r = data['r']; count = len(data['geometry']['faces']); indices = mix['indices']
    vertex = np.zeros(len(indices))
    for word in data['triples'][:count]:
        vertex += minors(word[:, :r], indices)
    return vertex


def spatial_cubic_check(data, mix):
    vertex = spatial_vertex(data, mix); indices = mix['indices']
    ell = mix['denominators']; rho = data['q'][0]**2
    expected_c = -.5*(1+ell)*vertex
    lookup = {tuple(t):i for i, t in enumerate(indices)}
    expected_b = np.array([-(rho+ell)/math.sqrt(6)*
                           exterior_action(S, vertex, indices, lookup) for S in data['bases']])
    error_c = float(np.max(abs(mix['c']-expected_c)))
    error_b = float(np.max(abs(mix['b']-expected_b)))
    assert error_c < 2e-12 and error_b < 2e-12
    return dict(vacuum_source_error=error_c, excited_source_error=error_b)


def static_cubic_matrix(data, mix):
    vertex = spatial_vertex(data, mix); indices = mix['indices']
    lookup = {tuple(t):i for i, t in enumerate(indices)}
    act = lambda S, f: exterior_action(S, f, indices, lookup)
    ell = mix['denominators']; rho = data['q'][0]**2
    ground_weight = (1+ell)/(1-ell); excited_weight = (rho+ell)/(rho-ell)
    result = np.zeros((len(data['bases']), len(data['bases'])))
    for i, A in enumerate(data['bases']):
        for j, B in enumerate(data['bases']):
            result[i, j] = (-vertex@act(A@B+B@A, ground_weight*vertex)-
                            2*np.sum(act(A, vertex)*excited_weight*act(B, vertex)))
    assert linalg.eigvalsh(result)[-1] < 3e-12
    return result


def static_cubic_check(data, mix):
    count = 2*len(data['geometry']['faces'])
    spatial = dict(data, triples=data['triples'][:count], words=data['words'][:count],
                   weights=data['weights'][:count])
    direct = np.array([[direct_entry(A, B, spatial)[0] for B in data['bases']] for A in data['bases']])
    combined = direct+mix['quintic']+mix['cubic']; predicted = static_cubic_matrix(data, mix)
    error = float(np.max(abs(combined-predicted)))
    assert error < 3e-12
    return dict(full_static_cubic_matrix=predicted.tolist(),
                eigenvalues=linalg.eigvalsh(predicted).tolist(),
                direct_plus_resolvents_error=error)


def coefficient(n, reference):
    data = transverse_model(n); mix = mixing_matrix(data); size = len(data['bases'])
    direct = np.zeros((3, size, size)); missing_FP = np.zeros((size, size))
    for i, A in enumerate(data['bases']):
        for j, B in enumerate(data['bases']):
            raw = direct_entry(A, B, data)
            missing_FP[i, j] = raw[2]
            raw[2] = transverse_haar(A, B, data)
            direct[:, i, j] = raw
    total = direct.sum(axis=0)+mix['quintic']+mix['cubic']
    error = float(np.max(abs(total-np.array(reference['total_matrix']))))
    assert error < 4e-9
    eigen = linalg.eigvalsh((total+total.T)/2)
    without_FP = total-direct[2]+missing_FP
    TQ = data['modes'].T@data['metric']@data['modes']
    metric_eigen = linalg.eigvalsh(TQ)
    assert metric_eigen[0] >= 1/3-2e-12
    result = dict(side=n, full_coefficient_eigenvalues=eigen.tolist(),
                agreement_with_tree_matrix=error, direct_cubic_square_matrix=direct[0].tolist(),
                direct_quartic_matrix=direct[1].tolist(), quotient_Haar_matrix=direct[2].tolist(),
                connected_quintic_matrix=mix['quintic'].tolist(),
                cubic_resolvent_matrix=mix['cubic'].tolist(), total_matrix=total.tolist(),
                incorrect_no_FP_eigenvalues=linalg.eigvalsh((without_FP+without_FP.T)/2).tolist(),
                projected_Jacobian_metric_min=float(metric_eigen[0]),
                projected_Jacobian_metric_max=float(metric_eigen[-1]),
                full_Jacobian_metric_norm=float(linalg.norm(data['metric'], 2)),
                cubic_source=spatial_cubic_check(data, mix))
    if n <= 3:
        result['static_cubic_cancellation'] = static_cubic_check(data, mix)
    return result


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--sides', nargs='+', type=int, default=[1, 2, 3])
    args = parser.parse_args()
    references = {x['side']:x for x in json.loads((ROOT/'tmp/ym-connected-cubic-diagnostic.json').read_text())['boxes']}
    rows = []
    with threadpool_limits(limits=1):
        for n in args.sides:
            row = coefficient(n, references[n]); rows.append(row); print(json.dumps(row), flush=True)
    path = ROOT/'tmp/ym-transverse-correction-diagnostic.json'
    path.write_text(json.dumps(dict(status='PASS', boxes=rows,
        limitations=['Local slice and fixed-box coefficient; no global gauge-fixing claim.',
                     'Floating point cross-coordinate agreement, not interval certification.',
                     'No uniform transfer remainder or continuum mass gap.']), indent=2)+'\n')


if __name__ == '__main__':
    main()
