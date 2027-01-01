#!/usr/bin/env python3
"""Exact-polynomial diagnostics for the Gaussian signed residual lemma.

This is explicitly a Gaussian comparison, not a Wilson state computation.
"""
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import eval_hermitenorm


def polynomial_eigenstate(etas, energy, beta, rng):
    etas = np.asarray(etas, dtype=float)
    dimension = len(etas)
    indices = [n for n in itertools.product(range(energy+1), repeat=dimension)
               if np.dot(n, etas) == energy]
    nodes, weights = np.polynomial.hermite_e.hermegauss(9)
    weights /= math.sqrt(2*math.pi)
    positions = list(itertools.product(range(9), repeat=dimension))
    z = np.array([[nodes[i] for i in position] for position in positions])
    probability = np.array([np.prod(weights[list(position)]) for position in positions])
    x = z/np.sqrt(beta*etas)
    cache = {}
    def monomial(index):
        index = tuple(index)
        if min(index) < 0:
            return np.zeros(len(x))
        if index not in cache:
            value = np.ones(len(x))
            for i, degree in enumerate(index):
                value *= eval_hermitenorm(degree, z[:, i])/math.sqrt(math.factorial(degree))
            cache[index] = value
        return cache[index]
    coefficients = rng.normal(size=len(indices))
    coefficients /= np.linalg.norm(coefficients)
    f = np.zeros(len(x))
    gradient = np.zeros_like(x)
    hessian = np.zeros((len(x), dimension, dimension))
    for index, coefficient in zip(indices, coefficients):
        f += coefficient*monomial(index)
        for i in range(dimension):
            reduced = list(index)
            reduced[i] -= 1
            gradient[:, i] += coefficient*math.sqrt(beta*etas[i]*index[i])*monomial(reduced)
            for j in range(dimension):
                twice = reduced.copy()
                twice[j] -= 1
                multiplier = beta*math.sqrt(etas[i]*etas[j]*index[i]*max(0, reduced[j]))
                hessian[:, i, j] += coefficient*multiplier*monomial(twice)
    eigenvalue = beta*energy
    operator = -np.trace(hessian, axis1=1, axis2=2)+beta*np.sum((x*etas)*gradient, axis=1)
    error = np.sqrt(probability@((operator-eigenvalue*f)**2))
    assert error < 2e-11 and abs(probability@(f*f)-1) < 2e-12
    return (x, probability, f, gradient, hessian, eigenvalue,
            dict(eigenspace_dimension=len(indices),
                 total_polynomial_degrees=sorted(set(map(sum, indices))),
                 quadrature_points=len(x), eigenfunction_L2_error=float(error)))


def mixed_eigenspace_checks():
    rng = np.random.default_rng(20261115150)
    rows = []
    for etas, energy in [([1, 2, 3], 6), ([1, 1, 2], 4)]:
        k = np.diag(etas)
        root_k, inverse_k = np.diag(np.sqrt(etas)), np.diag(1/np.array(etas))
        for beta in [.5, 1., 3.]:
            for trial in range(3):
                x, weights, f, gradient, hessian, eigenvalue, info = polynomial_eigenstate(
                    etas, energy, beta, rng)
                g = gradient.T@(weights[:, None]*gradient)
                f_hessian = np.einsum('n,n,nij->ij', weights, f, hessian)
                raw = rng.normal(size=(3, 3))
                m = raw.T@raw
                m *= .8/np.linalg.norm(m, 2)
                h = root_k@m@root_k
                residual = -.5*np.einsum('ni,ij,nj->n', x, h, x)
                residual -= weights@residual
                gamma = np.sum(gradient*gradient, axis=1)
                direct = weights@(residual*(gamma-eigenvalue*f*f))
                signed_ibp = weights@(f*np.sum((x@h)*gradient, axis=1))
                predicted = np.trace(h@inverse_k@g)/beta
                errors = [abs(direct-predicted), abs(signed_ibp-predicted),
                          np.linalg.norm(f_hessian), np.linalg.norm(k@g-g@k),
                          abs(np.trace(g)-eigenvalue)]
                assert max(errors) < 4e-10, (etas, beta, errors)
                assert -1e-10 <= direct <= .8*eigenvalue/beta+1e-10
                rows.append(dict(eta=etas, beta=beta, trial=trial, eigenvalue=eigenvalue,
                                 signed_residual=float(direct), upper=.8*eigenvalue/beta,
                                 noncommutation_H_K=float(np.linalg.norm(h@k-k@h)),
                                 gradient_covariance_off_diagonal=float(np.linalg.norm(g-np.diag(np.diag(g)))),
                                 maximum_identity_error=float(max(errors)), **info))
    assert any(r['gradient_covariance_off_diagonal'] > .1 for r in rows if r['eta'] == [1, 1, 2])
    assert all(r['noncommutation_H_K'] > .01 for r in rows)
    return rows


def local_flow_checks():
    # A matrix with constant diagonal d=6 and eigenvalues 3,6,9.
    k = np.array([[6., 3., 0.], [3., 6., 0.], [0., 0., 6.]])
    d = 6.
    etas, rotation = np.linalg.eigh(k)
    h = k-k@k/(4*d)
    assert np.linalg.eigvalsh(h).min() > 0
    rng = np.random.default_rng(20261115151)
    rows = []
    for beta in [.25, 1., 4.]:
        # Energy 6 for eigenvalues [1,2,3] becomes energy 18 for [3,6,9].
        x_eig, weights, f, grad_eig, _, eigenvalue, _ = polynomial_eigenstate(
            [1, 2, 3], 6, 3*beta, rng)
        x, gradient = x_eig@rotation.T, grad_eig@rotation.T
        potential = -.5*np.einsum('ni,ij,nj->n', x, k, x)
        residual = -.5*np.einsum('ni,ij,nj->n', x, h, x)-np.trace(k)/(8*beta*d)
        minus_divergence = np.trace(k)/(8*beta*d)-np.sum((x@k)**2, axis=1)/(8*d)
        assert np.max(abs(minus_divergence-(potential-residual))) < 2e-12
        assert abs(weights@residual-weights@potential) < 2e-12
        gamma = np.sum(gradient*gradient, axis=1)
        direct = weights@((residual-weights@residual)*(gamma-eigenvalue*f*f))
        deformation = weights@np.einsum('ni,ij,nj->n', gradient, k, gradient)/(4*beta*d)
        error = abs(direct+deformation-eigenvalue/beta)
        assert direct >= 0 and error < 3e-10
        rows.append(dict(beta=beta, eigenvalue=eigenvalue, residual=float(direct),
                         deformation=float(deformation), exact_total=eigenvalue/beta,
                         identity_error=float(error)))
    return rows


def vanishing_gap_comparison():
    rows = []
    for n in [4, 8, 16, 32, 64, 256, 1024, 4096]:
        eta = 12*math.sin(math.pi/(2*(n+1)))**2
        gap, residual, ratio = eta, eta*(1-eta/24), 1-eta/24
        assert gap > 0 and residual > 0 and 0 < ratio < 1
        rows.append(dict(side=n, beta=1, Gaussian_gap=gap,
                         favorable_signed_residual=residual, relative_residual=ratio))
    assert rows[-1]['Gaussian_gap'] < 2e-6
    return rows


def main():
    result = dict(status='PASS', model='Gaussian comparison only',
                  Wilson_signed_residual_bound_proved=False, physical_mass_gap_proved=False,
                  mixed_eigenspaces=mixed_eigenspace_checks(), local_flow=local_flow_checks(),
                  vanishing_volume_gap=vanishing_gap_comparison())
    destination = Path(__file__).resolve().parents[1]/'tmp/ym-gaussian-signed-residual-diagnostic.json'
    destination.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', diagnostic=str(destination),
                          Gaussian_eigenstate_cases=len(result['mixed_eigenspaces']),
                          maximum_identity_error=max(r['maximum_identity_error'] for r in result['mixed_eigenspaces']),
                          maximum_local_flow_error=max(r['identity_error'] for r in result['local_flow']),
                          Wilson_signed_residual_bound_proved=False,
                          physical_mass_gap_proved=False), indent=2))


if __name__ == '__main__':
    main()
