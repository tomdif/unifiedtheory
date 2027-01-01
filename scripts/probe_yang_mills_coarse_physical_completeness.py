#!/usr/bin/env python3
"""Exact finite reflection/physical-projection algebra diagnostics.

The temporal center-valued Wilson words are genuine finite models.
Their simple output channel is not the accepted non-Abelian RG algorithm.
The actual-kernel theorems are proved analytically in the accompanying note.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('OMP_NUM_THREADS', '1')
from itertools import product
from pathlib import Path
import json
import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def spins(n):
    return np.asarray(list(product((-1., 1.), repeat=n)))


def reflection_index(states):
    lookup = {tuple(x): i for i, x in enumerate(states)}
    reflected = states[:, (-np.arange(states.shape[1])) % states.shape[1]]
    return np.asarray([lookup[tuple(x)] for x in reflected])


def gram(x, y, probability, reflection):
    return x[reflection].conj().T @ (probability[:, None] * y)


def close(x, y, tol=3e-11):
    error = float(np.max(np.abs(x-y)))
    assert error < tol, (error, x, y)
    return error


def path_cases(beta, noise):
    u, v = spins(8), spins(4)
    ru, rv = reflection_index(u), reflection_index(v)
    density = np.exp(beta * np.sum(u*np.roll(u, -1, axis=1), axis=1))
    mu = density/density.sum()
    prediction = u[:, ::2]
    kernel = np.prod((1+noise*prediction[:, None, :]*v[None, :, :])/2, axis=2)
    close(kernel.sum(axis=1), np.ones(len(u)))
    coarse = mu @ kernel
    posterior = kernel.T*mu[None, :]/coarse[:, None]
    close(posterior.sum(axis=1), np.ones(len(v)))
    close(kernel[ru][:, rv], kernel)
    close(coarse[rv], coarse)

    # All fine sources and coarse probes are strictly in the positive half.
    monomials = [np.prod(u[:, [j+1 for j in range(3) if mask & (1 << j)]],
                         axis=1) for mask in range(8)]
    f = np.column_stack(monomials+[u[:, 1]+1j*u[:, 2]])
    g = np.column_stack((np.ones(len(v)), v[:, 1], 2*v[:, 1]))
    pf, cf, pg = None, posterior @ f, kernel @ g
    a = gram(f, f, mu, ru)
    d = gram(g, g, coarse, rv)
    x = gram(f, pg, mu, ru)
    mix_error = close(x, gram(cf, g, coarse, rv))
    iso_error = close(d, gram(pg, pg, mu, ru))
    full = np.block([[a, x], [x.conj().T, d]])
    assert np.linalg.eigvalsh((full+full.conj().T)/2).min() > -3e-12

    # The posterior really uses negative/outside-time output data.
    varies_outside = 0.
    for i in range(len(v)):
        for j in range(len(v)):
            if v[i, 1] == v[j, 1]:
                varies_outside = max(varies_outside, abs(cf[i, 1]-cf[j, 1]))
    assert varies_outside > .01
    cp_failure = np.linalg.norm(posterior @ pg-g)
    assert cp_failure > .01

    dinv = np.linalg.pinv(d, rcond=1e-12)
    coefficients = dinv @ x.conj().T
    approximant = g @ coefficients
    residual = f-kernel @ approximant
    schur = a-x @ dinv @ x.conj().T
    schur_error = close(schur, gram(residual, residual, mu, ru))
    assert np.linalg.eigvalsh((schur+schur.conj().T)/2).min() > -3e-12
    assert np.linalg.matrix_rank(d, tol=1e-11) == 2
    full_cf_gram = gram(cf, cf, coarse, rv)
    reflected_loss = a-full_cf_gram
    loss_minimum = float(np.linalg.eigvalsh(
        (reflected_loss+reflected_loss.conj().T)/2).min())
    if beta < 1:
        assert loss_minimum < -1e-8
    e = cf-approximant
    split_error = close(schur, a-full_cf_gram+gram(e, e, coarse, rv))

    pf = kernel @ cf
    r = f-pf
    noise_form = full_cf_gram-gram(pf, pf, mu, ru)
    ledger_error = close(a-full_cf_gram, gram(r, r, mu, ru)+noise_form)
    return [
        dict(kind='original_temporal_Wilson_mixed_OS_identity', beta=beta,
             output_noise_coefficient=noise, fine_configurations=len(u),
             coarse_configurations=len(v), mixed_error=mix_error,
             separated_forward_isometry_error=iso_error,
             posterior_outside_future_variation=float(varies_outside),
             Euclidean_CP_not_identity=float(cp_failure)),
        dict(kind='null_probe_Schur_and_exact_reflected_reconstruction',
             beta=beta, probe_rank=2, probes=3, source_columns=f.shape[1],
             Schur_error=schur_error, reconstruction_split_error=split_error,
             one_level_reflected_ledger_error=ledger_error,
             reflected_posterior_loss_minimum=loss_minimum)
    ]


def reducing_cases(q1, q2, clock):
    # Two independent center-valued temporal Wilson rotors. Haar is uniform.
    transition = lambda q: np.array([[1+q, 1-q], [1-q, 1+q]])/2
    p = np.kron(transition(q1), transition(q2))
    s = spins(2)
    modes = np.column_stack((np.ones(4), s[:, 0], s[:, 1], s[:, 0]*s[:, 1]))/2
    eigenvalues = np.array([1., q1, q2, q1*q2])
    close(p, modes @ np.diag(eigenvalues) @ modes.T)
    h = modes @ np.diag(-np.log(eigenvalues)/clock) @ modes.T
    projections = [modes[:, :rank] @ modes[:, :rank].T for rank in (1, 2, 4)]
    for a in projections:
        close(a@a, a)
        close(a@h, h@a)
    for a, b in zip(projections, projections[1:]):
        close(a@b, a)
    phi = np.array([.1, -.3, .8, .4])
    increments = [b-a for a, b in zip(projections, projections[1:])]
    close(np.linalg.norm((np.eye(4)-projections[0])@phi)**2,
          sum(np.linalg.norm(d@phi)**2 for d in increments))
    # Any finite buffer has the same image rank; it changes conditioning.
    buffer_ranks = []
    for steps in (0, 1, 7):
        shifted = modes[:, :2]*eigenvalues[:2]**steps
        buffer_ranks.append(int(np.linalg.matrix_rank(shifted)))
    assert buffer_ranks == [2, 2, 2]

    q = np.eye(4)-projections[1]
    eta = 1/(1-q2)
    bound = eta*(np.eye(4)-p)-q
    assert np.linalg.eigvalsh(bound).min() > -3e-12
    threshold = -np.log1p(-1/eta)/clock
    missing_floor = -np.log(q2)/clock
    close(threshold, missing_floor)
    too_small = eta*.99*(np.eye(4)-p)-q
    assert np.linalg.eigvalsh(too_small).min() < -.009
    return [
        dict(kind='nested_reducing_images_and_buffer_rank', q1=q1, q2=q2,
             physical_clock=clock, image_ranks=[1, 2, 4],
             finite_buffer_ranks=buffer_ranks, positive_projection_ledger=True),
        dict(kind='sharp_relative_physical_band_certificate', q1=q1, q2=q2,
             physical_clock=clock, minimal_eta=eta,
             strict_capture_threshold=threshold, first_missing_energy=missing_floor,
             slightly_smaller_eta_fails=True)
    ]


def main():
    rows=[]
    for beta, noise in ((.15, .35), (.7, .8), (1.4, .95)):
        rows += path_cases(beta, noise)
    for q1, q2, clock in ((.6, .3, 1.), (.8, .7, .2), (.5, .99, .01)):
        rows += reducing_cases(q1, q2, clock)
    output=dict(status='PASS', high_level_cases=len(rows), cases=rows,
                diagnostic_not_accepted_RG=True,
                actual_continuum_source_completeness_proved=False,
                physical_continuum_gap_proved=False)
    destination=ROOT/'tmp/ym-coarse-physical-completeness-diagnostic.json'
    destination.write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', high_level_cases=len(rows),
                         diagnostic=str(destination))))


if __name__ == '__main__':
    main()
