#!/usr/bin/env python3
"""Finite-field Wilson temporal metric and restored soft Gaussian volume.

Exact differential geometry plus original-action derivatives. The local
Gaussian normalization is not the full interacting transfer comparison.
"""
import json
import math

import numpy as np
from scipy import linalg
from threadpoolctl import threadpool_limits

from probe_yang_mills_connected_cubic import ROOT
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_flat_quotient_geometry import hard_project
from probe_yang_mills_swarm_nonflat_measure import model, augmented, haar_log
from check_yang_mills_transverse_jacobian import cross


def coordinate_metric(data, A):
    """All nine constants, all hard fields and all rooted gauges retained."""
    N = data['N']; matrices = augmented(data, A)
    b, C = matrices['b'], matrices['C']
    Jblocks = [linalg.inv(b[3*e:3*e+3, 3*e:3*e+3]+cross(a))
               for e, a in enumerate(A.reshape(-1, 3))]
    J = linalg.block_diag(*Jblocks)
    gauge_log = b@data['root']['D']-C@data['H']
    soft_log = np.zeros((9*N, 9))
    for j in range(9):
        tangent = np.eye(9)[j].reshape(3, 3)
        source = np.zeros((N, 3))
        for mu in range(3):
            source += 2*np.einsum('ab,nb->na', data['O'][mu].T,
                                 np.cross(A[:, mu], tangent[mu]))
        correction = data['Dh']@linalg.solve(data['G'], data['W'].T@source.ravel(), assume_a='pos')
        z = np.tile(tangent, (N, 1, 1)).ravel()
        soft_log[:, j] = (b-C)@z+correction
    D = J@gauge_log[:, 3:]
    S = J@soft_log
    H = J@data['Q']
    gram = D.T@D; chol = linalg.cho_factor(gram)
    quotient = np.eye(9*N)-D@linalg.cho_solve(chol, D.T)
    Gcc, Gca, Gaa = S.T@quotient@S, S.T@quotient@H, H.T@quotient@H
    hard_chol = linalg.cho_factor(Gaa)
    schur = Gcc-Gca@linalg.cho_solve(hard_chol, Gca.T)
    full = np.block([[Gcc, Gca], [Gca.T, Gaa]])
    log_gauge = float(np.log(np.diag(chol[0])).sum())
    log_hard = float(np.log(np.diag(hard_chol[0])).sum())
    soft_chol = linalg.cho_factor(schur)
    log_soft = float(np.log(np.diag(soft_chol[0])).sum())
    log_full = float(np.linalg.slogdet(np.column_stack((D, S, H)))[1])
    expected_log_J = (data['root']['log_full_jacobian']+
                      haar_log(A)+np.linalg.slogdet(matrices['M'])[1])
    assert abs(log_full-expected_log_J) < 2e-9
    assert abs(log_full-log_gauge-log_hard-log_soft) < 2e-9
    return dict(D=D, S=S, H=H, gram=gram, chol=chol, quotient=quotient,
                Gcc=Gcc, Gca=Gca, Gaa=Gaa, full=full, schur=schur,
                log_gauge=log_gauge, log_hard=log_hard, log_soft=log_soft,
                log_full=log_full, expected_log_J=float(expected_log_J),
                coordinate_Jacobian_error=abs(log_full-expected_log_J),
                Schur_volume_error=abs(log_full-log_gauge-log_hard-log_soft))


def original_temporal_action(data, A, tangent, xi, t):
    n = data['n']
    U = qmul(qexp(data['angles'])[None], qexp(A)).reshape(n, n, n, 3, 4)
    V = qmul(U, qexp(t*tangent.reshape(n, n, n, 3, 3)))
    g = qexp(t*xi.reshape(n, n, n, 3))
    total = 0.
    for mu in range(3):
        word = qmul(qmul(qmul(g, V[..., mu, :]),
                        qinv(np.roll(g, -1, axis=mu))), qinv(U[..., mu, :]))
        delta = word.copy(); delta[..., 0] -= 1
        total += .5*float(np.sum(delta*delta))
    return total


def temporal_check(data, A, metric, rng):
    c = rng.normal(size=9)
    a = rng.normal(size=metric['H'].shape[1])
    vector = np.r_[c, a]; vector /= np.linalg.norm(vector)
    tangent = metric['S']@vector[:9]+metric['H']@vector[9:]
    xi = np.zeros((data['N'], 3))
    xi[1:] = -linalg.cho_solve(metric['chol'], metric['D'].T@tangent).reshape(-1, 3)
    expected = float(vector@metric['full']@vector)
    def second(t):
        return (original_temporal_action(data, A, tangent, xi, t)+
                original_temporal_action(data, A, tangent, xi, -t))/t**2
    coarse, fine = second(.01), second(.005)
    value = (4*fine-coarse)/3
    error = abs(value-expected)
    assert error < 3e-8
    # Independently minimize hard increments at fixed soft increment.
    c = rng.normal(size=9); c /= np.linalg.norm(c)
    optimum = -linalg.solve(metric['Gaa'], metric['Gca'].T@c, assume_a='pos')
    combined = np.r_[c, optimum]
    minimized = float(combined@metric['full']@combined)
    schur = float(c@metric['schur']@c)
    assert abs(minimized-schur) < 3e-10
    return dict(original_temporal_Hessian_error=error,
                exact_temporal_Hessian=expected, finite_temporal_Hessian=value,
                hard_minimization_error=abs(minimized-schur))


def central_normal_certificate(data, A, metric):
    """Independent nine-normal covector formula, at the central C only."""
    mats=augmented(data,A);d=data['T'].shape[1]
    F=mats['M'][:d,:d];E=mats['M'][:d,d:];D=mats['M'][d:,d:]
    small=D-E.T@linalg.solve(F,E,assume_a='pos')
    L=data['Z']-data['T']@linalg.solve(F,E,assume_a='pos')
    normal=(mats['b']-mats['C'])@L
    normal_gram=normal.T@normal
    expected=data['N']*small@linalg.solve(normal_gram,small,assume_a='pos')
    orthogonal=max(float(np.max(abs(normal.T@metric['D']))),
                   float(np.max(abs(normal.T@metric['H']))))
    pairing=float(np.max(abs(normal.T@metric['S']/math.sqrt(data['N'])-small)))
    metric_error=float(np.max(abs(expected-metric['schur'])))
    log_formula=4.5*math.log(data['N'])+np.linalg.slogdet(small)[1]-.5*np.linalg.slogdet(normal_gram)[1]
    log_error=abs(log_formula-metric['log_soft'])
    assert max(orthogonal,pairing,metric_error,log_error)<2e-9
    inverse_correction=data['N']*linalg.inv(metric['schur'])-np.eye(9)
    inverse_correction=(inverse_correction+inverse_correction.T)/2
    qextra=2*float(np.sum(A*A))/(3*data['N'])+float(np.sum(mats['B']**2))
    # Exact finite-field estimate, not a Taylor approximation. The
    # hypotheses are checked before applying its universal constant.
    assert np.max(np.linalg.norm(A,axis=-1))<=.5+1e-12
    assert linalg.eigvalsh(mats['M'])[0]>=3/8
    correction_min=float(linalg.eigvalsh(inverse_correction)[0])
    correction_trace=float(np.trace(inverse_correction))
    assert correction_min>-2e-10
    assert correction_trace<=256*qextra+2e-9
    return dict(normal_covector_orthogonality_error=orthogonal,
                normal_soft_pairing_error=pairing,normal_Schur_metric_error=metric_error,
                exact_normal_volume_formula_error=log_error,
                inverse_metric_correction_minimum=correction_min,
                inverse_metric_correction_trace=correction_trace,
                exact_good_set_trace_bound=256*qextra)


def finite_field_cases():
    rows = []; rng = np.random.default_rng(2026111710)
    for n in (2, 3, 4):
        for alpha in ([0., 0., 0.], [.3, -.4, .2]):
            data = model(n, alpha)
            for amplitude in (0., .12, .3):
                A = hard_project(data, rng.normal(size=(n**3, 3, 3)))
                A *= amplitude/np.max(np.linalg.norm(A, axis=-1))
                metric = coordinate_metric(data, A)
                minimum = float(linalg.eigvalsh(augmented(data, A)['M'])[0])
                assert minimum > .375
                # Suppressing common powers of 2pi/beta, gauge+hard
                # integration leaves sqrt(det Ssoft); full integration
                # cancels that factor exactly.
                frozen_log = metric['log_full']-metric['log_gauge']-metric['log_hard']
                restored_log = frozen_log-metric['log_soft']
                assert abs(restored_log) < 2e-9
                row=dict(side=n, holonomy=alpha, maximum_link_amplitude=amplitude,
                    augmented_matrix_minimum=minimum,
                    soft_Schur_eigenvalue_range=[float(linalg.eigvalsh(metric['schur'])[0]),
                                                float(linalg.eigvalsh(metric['schur'])[-1])],
                    frozen_soft_log_volume=frozen_log, restored_log_normalization=restored_log,
                    coordinate_Jacobian_error=metric['coordinate_Jacobian_error'],
                    Schur_volume_error=metric['Schur_volume_error'],
                    **temporal_check(data, A, metric, rng))
                if alpha==[0.,0.,0.]:
                    row.update(central_normal_certificate(data,A,metric))
                rows.append(row)
    return rows


def quadratic_soft_volume_cases():
    rows = [];rng=np.random.default_rng(2026111711)
    for n in (2, 3, 4):
        data = model(n, [0., 0., 0.]); N = data['N']
        center = coordinate_metric(data, np.zeros((N, 3, 3)))['log_soft']
        wave = np.cos(2*math.pi*data['points'][:, 0]/n)
        wave /= np.linalg.norm(wave)
        soft = np.zeros((N, 3, 3)); soft[:, 1, 0] = wave
        fields=[soft]
        for _ in range(2):
            A=hard_project(data,rng.normal(size=(N,3,3)));A/=np.linalg.norm(A);fields.append(A)
        for trial,A in enumerate(fields):
            def coefficient(t):
                plus = coordinate_metric(data, t*A)['log_soft']
                minus = coordinate_metric(data, -t*A)['log_soft']
                return -(plus+minus-2*center)/(2*t*t)
            coarse, fine = coefficient(.02), coefficient(.01)
            value = (4*fine-coarse)/3
            B=augmented(data,A)['B']
            conditional_extra = 2*float(np.sum(A*A))/(3*N)+float(np.sum(B*B))
            expected=1.5*conditional_extra
            error=abs(value-expected)
            assert error<3e-8
            row=dict(side=n,trial=trial,lowest_mode=(trial==0),
                soft_volume_quadratic_loss=value,
                conditional_moving_constant_Jacobian_extra=conditional_extra,
                exact_three_halves_prediction=expected,coefficient_identity_error=error,
                difference_from_conditional_extra=value-conditional_extra,
                refinement_change=abs(fine-coarse))
            if trial==0:
                lam=4*math.sin(math.pi/n)**2
                assert abs(conditional_extra-(2/(3*N)+8/(N*lam)))<3e-12
            rows.append(row)
    return rows


def main():
    with threadpool_limits(limits=1):
        fields = finite_field_cases(); quadratic = quadratic_soft_volume_cases()
    out = dict(status='PASS', finite_field_temporal_Schur_cases=fields,
        quadratic_soft_volume_diagnostics=quadratic,
        exact_finite_field_metric_determinant_identity=True,
        uniform_Laplace_remainder_proved=False,
        full_conditional_coefficient_cancellation_proved=False,
        physical_mass_gap_proved=False)
    path = ROOT/'tmp/ym-soft-schur-volume-diagnostic.json'
    path.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', path=str(path), counts=[len(fields), len(quadratic)],
                         quadratic=quadratic)))


if __name__ == '__main__':
    main()
