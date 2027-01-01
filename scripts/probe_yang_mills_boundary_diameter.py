#!/usr/bin/env python3
"""Certificates for an extensive Wilson boundary projective diameter.

The Wilson partition bounds are analytical. These checks cover integer
frustration algebra, full quaternion slab integrands, exact constants,
and the distinction between projective and weighted L2 contraction.
No numerical Wilson transfer spectrum or physical mass is computed.
"""
from fractions import Fraction as F
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy import sparse
from threadpoolctl import threadpool_limits

from probe_yang_mills_energy_generator import gradients
from probe_yang_mills_linearized_blocking import qexp, qmul, qinv
from probe_yang_mills_reflection_critical import lattice

ROOT = Path(__file__).resolve().parents[1]


def geometry(n):
    sites, edges, faces, targets, _ = lattice(n, 3)
    coords = np.array(sites)
    source = np.repeat(np.arange(len(sites)), 3)
    signs = np.array([(-1)**sum(x[:mu]) for x in sites for mu in range(3)], dtype=np.int64)
    return coords, edges, faces, source, targets, signs


def center_signs(coords, n, bits):
    return np.array([-1 if bits[mu] and x[mu] == n-1 else 1
                     for x in coords for mu in range(3)], dtype=np.int64)


def temporal_real(U, W, g, source, target):
    return qmul(qmul(qmul(g[source], W), qinv(g[target])), qinv(U))[:, 0]


def integer_frustration_checks():
    rows = []
    for n in (4, 6, 8):
        coords, edges, faces, source, target, basic = geometry(n)
        volume = len(coords)
        identity = sparse.eye(volume, dtype=np.int64, format='csr')
        for bits in itertools.product((0, 1), repeat=3):
            signs = basic*center_signs(coords, n, bits)
            assert np.all(np.prod(signs[faces], axis=1) == -1)
            T = [sparse.csr_matrix((signs[mu::3], (np.arange(volume), target[mu::3])),
                                   shape=(volume, volume), dtype=np.int64) for mu in range(3)]
            for a in T:
                check = a.T@a-identity; check.eliminate_zeros()
                assert check.nnz == 0
            for mu, nu in itertools.combinations(range(3), 2):
                for a in (T[mu], T[mu].T):
                    for b in (T[nu], T[nu].T):
                        check = a@b+b@a; check.eliminate_zeros()
                        assert check.nnz == 0
            A = sum((a+a.T for a in T), sparse.csr_matrix((volume, volume), dtype=np.int64))
            certificate = sum(((a-a.T).T@(a-a.T) for a in T),
                              sparse.csr_matrix((volume, volume), dtype=np.int64))
            check = 12*identity-A@A-certificate; check.eliminate_zeros()
            assert check.nnz == 0
            rows.append(dict(side=n, volume=volume, center_bits=list(bits),
                all_spatial_plaquettes_negative=True,
                all_signed_translation_anticommutators_exactly_zero=True,
                exact_sum_of_squares='12I-A^2=sum (T-T*)*(T-T*)',
                energy_upper='sqrt(3)*V'))
    return rows


def quaternion_slab_checks():
    rng = np.random.default_rng(2026111512)
    frustrated, flat, diagonal = [], [], []
    for n in (4, 6, 8):
        coords, edges, faces, source, target, signs = geometry(n)
        volume = len(coords)
        I = np.zeros((len(edges), 4)); I[:, 0] = 1
        Ffield = I*signs[:, None]
        hol = gradients(Ffield, faces)[0]
        assert np.max(abs(hol[:, 0]+1)) == 0 and np.max(abs(hol[:, 1:])) == 0
        assert np.sum(1-hol[:, 0]) == 6*volume
        for family in ('random', 'near_identity', 'near_common', 'central'):
            if family == 'central':
                g = np.zeros((volume, 4)); g[:, 0] = rng.choice((-1., 1.), volume)
            else:
                g = qexp((.02 if family != 'random' else 1.)*rng.normal(size=(volume, 3)))
                if family == 'near_common':
                    g = qmul(g, qexp(rng.normal(size=(1, 3))))
            ferro = float(np.sum(g[source]*g[target]))
            signed = float(np.sum(signs*np.sum(g[source]*g[target], axis=1)))
            cases = [float(np.sum(temporal_real(U, W, g, source, target)))
                     for U, W in ((I, I), (Ffield, Ffield), (I, Ffield), (Ffield, I))]
            error = float(np.max(abs(np.array(cases)-np.array([ferro, ferro, signed, signed]))))
            assert error < 3e-12
            assert signed <= math.sqrt(3)*volume+1e-12
            frustrated.append(dict(side=n, spin_family=family, slab_identity_error=error,
                frustrated_energy=signed, analytic_upper=math.sqrt(3)*volume))
        H = I.copy()
        seam = [3*x for x in range(volume) if coords[x, 0] == n-1]
        H[seam] = np.array([0., 1., 0., 0.])
        assert np.max(abs(gradients(H, faces)[0]-np.array([1., 0., 0., 0.]))) == 0
        for bits in itertools.product((0, 1), repeat=3):
            W = H*center_signs(coords, n, bits)[:, None]
            assert np.max(abs(gradients(W, faces)[0]-np.array([1., 0., 0., 0.]))) == 0
            angles = np.array([(-1 if bits[0] else 1)*math.pi/2,
                               bits[1]*math.pi, bits[2]*math.pi])
            tangent = np.zeros((volume, 3)); tangent[:, 0] = -(coords@angles)/n
            g = qexp(tangent)
            energy = float(np.sum(temporal_real(I, W, g, source, target)))
            exact = volume*float(np.sum(np.cos(angles/n)))
            error = abs(energy-exact)
            assert error < 3e-12
            assert energy <= volume*(2+math.cos(math.pi/(2*n)))+3e-12
            flat.append(dict(side=n, center_bits=list(bits), all_spatial_plaquettes_positive=True,
                explicit_twist_energy=energy, Fourier_maximum=exact,
                attainable_energy_error=error))
        if n == 4:
            arbitrary = qexp(rng.normal(size=(len(edges), 3)))
            for beta in (1., 2., 20., 100.):
                delta = 1/math.sqrt(beta)
                directions = rng.normal(size=(volume, 3))
                directions /= np.linalg.norm(directions, axis=1)[:, None]
                g = qexp(directions*(delta*rng.uniform(size=volume))[:, None])
                for label, field in (('flat_toron', H), ('frustrated', Ffield), ('arbitrary', arbitrary)):
                    values = temporal_real(field, field, g, source, target)
                    assert np.min(values) >= math.cos(2*delta)-3e-14
                    diagonal.append(dict(beta=beta, field_family=label,
                        smallest_diagonal_temporal_trace=float(np.min(values)),
                        proved_pointwise_lower=math.cos(2*delta)))
    return dict(frustrated_cases=frustrated, flat_toron_cases=flat,
                diagonal_ball_cases=diagonal)


def exact_threshold_checks():
    exp2 = sum(F(2)**j/F(math.factorial(j)) for j in range(6))
    exp3 = sum(F(3)**j/F(math.factorial(j)) for j in range(9))
    assert exp2 == F(109, 15) and exp2 > F(1188, 175)
    assert exp3 == F(89641, 4480) and exp3 > 20
    assert F(7, 4)**2 > 3
    assert F(3, 4)*20-F(3, 2)*3-8 == F(5, 2)
    assert F(3, 4)-F(3, 2)/20 == F(27, 40)
    assert 6**2-6*2-11 == 13
    assert 2*6-F(6, 6) > 0
    ball_rows = []
    for beta in (1., 2., 20., 100., 10000.):
        delta = 1/math.sqrt(beta)
        actual = (delta-math.sin(delta)*math.cos(delta))/math.pi
        lower = 25/(54*math.pi)*delta**3
        assert actual >= lower
        ball_rows.append(dict(beta=beta, Haar_ball_mass=actual, proved_lower=lower))
    diameter_rows = []
    for n in (4, 6, 8, 16):
        volume = n**3
        for beta in (20., 40., 100.):
            bracket = (3-math.sqrt(3))*beta-1.5*math.log(beta)-6+math.log(25/(54*math.pi))
            lower = 2*volume*bracket-2*math.log(8)
            assert lower >= beta*volume-2*math.log(8)
            diameter_rows.append(dict(side=n, beta=beta,
                proved_neutral_diameter_lower=lower,
                simpler_neutral_lower=beta*volume-2*math.log(8),
                log_upper_on_one_step_projective_defect=math.log(16)-beta*volume/2))
    flat_rows = []
    for n in (6, 8, 16, 32):
        beta = 4*n**4
        lower = 2*n**3*(beta*(1-math.cos(math.pi/(2*n)))-1.5*math.log(beta)-8)-2*math.log(8)
        assert lower >= n**5
        flat_rows.append(dict(side=n, beta=beta, proved_flat_neutral_diameter_lower=lower,
            simpler_lower=n**5, coupling_sequence_is_not_the_physical_logarithmic_trajectory=True))
    return dict(exp2_rational_lower=str(exp2), exp3_rational_lower=str(exp3),
        beta20_margin_lower='5/2', derivative_lower_after20='27/40',
        flat_side6_margin_lower=13, Haar_ball_cases=ball_rows,
        neutral_diameter_cases=diameter_rows, flat_joint_sequence_cases=flat_rows)


def tensor_and_normalization_checks():
    rng = np.random.default_rng(2026111513)
    base = np.array([[.75, .25], [.25, .75]])
    rows = []
    for factors in range(1, 8):
        matrix = np.array([[1.]])
        for _ in range(factors):
            matrix = np.kron(matrix, base)
        count = len(matrix)
        eigenvalues = np.linalg.eigvalsh(matrix)
        expected = sorted([2.**(-sum(bits)) for bits in itertools.product((0, 1), repeat=factors)])
        assert np.max(abs(eigenvalues-expected)) < 3e-13
        vacuum = np.ones(count)/math.sqrt(count)
        centered_norm = float(np.linalg.norm(matrix-np.outer(vacuum, vacuum), 2))
        assert abs(centered_norm-.5) < 3e-13
        corner_ratio = F(9)**factors
        diameter = math.log(float(corner_ratio))
        assert abs(diameter-4*factors*math.atanh(.5)) < 1e-13
        # A nontrivial positive multiplication and its actual Perron/Doob
        # normalization preserve the same rectangle ratios.
        weight = np.exp(.3*rng.normal(size=count))
        kernel = weight[:, None]*matrix*weight[None, :]
        ev, vectors = np.linalg.eigh(kernel)
        h = vectors[:, -1]
        if np.sum(h) < 0:
            h *= -1
        assert np.min(h) > 0
        transition = kernel*h[None, :]/(ev[-1]*h[:, None])
        assert np.max(abs(np.sum(transition, axis=1)-1)) < 3e-13
        def log_rectangle(K):
            return math.log(K[0, 0])+math.log(K[-1, -1])-math.log(K[0, -1])-math.log(K[-1, 0])
        error = max(abs(log_rectangle(kernel)-diameter), abs(log_rectangle(transition)-diameter))
        assert error < 3e-13
        rows.append(dict(factors=factors, exact_rectangle_ratio=str(corner_ratio),
            projective_diameter=diameter, projective_contraction=math.tanh(diameter/4),
            centered_L2_norm=centered_norm, positive_scaling_and_Doob_rectangle_error=error))
    return rows


def main():
    with threadpool_limits(limits=1):
        integer = integer_frustration_checks()
        slabs = quaternion_slab_checks()
        thresholds = exact_threshold_checks()
        tensors = tensor_and_normalization_checks()
    data = dict(status='PASS', exact_signed_translation_cases=integer,
        quaternion_slab_checks=slabs, exact_thresholds=thresholds,
        tensor_and_Doob_cases=tensors,
        actual_Wilson_projective_diameter='analytical lower bound beta V-2log8 in neutral sector for beta>=20',
        flat_joint_sequence='analytical, beta=4N^4; not the physical cutoff trajectory',
        partition_functions_numerically_computed=False,
        actual_Wilson_transfer_spectrum_computed=False,
        weighted_physical_L2_contraction_proved=False,
        physical_mass_gap_proved=False, lean_formalized=False)
    output = ROOT/'tmp/ym-boundary-diameter-diagnostic.json'
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', exact_signed_translation_cases=len(integer),
        frustrated_slab_cases=len(slabs['frustrated_cases']), flat_toron_cases=len(slabs['flat_toron_cases']),
        diagonal_ball_cases=len(slabs['diagonal_ball_cases']), tensor_Doob_cases=len(tensors),
        maximum_slab_identity_error=max(r['slab_identity_error'] for r in slabs['frustrated_cases']),
        maximum_flat_energy_error=max(r['attainable_energy_error'] for r in slabs['flat_toron_cases']),
        physical_mass_gap_proved=False)), flush=True)


if __name__ == '__main__':
    main()
