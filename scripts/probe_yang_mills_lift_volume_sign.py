#!/usr/bin/env python3
"""Check the analytic positive sign of the commuting-path volume coefficient.

The proof uses midpoint reality, signed alias monodromy and Parseval, not
numerical quadrature. These floating-point checks test its identities.
The actual flux escape, source density and mass gap remain uncontrolled.
"""
import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

from probe_yang_mills_lift_volume import jets, kernel

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def midpoint(k, length, depth):
    """Use unwrapped aliases: wrapping loses the signed boundary condition."""
    k = np.atleast_2d(k)
    aliases = np.array(list(itertools.product(range(length), repeat=4)))
    q = (k[:, None, :]+2*np.pi*aliases)/length
    b, bp, _ = jets(q.reshape(-1, 4), length, depth)
    x, xp = [v.reshape(len(k), len(aliases), 4, 4).transpose(0, 2, 1, 3)
             .reshape(len(k), 4, -1)/length**2 for v in (b, bp)]
    e = np.tile([1., 0., 0., 0.], len(aliases))
    row = np.exp(-.5j*k)
    col = np.exp(.5j*q).reshape(len(k), -1)
    z = row[:, :, None]*x*col[:, None, :]
    dz = xp+.5j*x*e
    dz[:, 0, :] -= .5j*length*x[:, 0, :]
    zp = row[:, :, None]*dz*col[:, None, :]
    reality = max(float(abs(z.imag).max()), float(abs(zp.imag).max()))
    assert reality < 2e-10
    z, zp = z.real, zp.real
    u, s, vh = np.linalg.svd(z, full_matrices=False)
    white = (u.transpose(0, 2, 1)@zp)/s[:, :, None]
    f = white-(white@vh.transpose(0, 2, 1))@vh
    ec = vh*e
    c = ec-(ec@vh.transpose(0, 2, 1))@vh
    value = 8*np.sum(f*f, axis=(1, 2))-2*np.sum(c*c, axis=(1, 2))
    return dict(q=q, z=z, zp=zp, rows=vh, f=f, c=c, e=e,
                value=value, reality_error=reality)


def projector(data):
    q, f = data['rows'], data['f']
    p = q.transpose(0, 2, 1)@q
    dp = q.transpose(0, 2, 1)@f+f.transpose(0, 2, 1)@q
    return p, dp


def alias_boundary(length):
    labels = list(itertools.product(range(length), repeat=4))
    lookup = {a: i for i, a in enumerate(labels)}
    mapping, signs = [], []
    for a in labels:
        b = ((a[0]+1) % length, *a[1:])
        for direction in range(4):
            mapping.append(4*lookup[b]+direction)
            signs.append(-1 if a[0] == length-1 and direction == 0 else 1)
    return np.array(mapping), np.array(signs)


def midpoint_checks():
    rows = []
    modes = np.array([[0., 0., 0., 0.], [.3, .5, -.7, .9],
                      [np.pi]*4, [-1.7, .2, 2.1, -.6]])
    for length, depth in [(3, 4), (3, 8), (5, 4)]:
        d = midpoint(modes, length, depth)
        original = kernel(modes, length, depth, True)['remainder']
        error = float(np.max(abs(d['value']-original)/(1+abs(original))))
        assert error < 2e-9
        for i, mode in enumerate(modes):
            rows.append(dict(block_length=length, rolls=depth,
                             mode=mode.tolist(), midpoint_reality_error=d['reality_error'],
                             volume_identity_relative_error=error,
                             remainder=float(d['value'][i])))
    return rows


def boundary_checks():
    rows = []
    for length, depth in [(3, 4), (3, 8)]:
        mapping, signs = alias_boundary(length)
        index = np.arange(len(mapping))
        accumulated = np.ones(len(mapping), dtype=int)
        for _ in range(length):
            accumulated *= signs[index]
            index = mapping[index]
        e = np.tile([1, 0, 0, 0], length**4)
        assert np.array_equal(index, np.arange(len(mapping)))
        assert np.array_equal(accumulated, 1-2*e)
        for mode in [np.array([.3, .5, -.7, .9]), np.zeros(4)]:
            d = midpoint(mode, length, depth)
            shifted = midpoint(mode+np.array([2*np.pi, 0., 0., 0.]), length, depth)
            p, dp = projector(d)
            ps, dps = projector(shifted)
            expected = p[:, mapping][:, :, mapping]*signs[None, :, None]*signs[None, None, :]
            expected_dp = dp[:, mapping][:, :, mapping]*signs[None, :, None]*signs[None, None, :]
            errors = [float(abs(ps-expected).max()), float(abs(dps-expected_dp).max())]
            assert max(errors) < 2e-9
            commutator = (e[:, None]-e[None, :])*p
            from_projector = 4*np.sum(dp*dp)-np.sum(commutator*commutator)
            identity_error = float(abs(from_projector-d['value'][0]))
            assert identity_error < 2e-9
            rows.append(dict(block_length=length, rolls=depth, mode=mode.tolist(),
                             projector_boundary_error=errors[0], derivative_boundary_error=errors[1],
                             projector_volume_identity_error=identity_error,
                             signed_cycle_power_identity_exact=True))
    return rows


def strictness_checks():
    rows = []
    for length, depth in [(3, 4), (3, 8), (5, 4), (5, 8), (7, 4)]:
        d = midpoint(np.zeros(4), length, depth)
        q, f = d['rows'][0], d['f'][0]
        # Only needed entries, avoiding an O(L^8) full projector array.
        for a in range(1, length):
            at = 4*a*length**3
            actual = float(q[:, 0]@f[:, at]+f[:, 0]@q[:, at])
            exact = 1/(2*np.sin(np.pi*a/length))
            assert abs(actual-exact) < 2e-9
            rows.append(dict(block_length=length, rolls=depth, axis_alias=a,
                             same_direction_projector_derivative=actual,
                             exact_formula_value=float(exact), error=abs(actual-exact)))
    return rows


def eigenbasis(length):
    """Columns diagonalize the signed alias cycle; E stays diagonal."""
    count = 4*length**4
    v = np.zeros((count, count), complex)
    labels = list(itertools.product(range(length), repeat=4))
    for column, (r, a1, a2, a3) in enumerate(labels):
        for direction in range(4):
            theta = (2*np.pi*r+np.pi*(direction == 0))/length
            for a0 in range(length):
                row = 4*(((a0*length+a1)*length+a2)*length+a3)+direction
                v[row, 4*column+direction] = np.exp(-1j*theta*a0)/np.sqrt(length)
    twice_r = np.repeat(2*np.array(labels)[:, 0], 4)+np.tile([1, 0, 0, 0], length**4)
    return v, twice_r


def parseval_checks():
    rows = []
    length = 3
    v, twice_r = eigenbasis(length)
    e = np.tile([1, 0, 0, 0], length**4)
    mapping, signs = alias_boundary(length)
    tv = np.empty_like(v)
    tv[mapping] = signs[:, None]*v
    eigen_error = float(abs(tv-v*np.exp(1j*np.pi*twice_r/length)).max())
    assert eigen_error < 2e-14
    # This checks the integer-weight identity; the all-integer proof is in README.
    for depth, transverse in [(4, [0., 0., 0.]), (4, [.5, -.7, .9]), (8, [.5, -.7, .9])]:
        estimates = []
        for count in [64, 128]:
            k0 = 2*np.pi*np.arange(count)/count
            modes = np.column_stack([k0, np.tile(transverse, (count, 1))])
            d = midpoint(modes, length, depth)
            q = d['rows']@v
            spectral = 0.
            diagonal_part = 0.
            frequencies = np.rint(np.fft.fftfreq(count)*count).astype(int)
            for start in range(0, len(e), 12):
                stop = min(start+12, len(e))
                p = q[:, :, start:stop].conj().transpose(0, 2, 1)@q
                difference = twice_r[None, :]-twice_r[start:stop, None]
                untwisted = p*np.exp(-1j*k0[:, None, None]*difference/(2*length))
                coefficients = np.fft.fft(untwisted, axis=0)/count
                twice_frequency = 2*length*frequencies[:, None, None]+difference
                de = e[start:stop, None]-e[None, :]
                weight = twice_frequency**2-de**2
                assert np.min(weight) >= 0
                spectral += float(np.sum(weight*abs(coefficients)**2))
                diagonal_part += float(np.sum(weight*abs(coefficients)**2*(de == 0)))
            direct = float(np.mean(d['value']))
            estimates.append(dict(points=count, direct_integral_estimate=direct,
                                  nonnegative_fourier_sum=spectral,
                                  same_direction_fourier_contribution=diagonal_part,
                                  absolute_parseval_error=abs(direct-spectral)))
        assert estimates[-1]['absolute_parseval_error'] < 3e-5*(1+abs(estimates[-1]['direct_integral_estimate']))
        rows.append(dict(block_length=length, rolls=depth, transverse_mode=transverse,
                         alias_eigenbasis_error=eigen_error, refinements=estimates,
                         numerical_quadrature_not_the_proof=True))
    return rows


def main():
    groups = dict(midpoint_reality=midpoint_checks(), signed_boundary=boundary_checks(),
                  strictness_witness=strictness_checks(), twisted_parseval=parseval_checks())
    local = ['scripts/probe_yang_mills_lift_volume_sign.py',
             'scripts/probe_yang_mills_lift_volume.py',
             'scripts/probe_yang_mills_lift_gauge_response.py',
             'scripts/probe_yang_mills_exact_predictor_lift.py',
             'scripts/probe_yang_mills_predictor_branch.py',
             'scripts/probe_yang_mills_linearized_blocking.py',
             'scripts/probe_yang_mills_quadratic_symbol.py']
    upstream = ['YM/RG/Patch.lean', 'YM/RG/Block.lean', 'YM/Branch/Transport.lean',
                'YM/Branch/Predict.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(status='commuting_lift_volume_sign_diagnostics_passed', **groups,
                  source_sha256={p: sha(ROOT/p) for p in local},
                  upstream_source_sha256={p: sha(PIN/p) for p in upstream},
                  midpoint_projector_identity_analytic=True,
                  twisted_fourier_nonnegativity_analytic=True,
                  positive_large_volume_coefficient_analytic=True,
                  numerical_integration_used_as_proof=False,
                  quantitative_calendar_uniform_lower_bound_proved=False,
                  actual_flux_escape_jacobian_controlled=False,
                  actual_source_density_controlled=False, selected_history_constructed=False,
                  new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_lift_volume_sign_diagnostic.json').write_text(json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], cases={k: len(v) for k, v in groups.items()},
                         positive_coefficient_analytic=True, mass_gap_proved=False)))


if __name__ == '__main__':
    main()
