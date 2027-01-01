#!/usr/bin/env python3
"""Finite checks for the regular-activity Hessian estimate.

The proof is in external/yang_mills/README.md. These checks verify torus
shell counting, the rational constant, and finite kernel sums. They do not
sample the Selected measure or establish a Poincare or physical heat gap.
"""
import hashlib
import itertools
import json
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT / 'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def shells(side):
    """Exact max-distance shells on the four-dimensional periodic lattice."""
    return [1] + [min(side, 2*r+1)**4 - min(side, 2*r-1)**4
                  for r in range(1, side//2+1)]


def kernel(side, power, rate):
    return math.fsum(count * math.exp(-rate*r) / (1+r)**(2*power)
                     for r, count in enumerate(shells(side)))


def axial_checks():
    """Check the signed discrete homotopy, including negative coordinates."""
    rows = []
    for radius in [1, 2, 3]:
        for seed in [0, 1]:
            rng = np.random.default_rng(2026111400+10*radius+seed)
            field, potentials, curls = {}, {}, {}

            def shifted(x, axis, amount=1):
                y = list(x)
                y[axis] += amount
                return tuple(y)

            def link(x, axis):
                key = (tuple(x), axis)
                if key not in field:
                    field[key] = rng.normal(size=3)
                return field[key]

            def segment(n):
                return [(j, 1) for j in range(n)] if n >= 0 else [(j, -1) for j in range(n, 0)]

            def potential(x):
                if x not in potentials:
                    value = np.zeros(3)
                    for axis in range(4):
                        for j, sign in segment(x[axis]):
                            point = x[:axis]+(j,)+(0,)*(3-axis)
                            value += sign*link(point, axis)
                    potentials[x] = value
                return potentials[x]

            def curl(x, mu, nu):
                key = (x, mu, nu)
                if key not in curls:
                    curls[key] = (link(x, mu)+link(shifted(x, mu), nu)
                                  -link(shifted(x, nu), mu)-link(x, nu))
                return curls[key]

            error, weighted_max, links_checked = 0., 0., 0
            for x in itertools.product(range(-radius, radius+1), repeat=4):
                r = max(abs(v) for v in x)
                for mu in range(4):
                    if x[mu] == radius:
                        continue
                    y = shifted(x, mu)
                    residual = link(x, mu)+potential(x)-potential(y)
                    formula = np.zeros(3)
                    area = 0
                    for nu in range(mu+1, 4):
                        for j, sign in segment(x[nu]):
                            base = x[:nu]+(j,)+(0,)*(3-nu)
                            formula -= sign*curl(base, mu, nu)
                            area += 1
                    assert area <= 3*r
                    error = max(error, float(np.linalg.norm(residual-formula)))
                    weighted_max = max(weighted_max, float(np.linalg.norm(residual))/(1+r)**2)
                    links_checked += 1
            max_curl = max(float(np.linalg.norm(v)) for v in curls.values())
            assert error < 1e-12
            assert weighted_max <= .75*max_curl+1e-12
            rows.append(dict(radius=radius, seed=seed, nonwrapping_embedding_side=10*radius+1,
                             internal_links_checked=links_checked, homotopy_error=error,
                             weighted_axial_max=weighted_max, local_curl_max=max_curl,
                             weighted_factor_cap=.75))
    return rows


def hodge_checks():
    rows = []
    rng = np.random.default_rng(2026111439)
    for side in [3, 4, 5, 8]:
        field = rng.normal(size=(side,)*4+(4, 3))
        modes = np.fft.fftn(field, axes=(0, 1, 2, 3), norm='ortho')
        k = np.stack(np.meshgrid(*([np.arange(side)]*4), indexing='ij'), axis=-1)
        z = np.expm1(2j*np.pi*k/side)
        laplacian = np.sum(abs(z)**2, axis=-1)
        scalar = np.sum(z.conj()[..., :, None]*modes, axis=-2)
        scalar = np.divide(scalar, laplacian[..., None], out=np.zeros_like(scalar),
                           where=laplacian[..., None] > 0)
        gradient = z[..., :, None]*scalar[..., None, :]
        harmonic = np.zeros_like(modes)
        harmonic[(0,)*4] = modes[(0,)*4]
        transverse = modes-gradient-harmonic
        curl_norm_sq, curl_error = 0., 0.
        for mu in range(4):
            for nu in range(mu+1, 4):
                direct = z[..., mu, None]*modes[..., nu, :]-z[..., nu, None]*modes[..., mu, :]
                reduced = (z[..., mu, None]*transverse[..., nu, :]
                           -z[..., nu, None]*transverse[..., mu, :])
                curl_error = max(curl_error, float(abs(direct-reduced).max()))
                curl_norm_sq += float(np.sum(abs(direct)**2))
        transverse_norm_sq = float(np.sum(abs(transverse)**2))
        weighted = float(np.sum(laplacian[..., None, None]*abs(transverse)**2))
        identity_error = abs(weighted-curl_norm_sq)/max(1., curl_norm_sq)
        assert identity_error < 1e-13 and curl_error < 1e-13
        assert transverse_norm_sq <= side**2/16*curl_norm_sq+1e-12
        assert float(laplacian[laplacian > 0].min()) >= 16/side**2-1e-14
        rows.append(dict(side=side, curl_hodge_identity_relative_error=identity_error,
                         curl_after_gauge_removal_error=curl_error,
                         transverse_norm_squared=transverse_norm_sq,
                         curl_norm_squared=curl_norm_sq,
                         harmonic_norm_squared=float(np.sum(abs(harmonic)**2)),
                         harmonic_sector_retained=True))
    return rows


def main():
    shell_rows = []
    for side in [1, 2, 3, 4, 5, 6, 7, 8]:
        brute = Counter(max(min(x, side-x) for x in point)
                        for point in itertools.product(range(side), repeat=4))
        exact = shells(side)
        assert sum(exact) == side**4
        assert exact == [brute[r] for r in range(side//2+1)]
        assert all(count <= 64*r**3+16*r for r, count in enumerate(exact) if r)
        shell_rows.append(dict(side=side, shell_counts=exact,
                               enumerated_sites=side**4, exact_match=True))

    # For r >= 1, 64r^3+16r <= 64(r+1)^3. The tail from r=5
    # is at most 64 integral_5^infinity x^-3 dx = 32/25.
    partial = 1 + sum(Fraction(64*r**3+16*r, (r+1)**6)
                      for r in range(1, 5))
    rational_cap = partial + Fraction(32, 25)
    assert rational_cap < 5
    rational = dict(first_four_shells_plus_origin=str(partial),
                    tail_upper_bound='32/25', certified_upper_bound=str(rational_cap),
                    decimal_upper_bound=float(rational_cap), strictly_below_five=True)

    kernel_rows = []
    for side in [4, 5, 16, 63, 256, 1024]:
        for power in [2, 3]:
            for cover_size, support_price in [(1, .1), (4, 1.), (16, .2), (64, 2.)]:
                rate = support_price/(2*cover_size+1)
                value = kernel(side, power, rate)
                # -log(1-exp(-a)) <= log(1+1/a).
                series_cap = 1 - 80*math.log(-math.expm1(-rate))
                elementary_cap = 1 + 80*math.log1p(1/rate)
                cap = min(series_cap, float(rational_cap)) if power >= 3 else series_cap
                assert value <= cap + 1e-12
                assert series_cap <= elementary_cap + 1e-12
                kernel_rows.append(dict(side=side, power=power, B=cover_size,
                                        support_exponent=support_price, rate=rate,
                                        finite_torus_kernel=value,
                                        volume_uniform_cap=cap,
                                        elementary_cap=elementary_cap))

    # The unpriced power-two kernel is not uniformly summable. These
    # finite comparisons are illustrative; the logarithmic divergence
    # follows analytically from (64r^3+16r)/(1+r)^4 ~ 64/r.
    unpriced = [dict(side=n, power_two_kernel=kernel(n, 2, 0.),
                    power_three_kernel=kernel(n, 3, 0.))
                for n in [4, 16, 64, 256, 1024, 4096]]
    assert all(a['power_two_kernel'] < b['power_two_kernel']
               for a, b in zip(unpriced, unpriced[1:]))
    assert all(row['power_three_kernel'] < 5 for row in unpriced)

    # A small absolute Hessian error does not dominate the soft transverse
    # eigenvalue of the flat curl energy, 4 beta sin(pi/N)^2.
    soft_rows = []
    beta, error = 100., .01
    for side in [16, 64, 256, 1024]:
        soft = 4*beta*math.sin(math.pi/side)**2
        soft_rows.append(dict(side=side, beta=beta, absolute_hessian_error=error,
                              flat_transverse_eigenvalue=soft,
                              error_to_soft_mode_ratio=error/soft))
    assert soft_rows[-1]['error_to_soft_mode_ratio'] > 1

    axial = axial_checks()
    hodge = hodge_checks()

    upstream = ['YM/Lattice/Site.lean', 'YM/Lattice/Support.lean', 'YM/Lattice/Path.lean',
                'YM/RG/Masks.lean', 'YM/RG/Activities.lean', 'YM/RG/ActivityBounds.lean',
                'YM/RG/History.lean']
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    record = dict(
        status='regular_activity_hessian_constant_checks_passed',
        torus_shell_checks=shell_rows, power_three_rational_certificate=rational,
        priced_kernel_checks=kernel_rows, unpriced_kernel_comparisons=unpriced,
        flat_soft_mode_comparisons=soft_rows,
        axial_homotopy_checks=axial, flat_hodge_checks=hodge,
        source_sha256={'scripts/probe_yang_mills_regular_hessian.py': sha(Path(__file__))},
        upstream_source_sha256={p: sha(PIN/p) for p in upstream},
        regular_activity_hessian_bound_from_existing_EBound_analytic=True,
        bound_is_uniform_in_volume_at_each_level=True,
        support_price_covers_the_borderline_power_two=True,
        selected_calendar_regular_hessian_cap_tends_to_zero_analytic=True,
        flat_regular_hessian_curl_bound_with_harmonic_remainder_analytic=True,
        flat_curl_coefficient_tends_to_zero_along_selected_calendar_analytic=True,
        flat_relative_bound_extended_to_nonflat_fields=False,
        scope='Regular additive term on open chambers where flags are constant.',
        full_density_hessian_bound_proved=False,
        flag_boundary_terms_controlled=False,
        forced_gas_derivative_bound_proved=False,
        uniform_selected_restricted_poincare_proved=False,
        uniform_selected_pair_covariance_proved=False,
        common_physical_heat_gap_proved=False,
        new_statements_lean_verified=False, mass_gap_proved=False)
    (ROOT/'data/yang_mills_regular_hessian_diagnostic.json').write_text(
        json.dumps(record, indent=2)+'\n')
    print(json.dumps(dict(status=record['status'], shell_cases=len(shell_rows),
                          priced_kernel_cases=len(kernel_rows),
                          unpriced_comparisons=len(unpriced),
                          soft_mode_comparisons=len(soft_rows),
                          axial_homotopy_cases=len(axial), flat_hodge_cases=len(hodge),
                          certified_power_three_cap=float(rational_cap),
                          mass_gap_proved=False)))


if __name__ == '__main__':
    main()
