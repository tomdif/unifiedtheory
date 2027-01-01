#!/usr/bin/env python3
"""Small exact-rational tests of spectral-buffer reconstruction.

The four-state model is an actual positive Markov observer, not Wilson.
The observation lower bound in the Wilson application remains unproved.
"""
from pathlib import Path
import json
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
R = sp.Rational
I = sp.eye(4)
o = sp.Matrix([1, 1, 1, 1])/2
u = sp.Matrix([1, 1, -1, -1])/2
v = sp.Matrix([1, -1, 1, -1])/2
w = sp.Matrix([1, -1, -1, 1])/2
po, pu, pv, pw = [x*x.T for x in (o, u, v, w)]
pa = (u+v)*(u+v).T/2
pb = (u-v)*(u-v).T/2
r = R(1, 16)
c = r*r/2
P = po+pu/2+(pv+pw)/4
E = po+pu


def scalar(x):
    return sp.cancel(x[0])


def norm2(x):
    return scalar(x.T*x)


def observer(z):
    j = po+r*pa+z*pb+r*pw
    m = P.inv()*j
    d = j.T*j
    ones = sp.ones(4, 1)
    assert j == j.T and P == P.T
    assert all(x > 0 for x in j) and all(x > 0 for x in m)
    assert j*ones == ones and m*ones == ones
    assert j.T*ones == ones and m.T*ones == ones
    assert P*m == j and j*o == o and j.T*o == o
    assert d == po+r*r*pa+z*z*pb+r*r*pw
    assert E*d*E == po+(r*r+z*z)*pu/2
    assert (r*r+z*z)/2 >= c
    assert all(x >= R(1, 16) for x in m)
    assert all(x >= (1-3*r*r)/4 for x in d)
    return j, m, d


def fixed_window_cases():
    rows = []
    alpha = R(1, 4096)
    for z in (r, r/4, R(0)):
        j, m, d = observer(z)
        y = j.T*u
        actual = 1-scalar(y.T*(d+alpha*I).inv()*y)
        formula = alpha/(2*(r*r+alpha))+alpha/(2*(z*z+alpha))
        assert sp.cancel(actual-formula) == 0
        assert d*o == o and actual >= 0
        if z == 0:
            assert actual > R(1, 2)
            assert j.rank() == 3
        else:
            assert j.rank() == 4
        rows.append(dict(kind='actual_positive_markov_observer_fixed_window_counterexample',
                         r=str(r), z=str(z), alpha=str(alpha),
                         physical_heat_eigenvalues=['1', '1/2', '1/4', '1/4'],
                         actual_future_observation_channel_positive=True,
                         minimum_M_entry=str(min(m)),
                         uniform_Doeblin_lower=str(1-3*r*r),
                         uniform_centered_Gram_norm_upper=str(r*r),
                         uniform_compressed_low_band_lower=str(c),
                         exact_regularized_error=str(actual),
                         all_nonzero_observation_modes_retained_for_positive_z=bool(z > 0),
                         vacuum_preserved=True, Wilson_counterexample=False))
    return rows


def trial(z, shift, alpha):
    j, _, d = observer(z)
    ce = (r*r+z*z)/2
    inverse_on_band = po+pu/ce
    y = P**(-shift)*u
    g = j.T*E*inverse_on_band*y
    reconstructed = P**shift*j*g
    assert E*reconstructed == u
    assert norm2(g) == 4**shift/ce
    error = norm2(u-reconstructed)
    objective = error+alpha*norm2(g)
    upper_error = R(1, 1)/(c*2**shift)
    upper_probe = 4**shift/c
    upper_objective = upper_error+alpha*upper_probe
    assert error <= upper_error and norm2(g) <= upper_probe
    assert objective <= upper_objective
    # Actual regularized optimum for the shifted observer is no larger.
    js = P**shift*j
    ys = js.T*u
    optimal = 1-scalar(ys.T*(js.T*js+alpha*I).inv()*ys)
    assert 0 <= optimal <= objective
    return dict(z=str(z), shift=shift, alpha=str(alpha),
                exact_low_band_error_zero=True,
                exact_probe_norm_squared=str(norm2(g)),
                exact_offband_error_squared=str(error),
                exact_trial_objective=str(objective),
                exact_shifted_regularized_optimum=str(optimal),
                proved_objective_upper=str(upper_objective))


def shifted_cases():
    rows = []
    # Lambda0=log2, Lambda1=(3/2)log2; Delta=(1/2)log2.
    for shift in (0, 1, 12):
        alpha = R(1, 2**(3*shift))
        tests = [trial(z, shift, alpha) for z in (r/4, R(0))]
        for item in tests:
            assert R(item['exact_trial_objective']) <= 2/(c*2**shift)
            if shift == 12: assert R(item['proved_objective_upper']) < 1
        rows.append(dict(kind='exact_shifted_window_spectral_buffer_trial',
                         Lambda0='log2', Lambda1='(3/2)log2',
                         exponent='1/3', physical_shift=shift,
                         nested_observers=tests,
                         proved_upper_below_unit_source_norm=(shift == 12),
                         uniform_in_z_including_rank_deficient_limit=True,
                         shifted_window_not_fixed_window=True))
    return rows


def rounding_case():
    tests = []
    for k in (0, 1, 12):
        alpha = R(1, 2**(3*k+1))
        shift = k+1
        # s*=k+1/3; allowed physical spacing is one, so round UP.
        upper = (R(1, 2**shift)+alpha*4**shift)/c
        assert upper**3 <= (5/c)**3*alpha
        if k == 12: assert upper < 1
        item = trial(R(0), shift, alpha)
        assert R(item['exact_trial_objective'])**3 <= (5/c)**3*alpha
        tests.append(dict(alpha=str(alpha), unrounded_shift=str(R(3*k+1, 3)),
                          actual_aligned_shift=shift,
                          exact_variational_upper=str(upper),
                          cubed_rounding_rate_inequality=True))
    return [dict(kind='exact_physical_clock_rounding_and_rate',
                 aligned_spacing=1, exponent='1/3',
                 rounding_factor='exp(2a Lambda0)=4',
                 headline_constant='(1+4)/c', nested_checks=tests)]


def run():
    assert po+pu+pv+pw == I
    assert all(x > 0 for x in P)
    # H/log2=2(I-po)-pu is an exact continuous-time Markov generator.
    generator = 2*(I-po)-pu
    assert generator*sp.ones(4, 1) == sp.zeros(4, 1)
    assert all(generator[i, j] <= 0 for i in range(4) for j in range(4) if i != j)
    rows = fixed_window_cases()+shifted_cases()+rounding_case()
    return dict(status='PASS', high_level_cases=len(rows), cases=rows,
                all_algebra_rational=True,
                actual_positive_finite_Markov_observer=True,
                spectral_buffer_Wilson_lower_bound_verified=False,
                fixed_finite_window_infinite_band_observability_claimed=False,
                continuum_mass_gap_proved=False)


if __name__ == '__main__':
    result = run()
    out = ROOT/'tmp/ym-spectral-buffer-observation-transfer-diagnostic.json'
    out.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], high_level_cases=result['high_level_cases'],
                         output=str(out)), indent=2))
