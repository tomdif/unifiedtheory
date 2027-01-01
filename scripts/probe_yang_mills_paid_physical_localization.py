#!/usr/bin/env python3
"""Explicit localization gate and pinned original producer-interface checks.

Source/data-flow checks are not a Lean replay. Scalar diagnostics do not
establish RG-fiber coercivity or a Yang--Mills mass gap.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import mpmath as mp

mp.mp.dps = 85
ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT/'tmp/ym-20261028-upstream'
PREFIX = 'submissions/openai-20261028/submission/YM/'
REV = '55ba9fc36293b3f4d52c6b1f813169a0be76ee98'


def fmt(x):
    return mp.nstr(x, 24)


def gate_case(j, L, p, branch_radius=None):
    L = mp.mpf(L)
    R0 = (j+4)*L
    b_links = 3*(2*R0+3)**3
    time_steps = 2*R0+2
    C = time_steps*(16*mp.pi**2+2)*b_links
    eta = mp.mpf(j)**-2
    A = mp.mpf(3)**(p+1)*C*L/eta
    x_gate = 1+2*p+mp.sqrt(mp.log1p(A))
    R = (j+3)*L
    frame_sites = (2*R+1)**4
    # Original positive branch cutoffs are illustrative finite inputs;
    # no claim is made that these are the selected construction values.
    if branch_radius is None:
        branch_radius = min(mp.mpf('.01')/(96*R*R0),
            mp.sqrt(2*mp.mpf('.005'))/(6*R0*(32*frame_sites*R+L)))
    log_plus = max(mp.mpf(0), -mp.log(branch_radius))
    y_gate = max(mp.mpf(8), mp.log(4*(1+log_plus)))
    entrance = max(x_gate, y_gate)
    max_log_margin = mp.ninf
    for extra in (mp.mpf(0), mp.mpf('.2'), mp.mpf(3), mp.mpf(25)):
        x = entrance+extra
        # Evaluate the entire huge gate in x=log(log(hatbeta)) coordinates.
        log_ratio = mp.log(A)+2*p*x-2*x*x
        assert log_ratio <= 0
        max_log_margin = max(max_log_margin, log_ratio)
        assert mp.exp(x) >= 4*x*x
        log_theta = x*x-mp.exp(x)/2
        assert log_theta <= -1-log_plus
        assert log_theta < mp.log(branch_radius)
        # Cover ceil bound uses t=log(hatbeta)>=1. A continuous upper
        # bound avoids constructing a physically unnecessary huge beta.
        t = mp.exp(x)
        assert 2+t*t <= 3*t*t
    s = mp.sin(mp.pi/(2*L))
    dL = -mp.expm1(-2*mp.asinh(s))
    assert 1/L <= s <= mp.mpf('.5')
    assert dL >= 1/L
    actual_log_error = mp.log(3*C)+p*mp.log(2+mp.exp(2*entrance))-2*entrance**2
    assert actual_log_error-mp.log(dL) <= mp.log(eta)
    return dict(kind='complete_local_history_monitor_and_branch_gate',
                stage=j, L=fmt(L), cover_power=p, original_collar_link_bound=fmt(b_links),
                original_time_steps=fmt(time_steps), eta=fmt(eta),
                log_log_hatbeta_entrance=fmt(entrance),
                branch_radius=fmt(branch_radius),
                maximum_log_relative_margin=fmt(max_log_margin),
                reference_Nyquist_deficit=fmt(dL),
                log_error_over_reference=fmt(actual_log_error-mp.log(dL)),
                actual_calendar_realization_simulated=False)


def nyquist_case(L):
    s = mp.sin(mp.pi/(2*L))
    f = 2*mp.asinh(s)
    d = -mp.expm1(-f)
    exact = 2*s*(mp.sqrt(1+s*s)-s)
    assert abs(d-exact) < mp.mpf('1e-75')
    assert d >= 1/mp.mpf(L)
    return dict(kind='original_quadratic_Nyquist_margin', L=L,
                heat_deficit=fmt(d), L_times_deficit=fmt(L*d))


def source_interface_case():
    requested = [
        'Price/Intent.lean', 'Price/Waits.lean', 'RG/History.lean',
        'Integration/NativePostLengthPayment.lean',
        'Integration/NativeDiagonalClockRequest.lean',
        'Integration/NativePreselectedPostnumericPeriodClock.lean',
        'Integration/NativePreselectedPostnumericPeriodRun.lean']
    sources, hashes = {}, {}
    for relative in requested:
        path = PREFIX+relative
        raw = (UPSTREAM/path).read_bytes()
        committed = subprocess.run(['git', 'show', REV+':'+path], cwd=UPSTREAM,
                                   check=True, stdout=subprocess.PIPE).stdout
        assert raw == committed, relative
        sources[relative] = raw.decode()
        hashes[relative] = hashlib.sha256(raw).hexdigest()
    pay = sources['Integration/NativePostLengthPayment.lean']
    assert 'max (V.betaEntry j) (F j)' in pay
    assert '(hD.beta (A.clock.J (m + 1))).trans (hA.pays m)' in pay
    clock = sources['Integration/NativePreselectedPostnumericPeriodClock.lean']
    lengths = clock.index('obtain ⟨⟨P⟩, H⟩')
    post = clock.index('postnumeric s T chosen (fun i => (P.L i).val)', lengths)
    purchase = clock.index('NativePostLengthPayment.eventuallyPaid', post)
    bar = clock.index('Bar.exists_above', purchase)
    realization = clock.index('Wait.engine', bar)
    actual_lengths = clock.index('have hLengths', realization)
    assert lengths < post < purchase < bar < realization < actual_lengths
    run = sources['Integration/NativePreselectedPostnumericPeriodRun.lean']
    selection = run.index('allFactorWithTreasuryPeriod_preselected_quote_orders_postnumeric_of_prediction',
                          run.index(':= by'))
    engage = run.index('engageWithCustodyFactor', selection)
    rewrite = run.index('rw [← hW]', engage)
    selected = run.index('have hSelected', rewrite)
    for token in ('Funded Δ R T', 'Nonempty (Pillars R T)', 'ReadoutPurchase R.b',
                  'CommonPeriodPurchase.Funded', 'CalendarTreasuryPurchase.TreasuryFunded'):
        assert token in run
    hist = sources['RG/History.lean']
    assert 'A.levels.clock.hatBeta m / 2' in hist
    return dict(kind='pinned_original_full_Run_producer_source_audit',
                revision=REV, committed_source_bytes_match=True,
                actual_lengths_before_request_before_bar_before_realization=True,
                original_Run_identity_rewrite_retains_paid_receipt=True,
                original_Funded_Pillars_readout_treasury_period_outputs_retained=True,
                source_sha256=hashes, compiled_Lean_replay=False)


def old_bill_case():
    old = {(n, j): (-1)**(n+j)*(3*n+7*j-4) for n in range(4) for j in range(4, 10)}
    gates = {j: 100+j*j for j in range(4, 10)}
    new = {(n, j): max(abs(v), gates[j]) if n == 0 else v
           for (n, j), v in old.items()}
    for (n, j), value in old.items():
        assert abs(value) <= abs(new[n, j])
        if n == 0:
            assert value <= new[n, j] and gates[j] <= new[n, j]
        else:
            assert new[n, j] == value
    return dict(kind='exact_old_signed_bill_preservation', entries=len(old),
                all_stage_old_key_zero_and_new_gate_preserved=True,
                all_old_diagonal_demands_dominated=True)


def omitted_volume_guard():
    # This tests the failed unpriced sum, not any Yang--Mills spectrum.
    c = mp.mpf(11)/(3*mp.pi**2)
    samples = []
    for b in (100, 1000, 10000):
        log_local_cost = -2*mp.log(mp.log(b))**2
        log_all_fine_site_bound = 3*b/c+log_local_cost
        assert log_all_fine_site_bound > b
        samples.append(dict(hatbeta=b, log_local_factor=fmt(log_local_cost),
                            log_naive_fixed_physical_volume_sum=fmt(log_all_fine_site_bound)))
    return dict(kind='explicit_unpaid_global_multiplicity_guard', samples=samples,
                physical_mass_gap_counterexample=False,
                fixed_stage_gate_inferred_to_pay_all_volume_sum=False)


def run():
    cases = [source_interface_case(), old_bill_case()]
    cases += [gate_case(*x) for x in [(4, 3, 0), (8, 101, 0), (32, 1000000001, 0),
                                     (8, 101, 6), (32, 10001, 18)]]
    cases += [gate_case(4, 3, 0, mp.exp(-mp.mpf(10)**9))]
    cases += [nyquist_case(L) for L in (3, 5, 101, 10**12+1)]
    cases += [omitted_volume_guard()]
    return dict(status='PASS', high_level_checks=len(cases), cases=cases,
                funded_new_Run_gate_source_interface_verified=True,
                preexisting_selected_Run_modified=False,
                two_Run_continuum_limits_identified=False,
                full_imported_construction_reverified=False,
                actual_collective_RG_fast_coercivity_proved=False,
                continuum_mass_gap_proved=False)


if __name__ == '__main__':
    result = run()
    path = ROOT/'tmp/ym-paid-physical-localization-diagnostic.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status=result['status'], high_level_checks=result['high_level_checks'],
                         diagnostic=str(path)), indent=2))
