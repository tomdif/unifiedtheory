#!/usr/bin/env python3
"""Paid original-law collar tails and exact support bookkeeping."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import subprocess
import mpmath as mp
from probe_yang_mills_paid_physical_localization import source_interface_case

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = ROOT/'tmp/ym-20261028-upstream'
PREFIX = 'submissions/openai-20261028/submission/YM/'
REV = '55ba9fc36293b3f4d52c6b1f813169a0be76ee98'
mp.mp.dps = 85


def source_receipts():
    old = source_interface_case()
    extra = ['Lattice/Scale.lean', 'Cells/Packing.lean', 'Cells/Embedded.lean']
    text, hashes = {}, {}
    for f in extra:
        raw = (UPSTREAM/PREFIX/f).read_bytes()
        original = subprocess.run(['git', 'show', REV+':'+PREFIX+f], cwd=UPSTREAM,
                                  check=True, stdout=subprocess.PIPE).stdout
        assert raw == original
        text[f] = raw.decode()
        hashes[f] = hashlib.sha256(raw).hexdigest()
    assert 'block_large : ∀ m, 3 ≤ (block m).val' in text['Lattice/Scale.lean']
    assert 'theorem a_step' in text['Lattice/Scale.lean']
    assert 'def center' in text['Cells/Packing.lean']
    assert 'lemma root_fraction' in text['Cells/Packing.lean']
    assert 'theorem planted' in text['Cells/Embedded.lean']
    hist = (UPSTREAM/PREFIX/'RG/History.lean').read_text()
    assert 'stepSlow m : S.J (m+1) ≤ S.J m + 1' in hist
    assert 'sameFactor m : S.factor (S.J (m+1)) = S.schedule.block m' in hist
    return dict(kind='pinned_original_producer_and_support_receipts',
                previous_seven_source_hashes=old['source_sha256'], extra_source_hashes=hashes,
                all_ten_files_match_pinned_commit=True, Lean_replay=False)


def face_count(R):
    count = 0
    for root in product(range(-R-1, R+2), repeat=4):
        for mu, nu in combinations(range(4), 2):
            vertices = []
            for du, dv in product([0, 1], repeat=2):
                x = list(root)
                x[mu] += du
                x[nu] += dv
                vertices.append(x)
            if any(all(-R <= t <= R for t in x) for x in vertices):
                count += 1
                assert all(all(-R-2 <= t <= R+2 for t in x) for x in vertices)
    exact = 6*(2*R+2)**2*(2*R+1)**2
    upper = 6*(2*R+3)**4
    assert count == exact <= upper
    return dict(kind='all_four_dimensional_touching_faces', radius=R,
                exact_faces=count, conservative_faces=upper,
                all_six_orientations_and_crossing_faces=True)


def gate_case(j, L, degree):
    L = mp.mpf(L)
    Rplus = (j+6)*L
    faces = 6*(2*Rplus+3)**4
    c0 = mp.mpf(2)/3*mp.log(12)+8
    eta = mp.mpf(j)**-2
    C = 4*3**degree*faces*(1+mp.log(2)+c0)
    A = C/eta
    x0 = 1+2*degree+mp.sqrt(mp.log1p(A))
    worst = mp.ninf
    for extra in [0, mp.mpf('.1'), 2, 20]:
        x = x0+extra
        assert x >= 2*degree+1
        paid = mp.log(A)+(2*degree+1)*x-2*x*x
        assert paid <= 0
        # No huge beta is constructed. Cover ceil is bounded from above.
        logb = mp.exp(x)
        cover_upper = 2+mp.exp(2*x)
        assert cover_upper <= 3*mp.exp(2*x)
        for factor in [mp.mpf('.5'), mp.mpf(1), mp.mpf(2)]:
            log_probability_upper = (mp.log(2*faces)+degree*mp.log(cover_upper)
                +mp.log(logb+mp.log(factor)+c0)-mp.log(factor)-2*x*x)
            assert log_probability_upper <= mp.log(eta)
            worst = max(worst, log_probability_upper-mp.log(eta))
    return dict(kind='complete_collar_actual_shrinking_threshold_gate', stage=j,
                L=str(L), cover_degree=degree, target=mp.nstr(eta, 18),
                log_log_beta_gate=mp.nstr(x0, 24),
                worst_log_probability_over_target=mp.nstr(worst, 24),
                original_band_factors=['1/2', '1', '2'],
                actual_calendar_simulated=False)


def radius_case(kind):
    j0 = 4
    a = Fraction(1)
    rows = []
    prev = j0
    for N in range(1, 25):
        if kind == 0:
            j, L = j0+N, 3
        elif kind == 1:
            j = j0+N//3
            L = 2*j+1
        elif kind == 2:
            j = j0+int(N**.5)
            L = 3**j
        else:
            j = j0+(N+1).bit_length()-1
            L = 10**j+1
        assert prev <= j <= prev+1 and L >= 3 and L % 2 == 1
        old_a, a = a, a/L
        Rp = (j+6)*L
        rho = (Rp+2)*a
        bound = Fraction(j0+N+8, 3**(N-1))
        assert a*L == old_a and rho <= (j+8)*old_a <= bound
        center = Rp
        R0 = (j+4)*L
        assert center % L == 0 and center-R0 == 2*L > 0
        assert R0+1 < Rp and center+R0 < 2*Rp
        assert (center+Rp+2)*a <= 2*rho
        rows.append((N, j, rho, bound))
        prev = j
    assert rows[-1][3] < Fraction(1, 10**8)
    return dict(kind='exact_stage_dependent_collar_shrinking', schedule_case=kind,
                exact_steps=len(rows), final_stage=rows[-1][1],
                final_conservative_radius_bound=str(rows[-1][3]),
                exact_coarse_grid_positive_half_placement=True)


def covering_guard():
    c = mp.mpf(11)/(3*mp.pi**2)
    out = []
    for b in [100, 1000, 10000]:
        # Failure of an upper bound, not a lower bound on any actual error.
        log_budget = b/c+mp.log(mp.log(b))-2*mp.log(mp.log(b))**2
        assert log_budget > b
        out.append(mp.nstr(log_budget, 18))
    return dict(kind='unpriced_macroscopic_fine_cover_guard', logarithmic_budgets=out,
                claimed_lower_bound_on_actual_error=False)


def main():
    checks = [source_receipts()]
    checks += [face_count(R) for R in [1, 2, 3]]
    checks += [gate_case(j, L, d) for j, L, d in
               [(4, 3, 0), (7, 37, 0), (12, 10**12+1, 0), (8, 101, 1), (16, 10**18+1, 3)]]
    checks += [radius_case(k) for k in range(4)]
    checks.append(covering_guard())
    prior = json.loads((ROOT/'tmp/ym-swarm-bridge-observer-verification.json').read_text())
    for f, h in prior['sha256'].items():
        assert hashlib.sha256((ROOT/f).read_bytes()).hexdigest() == h, f
    result = dict(status='PASS', high_level_checks=len(checks), checks=checks,
                  prior23_hashes_unchanged=True, new_selected_Run_only=True,
                  generated_intermediate_actions_treated_as_Wilson=False,
                  complete_source_norm_input='SourceWeightedGoodHistoryRecovery.txt',
                  continuum_mass_gap_proved=False, Lean_formalized=False)
    out = ROOT/'tmp/ym-paid-source-collar-diagnostic.json'
    out.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(dict(status='PASS', checks=len(checks), output=str(out))))


if __name__ == '__main__':
    main()
