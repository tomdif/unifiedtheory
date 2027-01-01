/-
SwarmWave30_D32.lean

Wave 30 Lean 4.28.0 Formal Certification of Route D Wave 32 Cores `D32-1..D32-4`
(ALL 4 GREEN-LIT in `route_e_redteam/AUDIT_OPENAI_SIGNED_CLOCKS_AND_WAVE32D.md` §2.3):
  1. `routeD_w32_dipole_sign_monotonicity_and_hkw_ratio` (`D32-1`):
     Dipole sign monotonicity: for `0 < s0 < 1`, `A > 0` implies
     `0 < s0 / sinh A < 1 / sinh A` and `arctan(1 / sinh A) - arctan(s0 / sinh A) > 0`;
     `A < 0` flips the sign to `< 0`; plus HK/W tolerance scaling `4*2686 = 10744 < 10845`
     and `9*314^2 = 887364 > 880000 = 88*100^2` (`9*π²/22 > 4`).
  2. `routeD_w32_ape2_response_flip_amp_and_milestones` (`D32-2`):
     Exact `WILSON_APE2_RESPONSE` flip-amplification identity `(1 - p)/(1 - 2p) = 1/2 + 1/(2*(1 - 2p))`
     for `p < 1/2` + exact rational milestones `3/2` (`p = 1/4` universal 4D floor), `3` (`p = 2/5`),
     `11/2` (`p = 9/20`), and `5223/446 > 117/10` (`p = 0.4777` OpenAI upper bound).
  3. `routeD_w32_midpoint_temporal_balance_and_cosh_fact` (`D32-3`):
     Exact 4D & 2D midpoint temporal-metric `6× / 2×` balance (`2*1^2 + 4*(1/2)^2 = 3`,
     `12*(1/2)^2 = 3`, `18/3 = 6`, `6/3 = 2`, `4*(1/2)^2 = 1`, `6/1 = 6`) +
     exact hyperbolic factorizations
     `2*(cosh r - 1) + 4*(cosh(r/2) - 1) = 4*(cosh(r/2) - 1)*(cosh(r/2) + 2)
                                          = 12*(cosh(r/2) - 1) + 4*(cosh(r/2) - 1)^2`.
  4. `routeD_w32_ape2_norm_endpoint_and_2d_free_gap` (`D32-4`):
     Golden `ape2(1/4)` normalization `1 + 6*(1/4) = 5/2`, `4/10 + 6*(1/10) = 1`,
     global-uniqueness endpoint `161/40 = 4025/1000`, and exact 2D free-gap identity
     `cosh(2 * arsinh(m / 2)) = 1 + m^2 / 2` for all `m : ℝ`.

Strictly zero `sorry`, zero `admit`, zero `native_decide`, zero warnings,
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib

namespace SwarmWave30D32

open Real

noncomputable section

theorem routeD_w32_dipole_sign_monotonicity_and_hkw_ratio :
    (∀ s0 A : ℝ, 0 < s0 → s0 < 1 → 0 < A →
      0 < s0 / Real.sinh A ∧
      s0 / Real.sinh A < 1 / Real.sinh A ∧
      0 < Real.arctan (1 / Real.sinh A) - Real.arctan (s0 / Real.sinh A)) ∧
    (∀ s0 A : ℝ, 0 < s0 → s0 < 1 → A < 0 →
      Real.arctan (1 / Real.sinh A) - Real.arctan (s0 / Real.sinh A) < 0) ∧
    ((4 : ℕ) * 2686 = 10744 ∧ 10744 < 10845) ∧
    ((9 : ℕ) * 314 ^ 2 = 887364 ∧ 880000 = 88 * 100 ^ 2 ∧ 880000 < 887364 ∧
     (4 : ℝ) < 9 * Real.pi ^ 2 / 22) := by
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · intro s0 A hs0_pos hs0_lt hA_pos
    have hsh_pos : 0 < Real.sinh A := Real.sinh_pos_iff.mpr hA_pos
    have h1 : 0 < s0 / Real.sinh A := div_pos hs0_pos hsh_pos
    have h2 : s0 / Real.sinh A < 1 / Real.sinh A := div_lt_div_of_pos_right hs0_lt hsh_pos
    have h3 : Real.arctan (s0 / Real.sinh A) < Real.arctan (1 / Real.sinh A) :=
      Real.arctan_strictMono h2
    exact ⟨h1, h2, by linarith⟩
  · intro s0 A hs0_pos hs0_lt hA_neg
    have hsh_neg : Real.sinh A < 0 := Real.sinh_neg_iff.mpr hA_neg
    have hneg_pos : 0 < -Real.sinh A := by linarith
    have h1 : s0 / (-Real.sinh A) < 1 / (-Real.sinh A) := div_lt_div_of_pos_right hs0_lt hneg_pos
    have h2 : 1 / Real.sinh A < s0 / Real.sinh A := by
      have ha : 1 / Real.sinh A = -(1 / (-Real.sinh A)) := by rw [div_neg, neg_neg]
      have hb : s0 / Real.sinh A = -(s0 / (-Real.sinh A)) := by rw [div_neg, neg_neg]
      linarith
    have h3 : Real.arctan (1 / Real.sinh A) < Real.arctan (s0 / Real.sinh A) :=
      Real.arctan_strictMono h2
    linarith
  · have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    nlinarith

theorem routeD_w32_ape2_response_flip_amp_and_milestones :
    (∀ p : ℝ, p < 1 / 2 → (1 - p) / (1 - 2 * p) = 1 / 2 + 1 / (2 * (1 - 2 * p))) ∧
    ((1 - (1 : ℝ) / 4) / (1 - 2 * (1 / 4)) = 3 / 2) ∧
    ((1 - (2 : ℝ) / 5) / (1 - 2 * (2 / 5)) = 3) ∧
    ((1 - (9 : ℝ) / 20) / (1 - 2 * (9 / 20)) = 11 / 2) ∧
    ((1 - (4777 : ℝ) / 10000) / (1 - 2 * (4777 / 10000)) = 5223 / 446 ∧
     (117 : ℝ) / 10 < 5223 / 446) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩⟩
  intro p hp
  have hd : 1 - 2 * p ≠ 0 := by linarith
  have h2d : 2 * (1 - 2 * p) ≠ 0 := mul_ne_zero (by norm_num) hd
  rw [eq_comm, add_div' _ _ _ h2d, div_eq_div_iff h2d hd]
  ring

theorem routeD_w32_midpoint_temporal_balance_and_cosh_fact :
    ((2 : ℝ) * 1 ^ 2 + 4 * (1 / 2) ^ 2 = 3 ∧
     (12 : ℝ) * (1 / 2) ^ 2 = 3 ∧
     (18 : ℝ) / 3 = 6 ∧
     (6 : ℝ) / 3 = 2 ∧
     (4 : ℝ) * (1 / 2) ^ 2 = 1 ∧
     (6 : ℝ) / 1 = 6) ∧
    (∀ r : ℝ,
      2 * (Real.cosh r - 1) + 4 * (Real.cosh (r / 2) - 1) =
        4 * (Real.cosh (r / 2) - 1) * (Real.cosh (r / 2) + 2) ∧
      2 * (Real.cosh r - 1) + 4 * (Real.cosh (r / 2) - 1) =
        12 * (Real.cosh (r / 2) - 1) + 4 * (Real.cosh (r / 2) - 1) ^ 2) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  intro r
  have h2r : Real.cosh r = 2 * Real.cosh (r / 2) ^ 2 - 1 := by
    have h := Real.cosh_two_mul (r / 2)
    have hsq := Real.cosh_sq_sub_sinh_sq (r / 2)
    have hr : 2 * (r / 2) = r := by ring
    rw [hr] at h
    linarith
  rw [h2r]
  constructor <;> ring

theorem routeD_w32_ape2_norm_endpoint_and_2d_free_gap :
    ((1 : ℝ) + 6 * (1 / 4) = 5 / 2) ∧
    ((4 : ℝ) / 10 + 6 * (1 / 10) = 1) ∧
    ((161 : ℝ) / 40 = 4025 / 1000) ∧
    (∀ m : ℝ, Real.cosh (2 * Real.arsinh (m / 2)) = 1 + m ^ 2 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro m
  have h1 := Real.cosh_two_mul (Real.arsinh (m / 2))
  have hsq := Real.cosh_sq_sub_sinh_sq (Real.arsinh (m / 2))
  have hsh : Real.sinh (Real.arsinh (m / 2)) = m / 2 := Real.sinh_arsinh (m / 2)
  rw [hsh] at h1 hsq
  linarith

end

end SwarmWave30D32

#print axioms SwarmWave30D32.routeD_w32_dipole_sign_monotonicity_and_hkw_ratio
#print axioms SwarmWave30D32.routeD_w32_ape2_response_flip_amp_and_milestones
#print axioms SwarmWave30D32.routeD_w32_midpoint_temporal_balance_and_cosh_fact
#print axioms SwarmWave30D32.routeD_w32_ape2_norm_endpoint_and_2d_free_gap
