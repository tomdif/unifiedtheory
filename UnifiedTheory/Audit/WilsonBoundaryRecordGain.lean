/-
  Finite bounds used in WILSON_BOUNDARY_RECORD_GAIN.md.
  The analytic and limiting statements are outside the scope of this file.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonBoundaryRecordGain
open Real Finset

theorem conditional_entropy_bound {a D c s : ℝ} (ha : 0 < a)
    (h : a*s ≤ D + c + a/2*s) : s ≤ 2*(D+c)/a := by
  rw [le_div_iff₀ ha]
  linarith only [h]

theorem ratio_from_partition {p q Z W M : ℝ} (hq : 0 < q)
    (hz : 0 < Z) (hw : 0 < W) (hm : 0 < M)
    (hp : p ≤ M*q) (hr : W ≤ M*Z) :
    p/Z ≤ M^2 * (q/W) := by
  rw [←mul_div_assoc, div_le_div_iff₀ hz hw]
  calc
    p*W ≤ M*q*W := mul_le_mul_of_nonneg_right hp hw.le
    _ ≤ M*q*(M*Z) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = M^2*q*Z := by ring

theorem time_average {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (x : ι → ℝ) (a : ℝ) (h : ∑ i ∈ s, x i ≤ s.card * a) :
    ∃ i ∈ s, x i ≤ a := by
  by_contra! hf
  have gt : ∑ _i ∈ s, a < ∑ i ∈ s, x i := sum_lt_sum_of_nonempty hs hf
  rw [sum_const, nsmul_eq_mul] at gt
  exact (not_lt.mpr h) gt

theorem constant_pair_split (x y u v : ℝ) :
    x*y = (x-u)*y + u*(y-v) + u*v := by ring

theorem odd_node_ratio {k : ℝ} (hk : 0 ≤ k) :
    (2*k+1)^2*(k+2) ≤ (2*k+2)^2*(k+1) := by
  linarith only [hk]

theorem odd_node_induction {k a : ℝ} (hk : 0 ≤ k) (h : a^2*(k+1) ≤ 1) :
    (a*((2*k+1)/(2*k+2)))^2*(k+2) ≤ 1 := by
  rw [mul_pow, div_pow, ←mul_div_assoc, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (odd_node_ratio hk) (sq_nonneg a),
    mul_le_mul_of_nonneg_right h (sq_nonneg (2*k+2))]

theorem odd_node_max {k a : ℝ} (h : a^2*(k+1) ≤ 1) :
    2*k*a^2 ≤ 2 := by linarith only [h, sq_nonneg a]

theorem clock_power (N : ℝ) :
    (N^144)^3 * ((1 : ℝ)/N^53)^8 = N^8 := by
  by_cases h : N = 0
  · simp [h]
  · field_simp

theorem nine_trial_pair :
    (3 : ℚ) - 9*(53/144) + 3*(1/18) = -7/48 := by norm_num

theorem twelve_trial_group :
    (3 : ℚ) - 12*(53/144) + 6*(1/18) = -13/12 := by norm_num

theorem six_cycle_product :
    (3 : ℚ) - 6*(53/144) + 1/18 - 7/8 = -1/36 := by norm_num

theorem six_cycle_quadratic :
    (3 : ℚ) - 12*(53/144) + 1/18 + 7/8 < 0 := by norm_num

theorem stencil_width :
    (7 : ℚ)/30 + 1/18 + 7/30 = 47/90 := by norm_num

theorem analytic_radius :
    (8 : ℚ)/15 - 47/90 = 1/90 := by norm_num

theorem low_component_margin :
    (7 : ℚ)/30 - 4/18 = 1/90 := by norm_num

theorem forest_margin :
    (4 : ℚ)/18 + (8/15-1)/2 = -1/90 := by norm_num

theorem surviving_cost {V b L s : ℝ} (hv : 0 < V) (hb : 0 < b) (hs : 0 < s)
    (j : ℝ) :
    (j/V)^8*(V*L/s)/b = j^8*L/(V^7*s*b) := by
  field_simp

theorem tilted_slot {p q f K : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p*f ≤ p*Real.log (p/q) + p*K + (q*Real.exp f/Real.exp K - p) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < q*Real.exp f/Real.exp K/p by positivity)) hp.le
  rw [Real.log_div (by positivity) hp.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul hq.ne' (by positivity), Real.log_exp, Real.log_exp, mul_sub p _ 1,
    mul_div_cancel₀ _ hp.ne'] at h
  rw [Real.log_div hp.ne' hq.ne']
  linarith only [h]

theorem finite_variational {ι : Type*} (s : Finset ι) (p q f : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (h1 : ∑ i ∈ s, p i = 1) {K : ℝ}
    (hk : ∑ i ∈ s, q i * Real.exp (f i) ≤ Real.exp K) :
    ∑ i ∈ s, p i*f i ≤ (∑ i ∈ s, p i*Real.log (p i/q i)) + K := by
  have h := sum_le_sum (s := s) fun i hi =>
    tilted_slot (f := f i) (K := K) (hp i hi) (hq i hi)
  simp_rw [div_eq_mul_inv _ (Real.exp K)] at h
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ←sum_mul, ←sum_mul,
      h1, one_mul, ←div_eq_mul_inv] at h
  exact h.trans (add_le_of_nonpos_right
    (sub_nonpos.mpr ((div_le_one (Real.exp_pos K)).mpr hk)))

theorem finite_face_prediction {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (p q : ι → ℝ) (x : ι → κ → ℝ) (g : κ → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (h1 : ∑ i ∈ s, p i = 1)
    (hg : ∀ j ∈ t, ∑ i ∈ s, p i*x i j = g j)
    {a c : ℝ} (ha : 0 < a)
    (hk : ∑ i ∈ s, q i * Real.exp (∑ j ∈ t, a*g j*x i j) ≤
      Real.exp (c + a/2*(∑ j ∈ t, (g j)^2))) :
    ∑ j ∈ t, (g j)^2 ≤ 2*((∑ i ∈ s, p i*Real.log (p i/q i))+c)/a := by
  have hm : (∑ i ∈ s, p i*(∑ j ∈ t, a*g j*x i j)) = a*(∑ j ∈ t, (g j)^2) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    simp_rw [mul_left_comm (p _) (a*g j), ←mul_sum, hg j hj]
    ring
  have hv := finite_variational s p q (fun i => ∑ j ∈ t, a*g j*x i j) hp hq h1 hk
  rw [hm, ←add_assoc] at hv
  exact conditional_entropy_bound ha hv

theorem projection_contraction {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h1 : ∑ i ∈ s, p i = 1)
    {m : ℝ} (hm : ∑ i ∈ s, p i*x i = m) :
    m^2 ≤ ∑ i ∈ s, p i*(x i)^2 := by
  have h : 0 ≤ ∑ i ∈ s, (p i*(x i)^2 - (p i*x i)*(2*m) + p i*m^2) := by
    refine sum_nonneg fun i hi => ?_
    linarith only [mul_nonneg (hp i hi) (sq_nonneg (x i-m))]
  rw [sum_add_distrib, sum_sub_distrib, ←sum_mul, ←sum_mul, hm, h1] at h
  linarith only [h]

theorem admissible_powers {b e : ℝ} (hb : 0 < b) (he : 0 < e) (h : 17*b+3*e < 1) :
    let s := 4*b+e
    let r := 2*s+b+e
    3+9*((b-3)/8)+3*b < 0 ∧ 3+12*((b-3)/8)+6*b < 0 ∧
    3+12*((b-3)/8)+b+7/8 < 0 ∧ 3+6*((b-3)/8)+b-7/8 < 0 ∧
    3*b-1+s < 0 ∧ 5*b-2+s < 0 ∧ 4*b-s < 0 ∧
    2*s+b < r ∧ 3*s+b < 1 ∧ 4*b+(r-1)/2 < 0 := by
  dsimp
  repeat' constructor
  all_goals linarith only [hb,he,h]

theorem power_interval {a : ℝ} (ha : a < 179/68) :
    ∃ b : ℝ, 0 < b ∧ b < 1/17 ∧ a < 21/8+b/8 := by
  have h : max 0 (8*a-21) < (1:ℝ)/17 := max_lt (by norm_num) (by linarith)
  obtain ⟨b, hb, hu⟩ := exists_between h
  exact ⟨b, lt_of_le_of_lt (le_max_left _ _) hb,
    hu, by linarith only [lt_of_le_of_lt (le_max_right _ _) hb]⟩

end UnifiedTheory.Audit.WilsonBoundaryRecordGain
