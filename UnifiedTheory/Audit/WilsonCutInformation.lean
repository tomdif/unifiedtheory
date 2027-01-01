/-
The cut relative entropy penalty and its application to the one-link estimate.
The Wilson kernel identities and the Gibbs comparison are analytic inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
open Set Real
namespace UnifiedTheory.Audit.WilsonCutInformation

theorem entropy_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r : ℝ => r ^ 2 * log r - 3 / 2 * r ^ 2 + 2 * r)
      (2 * (x * log x - x + 1)) x := by
  have hi := hasDerivAt_id' x
  have hq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hi.pow 2
  convert (((hq.mul (hi.log hx.ne')).sub (hq.const_mul (3 / 2 : ℝ))).add
      (hi.const_mul (2 : ℝ))) using 1
  field_simp
  ring

/-- Shrinking the amplitude costs quadratically in its change. -/
theorem amplitude_entropy {r : ℝ} (hr : 0 ≤ r) (h1 : r ≤ 1) :
    2 * r ^ 2 * log r - r ^ 2 + 1 ≤ 2 * (1 - r) ^ 2 := by
  rcases hr.eq_or_lt with he | hp
  · rw [← he]
    norm_num
  have h : MonotoneOn (fun x : ℝ => x ^ 2 * log x - 3 / 2 * x ^ 2 + 2 * x)
      (Icc r 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc r 1)
      (fun t ht => (entropy_derivative (hp.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (entropy_derivative
        (hp.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' := hp.trans_le (interior_subset ht).1
    rw [(entropy_derivative ht').deriv]
    have hlog := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos ht') ht'.le
    rw [mul_sub, mul_inv_cancel₀ ht'.ne'] at hlog
    linarith
  have hc := h (left_mem_Icc.mpr h1) (right_mem_Icc.mpr h1) h1
  simp only [Real.log_one] at hc
  nlinarith

theorem weighted_entropy {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i ∈ s, w i * (2 * r i ^ 2 * log (r i) - r i ^ 2 + 1) ≤
      2 * ∑ i ∈ s, w i * (1 - r i) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left
    (amplitude_entropy (hr i hi).1 (hr i hi).2) (hw i hi)

/-- p is the acceptance probability. The upper bound no longer depends on p. -/
theorem cut_penalty {p e D : ℝ} (hp : 0 < p) (he : 0 < 1 - 2 * e ^ 2)
    (h : p * (D + log p) - p + 1 ≤ 2 * e ^ 2) :
    D ≤ -log (1 - 2 * e ^ 2) := by
  have hl := Real.log_le_sub_one_of_pos (div_pos he hp)
  rw [Real.log_div he.ne' hp.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl hp.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at hm
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem trace_from_fit {Y I D F z b : ℝ}
    (hY : Y ≤ I + D) (hF : I ≤ F + D + z) (hD : D ≤ b) :
    Y ≤ F + z + 2 * b := by linarith

theorem negative_tail (t : ℝ) :
    (max (-t) 0) ^ 2 ≤ 2 * (exp (-t) - 1 + t) := by
  rcases le_total 0 (-t) with h | h
  · rw [max_eq_left h]
    linarith [Real.quadratic_le_exp_of_nonneg h]
  · rw [max_eq_right h]
    linarith [Real.add_one_le_exp (-t)]

theorem retained_fit {F I J D Dx Dy z p c : ℝ} (hp : 0 < p) (hy : 0 ≤ Dy)
    (ha : F ≤ I + Dx + z) (hb : I + Dx + Dy = D + J) (hc : p * J ≤ c) :
    F ≤ D + z + c / p := by
  have : J ≤ c / p := (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  linarith

theorem paired_average {I J b : ℝ} (hJ : 0 ≤ J) (h : 2 * (I + J) ≤ b) :
    I ≤ b / 2 := by linarith

/-- A contraction with a source coming from the blocks that meet the fixed cut. -/
theorem periodic_discrepancy {D a b ρ : ℝ} (ha : 0 < a) (hr : ρ < 1)
    (h : D ≤ (1 - a * (1 - ρ)) * D + a * b) : D ≤ b / (1 - ρ) := by
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  apply le_of_mul_le_mul_left _ ha
  linarith

theorem source_barrier {H D r : ℝ} (hH : 0 ≤ H) (hr : r < 1)
    (h : D ≤ max H (r * D)) : D ≤ H := by
  rcases le_max_iff.mp h with h1 | h1
  · exact h1
  · by_contra! hd
    exact (not_lt.mpr h1) (mul_lt_of_lt_one_left (hH.trans_lt hd) hr)

end UnifiedTheory.Audit.WilsonCutInformation
