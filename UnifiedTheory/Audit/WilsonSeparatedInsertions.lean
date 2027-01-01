/-
  Finite steps for WILSON_SEPARATED_INSERTIONS.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSeparatedInsertions
open Real Finset


theorem distance_gap {x y R d : ℝ} (hx : |x| ≤ R - d) (hy : R + d ≤ |y|) :
    2*d ≤ |y-x| := by
  linarith only [hx, hy, abs_sub_abs_le_abs_sub y x]

theorem unchanged_height (x y h : ℝ) : (x+h) - (y+h) = x-y := by ring

theorem last_motion (t u x y z : ℝ) :
    (t+x+y+z) - (u+x+z) = t-u+y := by ring

theorem gap_survives {x y R d : ℝ} (hx : R ≤ |x|) (hy : |y| ≤ d) :
    R-d ≤ |x+y| := by
  have h := abs_sub_abs_le_abs_sub x (-y)
  rw [abs_neg, sub_neg_eq_add] at h
  linarith

theorem polynomial_at_origin {D : ℝ} (h : D ≠ 0) (j H : ℝ) :
    H*((-j/D)*D+j) = 0 := by
  rw [div_mul_cancel₀ _ h, neg_add_cancel, mul_zero]

theorem cancelling_error {ι : Type*} (s : Finset ι) (c f P : ι → ℝ)
    {M B : ℝ} (h0 : ∑ i ∈ s, c i*P i = 0)
    (h : ∀ i ∈ s, |f i-P i| ≤ M) (hM : 0 ≤ M) (hB : ∑ i ∈ s, |c i| ≤ B) :
    |∑ i ∈ s, c i*f i| ≤ B*M := by
  have eq : ∑ i ∈ s, c i*(f i-P i) = ∑ i ∈ s, c i*f i := by
    simp only [mul_sub, sum_sub_distrib, h0, sub_zero]
  rw [← eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ i ∈ s, |c i| * M) ?_ ?_
  · exact sum_le_sum fun i hi => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hB hM

theorem nested_error {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    {x e B M : ℝ} (h : |x-∑ i ∈ s, w i*f i| ≤ e)
    (hw : ∑ i ∈ s, |w i| ≤ B) (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, |f i| ≤ M) : |x| ≤ e+B*M := by
  have u := cancelling_error s w f (fun _ => 0) (by simp)
    (by simpa using hf) hM hw
  linarith only [h,u,abs_sub_abs_le_abs_sub x (∑ i ∈ s, w i*f i)]

theorem separated_node_product {x j : ℝ} (hj : 1 ≤ j^2) (hx : x^2 ≤ 1/4) :
    0 ≤ 1-x^2/j^2 ∧ 1-x^2/j^2 ≤ 1 := by
  have h : 0 < j^2 := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one h).mpr (by linarith)),
    sub_le_self _ (div_nonneg (sq_nonneg _) h.le)⟩

theorem first_margins :
    (107:ℚ)-26-78 ≥ 2 ∧ (161:ℚ)-2*26-107 ≥ 2 ∧ (190:ℚ)-26-161 ≥ 2 := by
  norm_num

theorem second_margins :
    (280:ℚ)-28-249 ≥ 2 ∧ (339:ℚ)-2*28-280 ≥ 2 ∧ (370:ℚ)-28-339 ≥ 2 := by
  norm_num

theorem interpolation_margin {p : ℝ} (hp : 1 ≤ p) :
    2*p+1 - 0.002*(200000*p) ≤ -300*p := by linarith

end UnifiedTheory.Audit.WilsonSeparatedInsertions
