/-
The scalar maximum and finite positive-measure steps of WILSON_SIGNAL_THRESHOLD.md.
No strict bound for the interacting transfer is assumed or asserted.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Real Set Finset
namespace UnifiedTheory.Audit.WilsonSignalThreshold

theorem first_quadrant {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π / 2) :
    1 ≤ Real.sin x + Real.cos x := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(π / 2)) (π / 2) from
    ⟨by linarith [Real.pi_pos], hx'⟩)
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_le_one x, Real.cos_le_one x]

theorem left_arc : MonotoneOn (fun x : ℝ => Real.exp (-x) * (1 - Real.cos x))
    (Set.Icc 0 (π / 2)) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x =>
    Real.exp (-x) * (Real.sin x + Real.cos x - 1)) (convex_Icc _ _)
  · exact (show Continuous (fun x : ℝ => Real.exp (-x) * (1 - Real.cos x)) from
      (continuous_exp.comp continuous_id.neg).mul
        (continuous_const.sub continuous_cos)).continuousOn
  · intro x _
    have h := ((hasDerivAt_id' x).neg.exp.mul
      ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)))
    apply HasDerivAt.hasDerivWithinAt
    convert h using 1
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring
  · intro x hx
    have h := interior_subset hx
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (first_quadrant h.1 h.2))

theorem cosine_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) * (1 - Real.cos x) ≤ Real.exp (-(π / 2)) := by
  rcases le_total x (π / 2) with h | h
  · have hh := left_arc ⟨hx, h⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ h
    simpa only [Real.cos_pi_div_two, sub_zero, mul_one] using hh
  · have hsin := Real.sin_le (sub_nonneg.mpr h)
    have hcos : Real.cos x = -Real.sin (x - π / 2) := by
      simpa only [sub_add_cancel] using Real.cos_add_pi_div_two (x - π / 2)
    calc
      _ ≤ Real.exp (-x) * Real.exp (x - π / 2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith [Real.add_one_le_exp (x - π / 2)]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

def threshold : ℝ := Real.exp (-(π / 2)) / 2

theorem signal_upper {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-y) * Real.sin (x / 2) ^ 2 ≤ threshold := by
  have h1 : 2 * Real.sin (x / 2) ^ 2 = 1 - Real.cos x := by
    have h := Real.cos_two_mul (x / 2)
    rw [mul_div_cancel₀ x (by norm_num : (2 : ℝ) ≠ 0)] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hxy))
    (sq_nonneg (Real.sin (x / 2)))
  unfold threshold
  linarith [cosine_upper hx, congrArg (fun z => Real.exp (-x) * z) h1]

theorem sharp_value :
    Real.exp (-(π / 2)) * Real.sin ((π / 2) / 2) ^ 2 = threshold := by
  rw [show π / 2 / 2 = π / 4 by ring, Real.sin_pi_div_four, div_pow, Real.sq_sqrt
    (by norm_num : (0 : ℝ) ≤ 2)]
  unfold threshold
  ring

theorem positive_moment {ι : Type*} (s : Finset ι) (x y w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hm : ∑ i ∈ s, w i ≤ 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, x i ≤ y i) (n : ℕ) :
    ∑ i ∈ s, w i * (Real.exp (-y i) * Real.sin (x i / 2) ^ 2) ^ n ≤
      threshold ^ n := by
  apply le_trans (b := ∑ i ∈ s, w i * threshold ^ n)
  · apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (signal_upper (hx i hi) (hy i hi)) n) (hw i hi)
  · rw [← sum_mul]
    apply mul_le_of_le_one_left _ hm
    unfold threshold
    positivity

theorem mass_margin {a d : ℝ} (hd : 0 ≤ d)
    (h : Real.exp (-(Real.sqrt ((π / 2) ^ 2 + a ^ 2))) / 2 ≤
      threshold * Real.exp (-d)) :
    π * d + d ^ 2 ≤ a ^ 2 := by
  have h1 : Real.exp (-Real.sqrt ((π / 2) ^ 2 + a ^ 2)) ≤
      Real.exp (-(π / 2) - d) := by
    rw [sub_eq_add_neg, Real.exp_add]
    unfold threshold at h
    linarith
  have h2 := Real.exp_le_exp.mp h1
  have h3 : π / 2 + d ≤ Real.sqrt ((π / 2) ^ 2 + a ^ 2) := by linarith
  have h4 := pow_le_pow_left₀ (by linarith [Real.pi_pos] : 0 ≤ π / 2 + d) h3 2
  rw [Real.sq_sqrt (by positivity)] at h4
  linarith

/-- Scalar step after the log-curvature bound. -/
theorem angular_loss {y z a : ℝ} (hy : 0 ≤ y) (hz : z ≤ 1) (hzy : z ≤ y)
    (ha : a * (4 + y) ≤ 4) : z ≤ 5 * (1 - a) := by
  have h : z * (4 + y) ≤ 5 * y := by nlinarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 4 + y)
  linarith

/-- Second moment of the three indices for order two and offset one. -/
theorem spread_two :
    ((1 : ℝ) ^ 2 + 2 * 2 ^ 2 + 3 ^ 2) / 4 = 9 / 2 := by norm_num

/-- Direct cut bound without any division by the source norm. -/
theorem strict_cut {u z s a : ℝ} (hcos : z ≤ 5 * (u - s))
    (hspace : a ≤ u / 2) (hphase : u - 9 * z ≤ a) :
    s ≤ 89 / 90 * u := by
  linarith

theorem prepared_deficit {D e R : ℝ} (hD : 0 < D)
    (h1 : 1 - 10 * D * e ≤ R) (h2 : R ≤ 1 / 2) :
    1 / (20 * D) ≤ e := by
  rw [div_le_iff₀ (by linarith : 0 < 20 * D)]
  linarith

end UnifiedTheory.Audit.WilsonSignalThreshold
