/-
  Finite parts of the squared response comparison in WILSON_SHIFT_COLUMNS.md.
  The Wilson conditioning, clean intervals and physical limits are separate.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonShiftColumns
open Finset

/-- Weighted square of a sum, with the individual changes centered
    and orthogonal for the conditional draw. -/
theorem orthogonal_changes {ι Ω : Type*} (s : Finset ι) (t : Finset Ω)
    (p : Ω → ℝ) (x : ι → Ω → ℝ) (a : ι → ℝ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ∑ w ∈ t, p w*x i w*x j w = 0) :
    ∑ w ∈ t, p w*(∑ i ∈ s, a i*x i w)^2 =
        ∑ i ∈ s, (a i)^2 * ∑ w ∈ t, p w*x i w*x i w := by
  classical
  calc
    _ = ∑ w ∈ t, ∑ i ∈ s, ∑ j ∈ s, p w*(a i*x i w)*(a j*x j w) := by
      apply sum_congr rfl
      intro w _
      rw [sq, sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← mul_assoc, mul_sum]
    _ = ∑ i ∈ s, ∑ w ∈ t, ∑ j ∈ s, p w*(a i*x i w)*(a j*x j w) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm, sum_eq_single_of_mem i hi]
      · rw [mul_sum]
        apply sum_congr rfl
        intro w _
        ring
      · intro j hj hne
        calc
          _ = (a i*a j)*∑ w ∈ t, p w*x i w*x j w := by
            rw [mul_sum]
            apply sum_congr rfl
            intro w _
            ring
          _ = 0 := by rw [ho i hi j hj hne, mul_zero]

theorem alternating_changes {ι Ω : Type*} (s : Finset ι) (t : Finset Ω)
    (p : Ω → ℝ) (x : ι → Ω → ℝ) (a e : ι → ℝ)
    (ho : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ∑ w ∈ t, p w*x i w*x j w = 0)
    (he : ∀ i ∈ s, (e i)^2 = 1) :
    ∑ w ∈ t, p w*(∑ i ∈ s, a i*x i w)^2 =
        ∑ w ∈ t, p w*(∑ i ∈ s, (e i*a i)*x i w)^2 := by
  rw [orthogonal_changes s t p x a ho,
      orthogonal_changes s t p x (fun i => e i*a i) ho]
  apply sum_congr rfl
  intro i hi
  rw [mul_pow, he i hi, one_mul]

theorem paired_mass {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    2*z/(z+y) = 1+(z-y)/(z+y) := by
  field_simp
  ring

theorem correction_lower {b w z : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    (w*z-z^2)/2-w^2/8 ≤ b*w*z := by
  nlinarith [mul_nonneg hb (sq_nonneg (w+2*z)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (w-2*z))]

theorem local_classes {v u d : ℝ} (hv : 0 < v)
    (h : d*v ≤ (4/5)*u) : (5/4)*d ≤ u/v := by
  apply (le_div_iff₀ hv).mpr
  linarith

theorem two_norms {p v u a b z : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (h : z/a ≤ p*v) (k : p*u ≤ b) :
    z*u ≤ a*b*v := by
  have h₁ : z ≤ p*v*a := (div_le_iff₀ ha).mp h
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_right h₁ hb, mul_le_mul_of_nonneg_left k hz]

theorem innovation_upper {x y q v : ℝ}
    (hx : 0 ≤ x) (hq : 0 ≤ q) (hu : q < 1)
    (h : y ≤ q*x) (hv : (x-y)^2 ≤ v) :
    (1-q)*(x^2-y^2) ≤ (1+q)*v := by
  have h₁ : 0 ≤ x-y := by nlinarith
  nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h),
             mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1+q)]

theorem innovation_lower {x y q v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : q < 1)
    (h : y ≤ q*x) (hv : v ≤ (x+y)^2) :
    (1-q)*v ≤ (1+q)*(x^2-y^2) := by
  nlinarith [mul_nonneg (add_nonneg hx hy) (sub_nonneg.mpr h),
             mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1-q)]

theorem comparison {q u v w : ℝ} (hq : 0 ≤ q) (hu : q < 1)
    (h : (1-q)*u ≤ (1+q)*w) (k : (1-q)*w ≤ (1+q)*v) :
    u ≤ ((1+q)/(1-q))^2*v := by
  have pos : 0 < 1-q := sub_pos.mpr hu
  have pos' : 0 < 1+q := by positivity
  rw [div_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos pos 2)).mpr
  linarith [mul_le_mul_of_nonneg_left h pos.le,
             mul_le_mul_of_nonneg_left k pos'.le]

theorem centered_loss {u r : ℝ} (hr : 0 ≤ r)
    (h : u^2 ≤ r*(r+4)) : u ≤ r+2 := by
  nlinarith

end UnifiedTheory.Audit.WilsonShiftColumns
