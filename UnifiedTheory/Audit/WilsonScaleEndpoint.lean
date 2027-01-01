/-
Algebraic checks for WILSON_SCALE_ENDPOINT.md. The extraction of the
limiting rectangular function, level transport and Wilson estimates
are outside this file.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open Finset
namespace UnifiedTheory.Audit.WilsonScaleEndpoint

/-- Exchange of the two clocks, specialized at one and substituted back. -/
theorem clock_exchange (R b : ℝ → ℝ)
    (h : ∀ t x : ℝ, 0 < t → 0 < x → t * b x - x * b t = R (t / x))
    {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    R (r * x) = r * R x + R r / x := by
  have h₁ := h (r*x) x (mul_pos hr hx) hx
  rw [mul_div_cancel_right₀ _ hx.ne'] at h₁
  have h₂ := h x 1 hx zero_lt_one
  have h₃ := h (r*x) 1 (mul_pos hr hx) zero_lt_one
  rw [div_one] at h₂ h₃
  rw [← h₂, ← h₃, ← h₁]
  field_simp
  ring

/-- The multiplicative relation forces R to be a multiple of x - 1/x. -/
theorem clock_shape (R : ℝ → ℝ)
    (h : ∀ r x : ℝ, 0 < r → 0 < x → R (r*x) = r * R x + R r / x)
    {x : ℝ} (hx : 0 < x) :
    R x = (2 / 3 * R 2) * (x - 1 / x) := by
  have h₁ := h 2 x (by norm_num) hx
  have h₂ := h x 2 hx (by norm_num)
  rw [mul_comm x 2] at h₂
  rw [show 2 / 3 * R 2 * (x - 1 / x) = (2/3) * (x * R 2 - R 2 / x) by
    field_simp]
  linarith

/-- A symmetric function linear through zero in its first argument
    is a constant times the product. Three swaps suffice. -/
theorem four_product (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hm : ∀ t x y z, 0 < t → 0 < x → 0 < y → 0 < z →
      f t x y z = t * f 1 x y z)
    (hs : ∀ t x y z, 0 < t → 0 < x → 0 < y → 0 < z →
      f t x y z = f x t y z ∧ f t x y z = f y x t z ∧ f t x y z = f z x y t)
    {t x y z : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    f t x y z = f 1 1 1 1 * (t*x*y*z) := by
  have h : (0 : ℝ) < 1 := zero_lt_one
  rw [hm t x y z ht hx hy hz, (hs 1 x y z h hx hy hz).1,
    hm x 1 y z hx h hy hz, (hs 1 1 y z h h hy hz).2.1,
    hm y 1 1 z hy h h hz, (hs 1 1 1 z h h h hz).2.2,
    hm z 1 1 1 hz h h h]
  ring

def mark (z : ℝ) := if 1 / 2 ≤ z then (1 : ℝ) else 0

theorem rounding {z : ℝ} (hz : 0 ≤ z) :
    |mark z - (3 * z ^ 2 - 2 * z ^ 3)| ≤ 6 * z * (1 - z) ^ 2 := by
  unfold mark
  split
  next h =>
    rw [show 1 - (3 * z ^ 2 - 2 * z ^ 3) = (1 + 2*z)*(1-z)^2 by ring,
      abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  next h =>
    rw [zero_sub, abs_neg, show 3 * z ^ 2 - 2 * z ^ 3 = (3-2*z)*z^2 by ring,
      abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
    have ha : z ≤ 2*(1-z)^2 := by nlinarith
    calc
      _ ≤ 3 * z ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = (3*z)*z := by ring
      _ ≤ (3*z)*(2*(1-z)^2) := mul_le_mul_of_nonneg_left ha (by linarith)
      _ = _ := by ring

theorem three_traces {I : Type*} (s : Finset I) (z : I → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    |(∑ i ∈ s, mark (z i)) -
      (3 * (∑ i ∈ s, z i ^ 2) - 2 * (∑ i ∈ s, z i ^ 3))| ≤
      6 * ((∑ i ∈ s, z i) - 2 * (∑ i ∈ s, z i ^ 2) + (∑ i ∈ s, z i ^ 3)) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum ?_
  intro i hi
  apply (rounding (hz i hi)).trans
  exact le_of_eq (by ring)

end UnifiedTheory.Audit.WilsonScaleEndpoint
