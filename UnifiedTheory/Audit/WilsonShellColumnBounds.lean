/-
  Local sum of squares and inverse bounds for transverse and vertex columns.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonShellColumnBounds
open Finset
open scoped RealInnerProductSpace


theorem single_square (t s x : ℝ)
    (h : t^2 + (1-x^2)*s^2 = 1) :
    (1-t)^2 + (1-x^2)*s^2 = 2*(1-t) := by
  linarith

theorem product_squares (p q u v z : ℝ) :
    (p^2+z*q^2)*(u^2+z*v^2) =
      (p*u)^2 + (z*q*v)^2 + z*((p*v)^2+(q*u)^2) := by ring

theorem fejer_complement (d : ℝ) :
    1 - d*(2-d) = (1-d)^2 := by ring

theorem nonnegative_vertex (x : ℝ) :
    8*(1-x) = 4*((1-x)^2 + (1-x^2)) := by ring

theorem shell_step (m d z : ℝ) (hz : z ≠ 0) :
    z^2 * (m*((1-d)/z)^2) = m - m*d*(2-d) := by
  field_simp
  ring

theorem one_row_variance {ι : Type*} (s : Finset ι)
    (w f : ι → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * (f i - f j)^2) =
      2*((∑ i ∈ s, w i * (f i)^2) - (∑ i ∈ s, w i * f i)^2) := by
  have row (i : ι) : (∑ j ∈ s, w i * w j * (f i - f j)^2) =
      w i * (f i)^2 - (2*w i*f i)*(∑ j ∈ s, w j*f j) +
      w i*(∑ j ∈ s, w j*(f j)^2) := by
    calc
      _ = ∑ j ∈ s, (w i * (f i)^2 * w j -
          (2*w i*f i)*(w j*f j) + w i*(w j*(f j)^2)) := by
            apply sum_congr rfl
            intro j _
            ring
      _ = _ := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hw, mul_one]
  simp_rw [row, sum_add_distrib, sum_sub_distrib]
  rw [← sum_mul, ← sum_mul, hw, one_mul]
  simp_rw [mul_assoc (2 : ℝ), ← mul_sum]
  ring

theorem remaining_step (m d t : ℝ)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (1-t)*(m*(1-d)^2) ≤ m - t*(m*(1-d)^2) := by
  have h : (1-d)^2 ≤ 1 := by nlinarith
  have e := mul_le_mul_of_nonneg_left h hm
  linarith

theorem inverse_low (s m t : ℝ) (hm : 0 < m) (ht : 0 < 1-t)
    (h : (1-t)*s ≤ m) :
    s/m ≤ 1/(1-t) := by
  rw [div_le_div_iff₀ hm ht]
  linarith

theorem inverse_noise (s m t : ℝ) (hs : 0 ≤ s)
    (hm : 0 < m) (ht : 0 < 1-t) (h : (1-t)*s ≤ m) :
    s*(1-m)/m ≤ 1/(1-t) := by
  calc
    _ ≤ s/m := by
      apply div_le_div_of_nonneg_right _ hm.le
      nlinarith
    _ ≤ _ := inverse_low s m t hm ht h

theorem bridge_score (l m v : ℝ) (hl : l ≠ 0) (hm : m ≠ 0) :
    l/m * (m*(1-v)/l) = 1-v := by
  field_simp

end UnifiedTheory.Audit.WilsonShellColumnBounds

