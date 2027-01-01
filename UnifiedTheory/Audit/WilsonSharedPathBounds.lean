/-
  Row square sums, reciprocal loads and partner costs.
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
namespace UnifiedTheory.Audit.WilsonSharedPathBounds
open Finset
open scoped RealInnerProductSpace


theorem reciprocal_load {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (A : ι → ι → ℝ) (m b : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hm : ∀ j ∈ S, w j ≤ m) (hm0 : 0 ≤ m)
    (hr : ∀ i ∈ S, ∑ j ∈ S, (A i j)^2 ≤ b) :
    ∑ i ∈ S, ∑ j ∈ S, w i*w j*A i j*A j i ≤ (∑ i ∈ S, w i)*(m*b) := by
  let f : ι → ι → ℝ := fun i j => w i*(w j*(A i j)^2)
  have h0 : ∑ i ∈ S, ∑ j ∈ S, f i j ≤ (∑ i ∈ S, w i)*(m*b) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    dsimp [f]
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr i hi) hm0)
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hm j hj) (sq_nonneg _)
  have h1 : 2*(∑ i ∈ S, ∑ j ∈ S, w i*w j*A i j*A j i) ≤
      (∑ i ∈ S, ∑ j ∈ S, f i j)+(∑ i ∈ S, ∑ j ∈ S, f j i) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    dsimp [f]
    nlinarith only [mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
      (sq_nonneg (A i j-A j i))]
  have ht : (∑ i ∈ S, ∑ j ∈ S, f j i) = (∑ i ∈ S, ∑ j ∈ S, f i j) :=
    sum_comm
  rw [ht] at h1
  linarith

theorem shared_cost (g s t a : ℝ) (hg : 0 ≤ g) (hs : 0 < s)
    (ht : 0 < t) (ha : a ≤ 1/s^3) :
    g*s^2/t*a ≤ g/(t*s) := by
  refine le_trans (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ g*s^2/t)) ?_
  apply le_of_eq
  field_simp

theorem partners (s g t : ℝ) (hs : 1 ≤ s) (ht : 0 < t) (hg : g ≤ t) :
    (1+g*s/t)/s^3 ≤ 2/s^2 := by
  have hs' : 0 < s := by linarith
  have k : g*s/t ≤ s := (div_le_iff₀ ht).mpr (by nlinarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (show 1+g*s/t ≤ s+s by linarith)
    (sq_nonneg s)]

theorem first_factor (s g t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hg : g ≤ t) : 1/s+g/(t*s) ≤ 2/s := by
  field_simp
  linarith

theorem path_curl (s g t : ℝ) : t/s^3*(t/s+g) = (t^2+g*s*t)/s^4 := by
  by_cases h : s=0
  · simp [h]
  field_simp

theorem partner_slack (s g t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hg : g*s ≤ 1) : t^2+g*s*t ≤ 2*t := by nlinarith

end UnifiedTheory.Audit.WilsonSharedPathBounds

