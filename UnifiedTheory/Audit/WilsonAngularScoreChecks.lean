/-
  Deterministic lifting, inverse costs and prediction from directional scores.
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
namespace UnifiedTheory.Audit.WilsonAngularScoreChecks
open Finset
open scoped RealInnerProductSpace


theorem combined_inverse (s t p : ℝ) (h : 0 < s^2+t^2) :
    (s^2*p+t^2*p)/(s^2+t^2) = p := by
  apply (div_eq_iff h.ne').mpr
  ring

theorem size_budget (s t q : ℝ) (hs : 0 < s) (hu : t ≤ s)
    (hq : q ≤ s+t) :
    q/(s^2+t^2) ≤ 2/s := by
  apply (div_le_div_iff₀ (by positivity) hs).mpr
  nlinarith [mul_le_mul_of_nonneg_right hq hs.le]

theorem differentiated_budget (s t q u a : ℝ) (hs : 0 < s)
    (ha : 0 ≤ a)
    (hq : q ≤ 4*a) (h : u ≤ 2*(s+t)^2*a) :
    q/(s^2+t^2)+u/(s^2+t^2)^2 ≤ 8*a/s^2 := by
  let d := s^2+t^2
  have hd : 0 < d := by unfold d; positivity
  have r : u ≤ 4*d*a := by
    have u' : 2*(s+t)^2 ≤ 4*d := by unfold d; nlinarith [sq_nonneg (s-t)]
    exact le_trans h (mul_le_mul_of_nonneg_right u' ha)
  have k : u/d^2 ≤ 4*a/d := by
    apply (div_le_div_iff₀ (by positivity) hd).mpr
    nlinarith [mul_le_mul_of_nonneg_right r hd.le]
  have hq' := div_le_div_of_nonneg_right hq hd.le
  calc
    _ ≤ 4*a/d+4*a/d := add_le_add hq' k
    _ = 8*a/d := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by unfold d; nlinarith)

theorem score_identity (a b p : ℝ) (h : a = -b*p) :
    a^2 = b^2*p^2 := by rw [h]; ring

theorem one_pair (u v : ℝ) : 2*u*v ≤ u^2+v^2 :=
  by nlinarith [sq_nonneg (u-v)]

theorem gradient_test (u x C : ℝ) (hu : 0 ≤ u) (h : u^2 ≤ C*u*x) :
    u = 0 ∨ u ≤ C*x := by
  by_cases hh : u = 0
  · exact Or.inl hh
  · right
    exact le_of_mul_le_mul_left (by nlinarith : u*u ≤ u*(C*x))
      (lt_of_le_of_ne hu (Ne.symm hh))

theorem frequency_cost (C v q w : ℝ) (h : q*v^2 ≤ C)
    (hq : w ≤ q) (hv : 0 < v) : w ≤ C/v^2 := by
  apply (le_div_iff₀ (by positivity : 0 < v^2)).mpr
  exact le_trans (mul_le_mul_of_nonneg_right hq (sq_nonneg _)) h

theorem spectral_frequency (C v q w k : ℝ) (h : q*v^2 ≤ C)
    (hq : w ≤ k*q) (hv : 0 < v) (hk : 0 ≤ k) : w ≤ k*C/v^2 := by
  have p := mul_le_mul_of_nonneg_left (frequency_cost C v q q h le_rfl hv) hk
  rw [← mul_div_assoc] at p
  exact le_trans hq p

theorem variance_floor (q v C : ℝ) (hc : 0 < C) (h : v ≤ C*q) :
    v/C ≤ q := by rw [div_le_iff₀ hc]; linarith

theorem translation_sum {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    (h : ∀ i ∈ s, (x i)^2 ≤ (y i)^2) :
    ∑ i ∈ s, (x i)^2 ≤ ∑ i ∈ s, (y i)^2 := sum_le_sum h

end UnifiedTheory.Audit.WilsonAngularScoreChecks
