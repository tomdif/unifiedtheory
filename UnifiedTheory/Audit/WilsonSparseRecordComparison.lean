/-
Finite steps for WILSON_SPARSE_RECORD_COMPARISON.md.
No estimate for Wilson integrals or asymptotic convergence is assumed proved here.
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
namespace UnifiedTheory.Audit.WilsonSparseRecordComparison
open Real Finset

theorem signed_gram_square {ι : Type*} (s : Finset ι) (w g : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * (g i * g j) =
      (∑ i ∈ s, w i * g i)^2 := by
  rw [sq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem signed_gram_monotone {ι : Type*} (s : Finset ι) (w g : ι → ℝ)
    {a b : ℝ} (h : a ≤ b) :
    a * (∑ i ∈ s, ∑ j ∈ s, w i * w j * (g i * g j)) ≤
    b * (∑ i ∈ s, ∑ j ∈ s, w i * w j * (g i * g j)) := by
  rw [signed_gram_square]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem zero_array_reduction (z : ℝ) :
    z - exp 0 - exp 0 + exp 0 = z - 1 := by rw [exp_zero]; ring

theorem independent_disagreement {p q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    min p (1-p) ≤ p*(1-q)+q*(1-p) := by
  rcases le_total p (1-p) with h | h
  · rw [min_eq_left h]
    linarith only [mul_nonneg hq (sub_nonneg.mpr h)]
  · rw [min_eq_right h]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

theorem closing_mass {a b c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ a+c) : (b-a)/b ≤ c := by
  have hb : 0 < b := by linarith
  have hc : 0 ≤ c := by linarith
  rw [div_le_iff₀ hb]
  linarith only [hbc, mul_nonneg hc (show 0 ≤ b-1 by linarith)]

theorem split_line_product (x y u v : ℝ) :
    x*y = (x-u)*y + u*(y-v) + u*v := by ring

theorem symmetric_stencil_step {k : ℝ} (hk : 0 ≤ k) :
    k * (2*(k+1))^2 ≤ (k+1)*(2*k+1)^2 := by linarith only [hk]

theorem squared_stencil_induction {k a : ℝ} (hk : 0 ≤ k) (h : a^2 ≤ 4*k) :
    (a*(2*(k+1))/(2*k+1))^2 ≤ 4*(k+1) := by
  rw [div_pow, div_le_iff₀ (by positivity), mul_pow]
  linarith only [symmetric_stencil_step hk,
    mul_le_mul_of_nonneg_right h (sq_nonneg (2*(k+1)))]

theorem no_singleton_forest {m groups links : ℕ} (h : 2*groups ≤ m)
    (he : links+groups = m) : m ≤ 2*links := by omega

theorem two_copy_scale {v b : ℝ} (hv : 0 < v) (hb : 0 < b) (s t L : ℝ) :
    t^2 * L * (√v*s^4/b^2)^2 = t^2 * L * v*s^8/b^4 := by
  rw [div_pow, mul_pow (√v), Real.sq_sqrt hv.le]
  field_simp

theorem three_costs {x y z t C : ℝ} (h : 0 < t)
    (hx : t*x ≤ C) (hy : t*y ≤ C) (hz : t*z ≤ C) :
    x+y+z ≤ 3*C/t := by
  rw [le_div_iff₀ h]
  linarith only [hx,hy,hz]

end UnifiedTheory.Audit.WilsonSparseRecordComparison
