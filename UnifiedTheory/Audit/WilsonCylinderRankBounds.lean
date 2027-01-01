/-
  Cylinder precision and row modulation identities.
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
namespace UnifiedTheory.Audit.WilsonCylinderRankBounds
open Finset
open scoped RealInnerProductSpace


variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weighted_pair (u : ι → E) (a b : ι → ℝ) :
    ∑ i, ∑ j, a i * b j * ⟪u i, u j⟫ =
      ⟪∑ i, a i • u i, ∑ j, b j • u j⟫ := by
  rw [sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

theorem pair_zero (u : ι → E) (a : ι → ℝ) (h : ∑ i, u i = 0) :
    ∑ i, ∑ j, a i * ⟪u i, u j⟫ = 0 := by
  simp only [← Finset.mul_sum, ← inner_sum, h, inner_zero_right, mul_zero, sum_const_zero]

theorem residual_square (u : ι → E) (a : ι → ℝ) (h : ∑ i, u i = 0) :
    ∑ i, ∑ j, (-(a i - a j)^2 / 2) * ⟪u i, u j⟫ =
      ‖∑ i, a i • u i‖ ^ 2 := by
  have h₂ : (∑ i, ∑ j, (a j ^ 2) * ⟪u i, u j⟫) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← sum_inner, h, inner_zero_left, mul_zero, sum_const_zero]
  calc
    _ = ∑ i, ∑ j, (a i * a j * ⟪u i, u j⟫ -
           ((a i ^ 2) * ⟪u i, u j⟫ + (a j ^ 2) * ⟪u i, u j⟫) / 2) := by
           refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
           ring
    _ = _ := by
      simp only [sum_sub_distrib, ← sum_div, sum_add_distrib]
      rw [pair_zero u (fun i => a i ^ 2) h, h₂, weighted_pair, real_inner_self_eq_norm_sq]
      ring

theorem hessian_pair (c d H R N : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hN : 0 ≤ N) (hH : -R ≤ H) :
    -(c * d * (N + H)) ≤ c*d*R := by
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem incidence_bound (x y t p : ℝ)
    (ht : t ^ 2 = (p - 1) * (p + 1)) (hp : 1 < p) :
    2 * (x^2 + t*x*y) ≤ (1+p) * (x^2 + y^2) := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 + p by linarith)
  nlinarith only [sq_nonneg (t*x-(1+p)*y), congrArg (fun z : ℝ => z*x^2) ht]

theorem dual_row (r u : ℝ) :
    (1+r^2)*(r*u) - r*u - r*(r^2*u) = 0 := by ring

theorem dual_diagonal (r : ℝ) :
    (1+r^2) - r*r - r*r = 1-r^2 := by ring

theorem dual_ends (r : ℝ) (hr : 0 < r) (h : r < 1) :
    (1-r)/(1-r^2) = 1/(1+r) := by
  have h₁ : 0 < 1-r^2 := by nlinarith
  have h₂ : 0 < 1+r := by linarith
  field_simp
  ring

theorem path_ratio (r n : ℝ) (hr : 0 < r) (hr' : r < 1) (hn : 1 < n) :
    ((n*(1-r)+2*r)/(1+r))/(2*r*(n-1)/(1-r^2)) =
      (1-r)^2/(2*r) + (1-r^2)/(2*r*(n-1)) := by
  have h₁ : 0 < 1-r^2 := by nlinarith
  have h₂ : 0 < n-1 := by linarith
  field_simp
  ring

theorem endpoint_correction (r n : ℝ) (hr : 0 < r) (hr' : r < 1) (hn : 1 < n) :
    0 < (1-r^2)/(2*r*(n-1)) := by
  have h₁ : 0 < 1-r^2 := by nlinarith
  have h₂ : 0 < n-1 := by linarith
  positivity

theorem sine_numerator (r c x y : ℝ) :
    ((1+r^2)*x - r^2*y - 2*r*c*x) + r^2*y =
    2*r*x*((1+r^2)/(2*r)-c) ∨ r = 0 := by
  by_cases h : r = 0
  · exact Or.inr h
  left
  field_simp
  ring

theorem stationary_pair_equality (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    r/(1-r^2)*((1-r)/r) = 1/(1+r) := by
  have h₁ : 0 < 1-r^2 := by nlinarith
  field_simp
  ring

theorem frequency_average (a c d t : ℝ) :
    ((a-(c*(1-d)-t))+(a-(c*(1-d)+t)))/2 - (a-c) = d*c := by ring

theorem inverse_cut (a c j g : ℝ) (hc : 0 < c) (hj : 0 < j)
    (h : j*(a/c-1) < g) :
    a-c < (g/j)*c := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hj]
  have h' := mul_lt_mul_of_pos_right h hc
  field_simp at h'
  nlinarith only [h']

theorem strict_count_rayleigh (F M J E G : ℝ)
    (hJ : 0 < J) (hG : 0 < G)
    (h : J * F < G * M) (ht : M ≤ J * E) :
    F/G < E := by
  rw [div_lt_iff₀ hG]
  apply lt_of_mul_lt_mul_left _ hJ.le
  nlinarith only [h, mul_le_mul_of_nonneg_left ht hG.le]

end UnifiedTheory.Audit.WilsonCylinderRankBounds

