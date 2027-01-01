/-
  Orthogonal projections, row averages and small balls for antisymmetric observations.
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
namespace UnifiedTheory.Audit.WilsonSkewSmallBalls
open Finset
open scoped RealInnerProductSpace


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem difference_projection (x y z : H) :
    2*(⟪x, y⟫ - ⟪x, z⟫) ≤ ‖x‖^2 + ‖y‖^2 + ‖z‖^2 - 2*⟪y,z⟫ := by
  have h := sq_nonneg ‖x - (y-z)‖
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right] at h
  linarith

theorem paired_mean {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → H) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪x i, x j⟫ =
       ‖∑ i ∈ s, w i • x i‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]

theorem swap_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (m : ι → H)
    (v : ι → ι → H) (h : ∀ i j, v j i = - v i j) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪v i j, m i⟫ =
      - ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪v i j, m j⟫ := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [h i j, inner_neg_left]
  ring

theorem conditional_pairing {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (m : ι → H) (v : ι → ι → H)
    (hm : ∀ j, ∑ i ∈ s, w i • v i j = m j) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪v i j, m j⟫ =
      ∑ j ∈ s, w j * ‖m j‖^2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (fun z => ⟪z,m j⟫) (hm j)
  dsimp at h
  rw [sum_inner,real_inner_self_eq_norm_sq] at h
  simp_rw [real_inner_smul_left] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem half_mass (m c v : ℝ) (h : 2*(m-(-m)) ≤ v + m+m - 2*c)
    (hc : 0 ≤ c) (hv : v ≤ 1) :
    m ≤ 1/2 := by linarith

theorem restricted_mean (x p a : ℝ) (h : x ≤ (1-p) + p*a) (ha : a ≤ 1/2)
    (hp : 0 ≤ p) : x ≤ 1-p/2 := by nlinarith

theorem small_ball (h m : H) (p z : ℝ) (h₁ : ‖h‖ ≤ 1)
    (hm : ‖m‖^2 ≤ 1-p/2) (hz : 1-z ≤ ⟪h,m⟫) :
    p ≤ 4*z := by
  have h2 := (real_inner_le_norm h m).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg m))
  nlinarith [sq_nonneg (1-‖m‖)]

theorem schur_pair (w a b : ℝ) (hw : 0 ≤ w) :
    w*a*b ≤ (w*a^2+w*b^2)/2 := by
  nlinarith [mul_nonneg hw (sq_nonneg (a-b))]

theorem row_angle (x y : H) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    0 ≤ 1-⟪x,y⟫ := by
  nlinarith [norm_nonneg x,norm_nonneg y,real_inner_le_norm x y]

end UnifiedTheory.Audit.WilsonSkewSmallBalls
