/-
  Exact finite parity sums and midpoint bounds for even folded convolutions.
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
namespace UnifiedTheory.Audit.WilsonEvenFoldDefect
open Finset
open scoped RealInnerProductSpace


theorem one_character (x sign : ℝ) (h : sign^2=1) :
    (sign*x)^2 = sign*x^2 + 2*((1-sign)/2*x^2) := by
  rw [mul_pow, h]
  ring

theorem finite_characters {ι : Type*} (s : Finset ι) (x sign : ι → ℝ)
    (h : ∀ i ∈ s, (sign i)^2 = 1) :
    ∑ i ∈ s, (sign i*x i)^2 =
      (∑ i ∈ s, sign i*(x i)^2) + 2*∑ i ∈ s, (1-sign i)/2*(x i)^2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => one_character (x i) (sign i) (h i hi)

theorem restores_tail (a b e : ℝ) (he : |b| ≤ e) (ha : |a| ≤ 1) :
    |(a+b)^2-a^2| ≤ 2*e+e^2 := by
  rw [show (a+b)^2-a^2 = 2*a*b+b^2 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num), abs_pow]
  have h : 0 ≤ e := (abs_nonneg b).trans he
  nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg b), abs_nonneg b]

theorem weighted_square (a b c l r : ℝ) (hr : l*r=1) (h : b^2 ≤ a*c) :
    (l*a-r*c)^2 ≤ l^2*a^2+r^2*c^2-2*b^2 := by
  linarith only [congrArg (fun v => v*a*c) hr, h]

theorem sum_square {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (l r : ℝ)
    (hl : l*r=1) (h : ∀ i ∈ s, b i ^ 2 ≤ a i*c i) :
    ∑ i ∈ s, (l*a i-r*c i)^2 ≤
      l^2 * (∑ i ∈ s, a i ^ 2) + r^2 * (∑ i ∈ s, c i ^ 2) -
      2 * (∑ i ∈ s, b i ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i hi =>
    weighted_square (a i) (b i) (c i) l r hl (h i hi)

def defect (u v a b c : ℝ) := u*a+v*c-2*b

theorem exponential_cancels (u v a : ℝ) (hu : u*v=1) :
    defect u v (a*v) a (a*u)=0 := by
  unfold defect
  linarith only [congrArg (fun z => a*z) hu]

theorem difference_decomposes (u v a b c d e f r s t : ℝ) :
    defect u v (a+2*d+r) (b+2*e+s) (c+2*f+t) =
    defect u v a b c + 2*defect u v d e f + defect u v r s t := by
  unfold defect
  ring

theorem ignore_mid_odd (u v a b c e : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : a ≤ e) (hc : c ≤ e) (hb : 0 ≤ b) :
    defect u v a b c ≤ (u+v)*e := by
  unfold defect
  nlinarith

theorem symmetric_tolerance (u v a b c e : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : |a| ≤ e) (hc : |c| ≤ e) (hb : |b| ≤ e) :
    defect u v a b c ≤ (u+v+2)*e := by
  rw [abs_le] at ha hb hc
  unfold defect
  nlinarith

theorem average_defect {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ)*∑ i ∈ s, (f i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simpa using h

theorem transport_odd (δ H : ℝ) (h : H ≤ δ/5) :
    δ ≤ 1/5*(6*δ)-H := by linarith

theorem transport_zero (δ H : ℝ) (h : H ≤ δ) :
    19*δ ≤ 1/5*(100*δ)-H := by linarith

theorem monotone_ratio (h₁ h₃ B : ℝ) (hb : 0 < B)
    (h : 3*B/4*h₃ ≤ B/4*h₁) :
    3*h₃ ≤ h₁ := by
  apply le_of_mul_le_mul_left _ hb
  linarith

theorem upper_cost (a b t e : ℝ) (ht : 0 ≤ t)
    (ha : 3*b ≤ a) (h : t*a-t*b ≤ e) :
    2*t*b ≤ e := by nlinarith

end UnifiedTheory.Audit.WilsonEvenFoldDefect

