/-
  Algebra for the overlapping conditional Wilson update comparison.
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
namespace UnifiedTheory.Audit.WilsonOverlapRateChecks
open Finset
open scoped RealInnerProductSpace


theorem norm_completion (a b : ℝ) (h : b^2=1-a) :
    a+b^2=1 := by linarith

theorem split_inner {ι : Type} (s : Finset ι) (p q : ι → ℝ)
    (hp : ∑ i ∈ s, (p i)^2=1) (hq : ∑ i ∈ s, (q i)^2=1) :
    ∑ i ∈ s, p i*q i=1-(∑ i ∈ s, (p i-q i)^2)/2 := by
  have h : (∑ i ∈ s, (p i-q i)^2)=
      (∑ i ∈ s, (p i)^2)+(∑ i ∈ s, (q i)^2)-2*∑ i ∈ s, p i*q i := by
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  linarith

theorem edge_cost (x y : ℝ) : x*y ≤ (x^2+y^2)/2 := by
  nlinarith [sq_nonneg (x-y)]

theorem product_norm (a b : ℝ) (h : a+b=1) :
    a^2+b^2=1-2*a*b := by
  nlinarith [congrArg (fun t : ℝ => t^2) h]

theorem completion_derivative (a s c : ℝ) (ha : 0 ≤ a)
    (hua : a ≤ 1) :
    a^2*s^2*c^2 ≤ 2*a*c^2*(1-a*(1-s^2/2)) := by
  have hp : 0 ≤ 2*a*c^2*(1-a) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hua)
  linarith

theorem gradient_sum (a s c : ℝ) (h : s^2+c^2=1) :
    2*a*s^2+2*a*c^2=2*a := by
  rw [← mul_add,h,mul_one]

theorem sparse_constant (p : ℝ) : 8/2*(p^2/2)=2*p^2 := by ring

theorem kinetic_error (x y r : ℝ) (hr : 0 ≤ r)
    (h : x^2 ≤ y*x+r^2) : x ≤ y+r ∨ x ≤ r := by
  by_cases hx : x ≤ r
  · exact Or.inr hx
  left
  by_contra! he
  have h₁ : 0 < (x-y-r)*x := mul_pos (by linarith) (by linarith)
  nlinarith [mul_nonneg hr (show 0 ≤ x-r by linarith)]

theorem split_cost (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    1+2*a*b*(1/(3*a*b))=1+(2:ℝ)/3 := by field_simp

theorem absorb_root (a b z e : ℝ) (h : z ≤ a*b+e) (hz : a^2=z) :
    z ≤ b^2+2*e := by
  nlinarith [sq_nonneg (a-b)]

theorem dissipation (e n c d : ℝ) (hc : 0 < c)
    (hd : 0 ≤ d) (hn : 0 ≤ n) (h : e^2 ≤ (c*e+d)*n) :
    e/c-d/c^2 ≤ n := by
  have hc2 : 0 < c^2 := by positivity
  rw [sub_le_iff_le_add, div_le_iff₀ hc]
  have hx : e*c ≤ n*c^2+d := by
    by_contra! hec
    have hs : 0 < c*e+d := by nlinarith [mul_nonneg hn hc2.le]
    have hl := mul_lt_mul_of_pos_left hec hs
    have hh := mul_le_mul_of_nonneg_left h hc2.le
    nlinarith [sq_nonneg d]
  apply le_of_mul_le_mul_right _ hc
  field_simp
  nlinarith

theorem multiplicity (a b r : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : b ≤ 2) :
    r^2*a*b^3 ≤ 16*r^2 := by
  have hp : b^3 ≤ 8 := by
    have ht : 0 ≤ (2-b)*((b+1)^2+3) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hz : a*b^3 ≤ 16 := by nlinarith [mul_le_mul_of_nonneg_left hp ha]
  nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg r)]

theorem half_energy (e a b : ℝ) (h : e ≤ a+b) (h' : 0 ≤ b) :
    e-b ≤ a ∧ e ≤ a+2*b := by constructor <;> linarith

theorem n32_multiplicity : (16:ℝ)*(3/65)^2=144/4225 := by norm_num

theorem n32_widest : (64:ℝ)/1089 < 5877/100000 := by norm_num

theorem n32_obstruction : (5877:ℝ)/100000 < 62415/1000000 := by norm_num

end UnifiedTheory.Audit.WilsonOverlapRateChecks
