/-
  Projection under exchange, sphere coefficients and response arithmetic.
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
namespace UnifiedTheory.Audit.WilsonSymmetricColorBounds
open Finset
open scoped RealInnerProductSpace

theorem sum_exchange {ι : Type*} [Fintype ι]
    (M K : ι → ι → ℝ) (hs : ∀ i j, M i j = M j i) :
    (∑ i, ∑ j, M i j * ((K i j + K j i)/2)) = ∑ i, ∑ j, M i j * K i j := by
  have h : (∑ i, ∑ j, M i j * K j i) = ∑ i, ∑ j, M i j * K i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  calc
    _ = ((∑ i, ∑ j, M i j * K i j) + ∑ i, ∑ j, M i j * K j i) / 2 := by
      rw [← sum_add_distrib, sum_div]
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h]; ring

theorem exchange_remainder (a b : ℝ) :
    a^2+b^2 = 2*((a+b)/2)^2+(a-b)^2/2 := by ring

theorem tilted_potential (r t : ℝ) :
    let a := (2-t)/6
    2+r*t-3*r*a*t+(r^2*a*(1-a)-r/6)*(1-t^2) =
    2+r*t^2/2+(r^2*a*(1-a)-r/6)*(1-t^2) := by dsimp; ring

theorem tilted_pole (a : ℝ) (ha : 1/6 ≤ a) (hb : a ≤ 1/2) :
    5/36 ≤ a*(1-a) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem tilted_lower (r a t : ℝ) (hr : 5 ≤ r)
    (ha : 5/36 ≤ a*(1-a)) (ht : t^2 ≤ 1) :
    r/2 ≤ 2+r*t^2/2+(r^2*a*(1-a)-r/6)*(1-t^2) := by
  have hh : r/2 ≤ r^2*a*(1-a)-r/6 := by
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg r),mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hr)]
  nlinarith [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht)]

theorem sphere_average (n p : ℝ) (h : 4*p = n) (t : ℝ) :
    p*(1+3*t^2)+(n-p)*(1+t)^2/2 = n*(1/2 + (1+3*t)^2/8) := by
  rw [← h]
  ring

theorem minimum_sphere (t : ℝ) :
    1/2 ≤ 5/8 + 3*t/4 + 9*t^2/8 := by nlinarith [sq_nonneg (1+3*t)]

theorem minimum_parameter (t : ℝ) :
    5/8 + 3*t/4 + 9*t^2/8 = 1/2 ↔ t = -1/3 := by
  constructor
  · intro h
    have z : (1+3*t)^2=0 := by linarith
    have e := sq_eq_zero_iff.mp z
    linarith
  · rintro rfl
    norm_num

theorem near_orthogonal (a b : ℝ) :
    ((a+b)/2)^2+((a-b)/2)^2=(a^2+b^2)/2 := by ring

theorem average_agreement (t : ℝ) (ht : t = -1/3) :
    (1+3*t^2)/4 + 3*(1+t)^2/8 = 1/2 := by rw [ht]; norm_num

theorem logarithmic_budget (B L A c : ℝ)
    (hc : 0 < c) (hb : 0 < B) (hl : 0 < L)
    (h : 64 ≤ 6*B*A*(8*c/L)) : 4*L/(3*c*B) ≤ A := by
  rw [div_le_iff₀ (by positivity : 0 < 3*c*B)]
  rw [← mul_div_assoc, le_div_iff₀ hl] at h
  nlinarith

theorem lost_fraction (a b c p : ℝ) :
    4*(b-a)*p/3+4*(c-b)*p/3=4*(c-a)*p/3 := by ring

theorem endpoint (r : ℝ) :
    (1-3/10)*(4*(1/2)*r/3) = 7*r/15 := by ring

theorem disjoint_bonus (v p r h : ℝ) :
    (1-h)*(2*r/3+2*(v-1/2)*r*p/3) =
    (1-h)*r*(2+(2*v-1)*p)/3 := by ring

theorem absorption (G D F B : ℝ) 
    (h : G ≤ 6*B*F+G/2+2*D) : G ≤ 12*B*F+4*D := by linarith

end UnifiedTheory.Audit.WilsonSymmetricColorBounds

