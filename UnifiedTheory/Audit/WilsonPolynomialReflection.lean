/-
  Coverage margins, changes of tick count and the scale budget of reflected surgery.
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
namespace UnifiedTheory.Audit.WilsonPolynomialReflection
open Finset
open scoped RealInnerProductSpace

theorem anchor_reached (r w t u v : ℝ)
    (hr : 64 ≤ r) (ht : t ≤ r*w + 3) (hu : u ≤ t + 1/2)
    (hv : v ≤ u + r/16) : v ≤ r*w + r/8 := by linarith

theorem persists (k : ℕ) (hk : k ≤ 64) :
    (1/2:ℝ) + k*(5/10000) < 60/100 := by
  have h : (k:ℝ) ≤ 64 := by exact_mod_cast hk
  linarith

theorem support_inside (r d : ℝ) (hr : 64 ≤ r) (hd : d ≤ r/8) :
    d+2 < r/4 := by linarith

theorem read_radii (u v : ℝ) (hu : u ≤ 1/10000) (hv : v ≤ 1/10000) :
    7/8+u < 92/100 ∧ 60/100 < 5/8-u ∧ 2*u+v < 5/10000 := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem collar_gap (d r e : ℝ)
    (hd : d ≤ 92/100) (hr : 64 ≤ r) (he : e ≤ 1) :
    r/8 + d + 2*e < r/4 := by linarith

theorem aspect_budgets (d : ℝ) (hd : 0 ≤ d) :
    d+10 < 64*(d+1)/2 ∧ d+14 < 64*(d+1) ∧
       64*(d+1)+1+d = 65*(d+1) := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem exponent_budget (b e : ℝ) (he : e < 1+1/(4*b)) (hb : 0 < b) :
    b*e < b + 1/4 := by
  have q := mul_lt_mul_of_pos_left he hb
  calc
    b*e < b*(1+1/(4*b)) := q
    _ = b + 1/4 := by field_simp

theorem convex_recovery (x y u M l : ℝ)
    (hl : 0 ≤ l) (hk : l < 1) (hu : u ≤ M)
    (hc : x ≤ (1-l)*y + l*u) :
    (x-l*M)/(1-l) ≤ y := by
  rw [div_le_iff₀ (by linarith)]
  linarith only [hc,mul_le_mul_of_nonneg_left hu hl]

theorem identity_bit (j k t A : ℝ)
    (ht : 1 ≤ t) (ha : A ≤ k/t) (hp : 0 ≤ A)
    (hj : k ≤ 8*j) : A/8 ≤ j := by
  rw [le_div_iff₀ (by linarith)] at ha
  nlinarith

theorem midpoint_enough (P B Q : ℝ)
    (hp : P ≤ B*Q) (hb : 0 < B) :
    P/(2*B) ≤ Q/2 := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem mesh_tolerance (A B T q : ℝ)
    (h : A+B ≤ q) (hg : q ≤ T/10^12) :
    -T/10^12 ≤ -A-B := by linarith

end UnifiedTheory.Audit.WilsonPolynomialReflection
