/-
  Scalar deductions for an additive gauge example and a resolvent test.
  This file does not reason about a continuum construction.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonGaugeNetworkTest

theorem diagonal_time (a b c : ℝ) :
    (1+a)+(1-a)+(1+b)+(1-b)+(1+c)+(1-c) = 6 := by ring

theorem diagonal_space (a b c : ℝ) :
    2*(1+a)+(1-(a+b)/2)+(1-(a-b)/2)
       +(1-(a+c)/2)+(1-(a-c)/2) = 6 := by ring

theorem sparse_gap (d : ℝ) (h : d ≤ 1/4) :
    3/8 ≤ 1-3*((1+d)/6) := by linarith

theorem residual_diagonal (t : ℝ) :
    (1-2*t+t)/2 = (1-t)/2 := by ring

theorem residual_independent (t : ℝ) :
    (1-2*t+t^2)/2 = (1-t)^2/2 := by ring

theorem trial_square (a q : ℝ) (ha : a ≠ 0) :
    2*q-q^2/a = a-(q-a)^2/a := by
  apply (mul_left_inj' ha).mp
  simp only [sub_mul, div_mul_cancel₀ _ ha]
  ring

theorem alternating_gradient (x d s : ℝ) :
    (-(x+1)^2+d*s*(x+1))-(-x^2-d*s*x) =
        (1-d*s)*(-(x+1)^2+x^2) := by ring

theorem alternating_cost (d : ℝ) :
    ((1+d)*(1-d)^2+(1-d)*(1+d)^2)/2 = 1-d^2 := by ring

theorem paired_difference (x : ℝ) :
    (2*(x+1)+1)^2 - (2*x+1)^2 = 8*(x+1) := by ring

theorem response_gain (d : ℝ) :
    4*(1-1/4-(1-d^2)/4)-2 = d^2 := by ring

theorem response_deficit (x y t d e : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x ≤ 1+e) (hy : 2+d^2-e ≤ 4*y) :
    t*d^2-e ≤ 1+t*(x-3+4*y)-x := by
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'),
            mul_le_mul_of_nonneg_left hy ht]

theorem mixed_cost_order (w l a : ℝ) (h : 0 ≤ w) (hl : l^3 ≤ a) :
    w*l^3 ≤ w*a := mul_le_mul_of_nonneg_left hl h

theorem projection_loss (a b c r s : ℝ) (h : a = c+r) :
    a - s*(b-a) = c - s*(b-c) + (1+s)*r := by rw [h]; ring

theorem spectral_multiplier (x l : ℝ) (hx : 0 ≤ x) :
    (1-1/(1+x))^2-l*(1/(1+x)-(1/(1+x))^2) =
        x*(x-l)*(1/(1+x))^2 := by
  have h : 1+x ≠ 0 := by linarith
  field_simp
  ring

end UnifiedTheory.Audit.WilsonGaugeNetworkTest
