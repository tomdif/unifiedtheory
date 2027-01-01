/-
Algebraic checks for WILSON_CORRECTED_ROTATIONS.md,
WILSON_SLOW_NEUTRAL.md and §9 of WILSON_LONG_STRIPS.md.
The integral estimates and spectral conclusions need the separate proofs.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open Finset
set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonCorrectedRotations

theorem marked_slot {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (x d : ℝ) (hx : 0 ≤ x)
    (hl : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ x)
    (h : ∑ i, p i ≤ x * d) :
    ∑ i, (p i)^2 ≤ x^2*d := by
  calc
    ∑ i, (p i)^2 ≤ ∑ i, x * p i := by
      apply sum_le_sum
      intro i _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hu i) (hl i)
    _ ≤ _ := by rw [← mul_sum, sq, mul_assoc]; exact mul_le_mul_of_nonneg_left h hx

theorem rectangle_support (l w b : ℝ) (hl : l ≤ b/16) (hw : w ≤ l/8) :
    4*(l+2*w) ≤ (5/16)*b := by linarith

theorem exponent_comparison :
    (13/25 : ℝ) < 8/15 ∧ (7/15:ℝ)*(2/7) > 1/14 ∧
    (15/14:ℝ)*(8/15)-1 = -3/7 := by norm_num

theorem weighted_neighbor (c d h k : ℝ) :
    h*c - k*d = h*(c-d) + (h-k)*d := by ring

theorem common_prefix (u v a b : ℝ) :
    u*a-v*b = (u-v)*a+v*(a-b) := by ring

theorem nested_power :
    (2*(15/14)-2-(2/7)/2 : ℝ) = 0 ∧
    ((2+8/15)*(15/14)+2/7-3 : ℝ) = 0 ∧
    (2*(15/14)+3*2/7-3 : ℝ) = 0 := by norm_num

theorem longitudinal (d q c : ℝ) (hc : 0 ≤ c)
    (h : q^2 ≤ d) : c*q^2 ≤ c*d := by
  exact mul_le_mul_of_nonneg_left h hc

theorem two_lines (r s t : ℝ) (hs : 0 < s) :
    (r^4/s^4)*s^6*(1/s^4)*(s*t)^2 = r^4*t^2 := by
  field_simp

theorem high_cancellation (z t v e m j k : ℝ)
    (h : z=t+v+e) (hd : k=m*v-j) :
    m*z-k = m*t+m*e+j := by
  rw [h,hd]
  ring

theorem cost_rescale (r s b : ℝ) (hr : 0 < r) (hb : 0 < b) :
    (r * (s/r) / b)/b = s/b^2 := by
  field_simp

theorem signed_square (x y : ℝ) :
    (x-y)^2=x^2 - 2*x*y + y^2 := by ring

theorem power_law (b : ℝ) (s r : ℝ)
    (hs : s = b^4) (hr : r=b^15) :
    r^2=(b^14)^2*b^2 ∧ r^2*s^3=(b^14)^3 ∧ r^2*b^8*s=(b^14)^3 := by
  rw [hs,hr]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem radial_derivative (x h u c : ℝ) (hp : 0 < u) (hw : u^2=1+x)
    (hc : c^2 ≤ x*h) : h/u^3 ≤ h/u - c^2/u^3 := by
  field_simp
  linarith [congrArg (fun z => h*z) hw]

theorem avoid_origin (s v d e : ℝ)
    (h : s*v ≥ d-e) (h1 : 0 < d) (h2 : 2*e ≤ d) :
    0 < s*v := by linarith

theorem phase_signal (y a z : ℝ) (hy : 1 ≤ y)
    (ha : a ≥ y/2-2*z) (hz : z ≤ 1/8) :
    (1+y^2)/32 ≤ a^2 := by
  have h : y/4 ≤ a := by linarith
  nlinarith

theorem three_directions (x y z c e l v : ℝ)
    (h : c ≤ x+y+z)
    (hx : x ≤ e+l*v) (hy : y ≤ e+l*v) (hz : z ≤ e+l*v)
    (he : 6*e ≤ c) :
    c ≤ 6*l*v := by linarith

theorem perron_weight (a b c d : ℝ)
    (ha : d ≤ a) (hb : a ≤ b+c) (hc : c ≤ d/2) :
    d/2 ≤ b := by linarith

theorem count_directions {ι : Type*} [Fintype ι] (w : ι → ℝ) (d k : ℝ)
    (hw : ∀ i, d^2/4 ≤ w i) (hu : ∑ i, w i ≤ k) :
    ∑ _ : ι, d^2/4 ≤ k :=
  le_trans (sum_le_sum fun i _ => hw i) hu

theorem winding_average (m s c : ℝ) (hm : 0 < m)
    (h : s ≤ c*m) : s/m^2 ≤ c/m := by
  field_simp
  simpa only [mul_comm c m] using h

theorem short_variance (p s v : ℝ) (hp : 1/4 ≤ p) (hs : s ≤ 1/4)
    (h : p-v = s/2) : 1/8 ≤ v := by linarith

theorem separation_scale (a c r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (h : a/s ≤ c/r) : a*r ≤ c*s :=
  (div_le_div_iff₀ hs hr).mp h

end UnifiedTheory.Audit.WilsonCorrectedRotations

