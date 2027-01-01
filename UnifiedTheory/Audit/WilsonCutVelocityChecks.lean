/-
  Some finite scalar and summation steps in the cut velocity argument.
  Assumptions on the transfer and conditional laws and the physical limits
  are separate from these deductions.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonCutVelocityChecks

theorem inserted_lengths (a c i j : ℤ) :
    (i+1)+(a-i+c-1-j)+j = a+c ∧
    i+(a-i+c-1-j+1)+j = a+c ∧
    (i+1)+1+(a-i+c-1-j+1)+j = a+c+2 := by
  constructor
  · ring
  constructor <;> ring

theorem forward_backward (p q r : ℝ) : (p-r)-(q-r) = p-q := by ring

theorem entropy_normalization (a b c d x y : ℝ) (h : y ≤ x) :
    (a+b-x)-(c+d-y) ≤ (a-c)+(b-d) := by linarith

theorem root_triangle (a b c d : ℝ) (ha : a ≤ b+c)
    (hb : b ≤ d) (hc : c ≤ d) : a ≤ 2*d := by linarith

theorem swap_identity (u v g : ℝ) :
    u^2*g+v^2*(-g) = (u-v)*((u+v)*g) := by ring

theorem root_weight (u v g : ℝ) :
    ((u+v)*g)^2 ≤ 2*(u^2*g^2+v^2*g^2) := by
  nlinarith [sq_nonneg (u*g-v*g)]

theorem swap_schwarz (d e g j : ℝ) (hd : 0 ≤ d)
    (he : e ≤ 4*j) (h : (2*g)^2 ≤ d*e) : g^2 ≤ d*j := by
  nlinarith [mul_le_mul_of_nonneg_left he hd]

theorem orthogonal (x y z : ℝ) :
    (x-z)^2 = (x-y)^2 + (y-z)^2 + 2*(x-y)*(y-z) := by ring

theorem martingale_sum (u v : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, v i ≤ u (i+1)-u i) :
    (∑ i ∈ range n, v i) ≤ u n-u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [h n]

theorem velocity (a e d b u c : ℝ)
    (hu : 0 ≤ u) (hc : 0 ≤ c)
    (he : 0 ≤ e)
    (h : a^2 ≤ e*d) (hv : b^2*d ≤ u^2+c^2) :
    b^2*a^2 ≤ e*(u+c)^2 := by
  have hp := mul_le_mul_of_nonneg_left h (sq_nonneg b)
  have hz : b^2*d ≤ (u+c)^2 := by nlinarith [mul_nonneg hu hc]
  nlinarith [mul_le_mul_of_nonneg_left hz he]

theorem common_subtraction (a b c f : ℝ) :
    a*f - b*f = (a-c)*f-(b-c)*f := by ring

theorem grid_norm (a b d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h : a^2 ≤ b^2+4*d^2) : a ≤ b+2*d := by
  nlinarith [mul_nonneg hb hd]

theorem endpoint_step (w x d v m : ℝ) (hm : 0 < m)
    (hw : w ≤ x+d) (hv : m*v ≤ (m-1)*x+w) :
    v ≤ x+d/m := by
  field_simp
  linarith

theorem endpoint_sum (u v : ℕ → ℝ) (n : ℕ) (m : ℝ)
    (h0 : u 0 = 0) (h : ∀ i, u (i+1) ≤ u i+v i/m) :
    u n ≤ ∑ i ∈ range n, v i/m := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [sum_range_succ]
    linarith [h n]

theorem stopped_total (left center right b x y u m t : ℝ)
    (hl : left ≤ 2*x+b*t/m) (hr : right ≤ 2*x+b*t/m)
    (hc : center ≤ 2*y+b*m) (hu : u ≤ left+center+right) :
    u ≤ 2*y+4*x+b*(m+2*t/m) := by
  rw [show b*(m+2*t/m) = b*m+2*(b*t/m) by ring]
  linarith

theorem prefix_absorption (P T x y c : ℝ) (hp : 0 < P)
    (hx : x ≤ P⁻¹*P⁻¹+T*y) (hc : 0 ≤ c) :
    c*P*x ≤ c/P+c*P*T*y := by
  have h := mul_le_mul_of_nonneg_left hx (mul_nonneg hc hp.le)
  calc
    c*P*x ≤ c*P*(P⁻¹*P⁻¹+T*y) := h
    _ = c/P+c*P*T*y := by field_simp

theorem difference_test (q x : ℝ) (h : x ≤ q) (hu : x ≤ 1) :
    x-x^2-q*(1-x) ≤ 0 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

theorem band_test (x d e : ℝ) (h : d ≤ x) (hu : e ≤ 1-x)
    (hd : 0 ≤ d) (he : 0 ≤ e) (n : ℕ) :
    d^n*e ≤ x^n*(1-x) :=
  mul_le_mul (pow_le_pow_left₀ hd h n) hu he (pow_nonneg (hd.trans h) n)

end UnifiedTheory.Audit.WilsonCutVelocityChecks
