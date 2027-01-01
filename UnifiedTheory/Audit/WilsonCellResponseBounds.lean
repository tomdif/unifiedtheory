/-
  Autocorrelation, costs and moment bounds for the 24-cell patch.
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
namespace UnifiedTheory.Audit.WilsonCellResponseBounds
open Finset
open scoped RealInnerProductSpace


theorem opposite_pair (M c d : ℝ) (hm : 0 ≤ 4*M-8*c+4*d)
    (hd : d ≤ M) (x y : ℝ) :
    c*(x+y)^2 ≤ M*(x^2+y^2)+2*d*x*y := by
  nlinarith [mul_nonneg hm (sq_nonneg (x+y)),
    mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (x-y))]

theorem crossing_upper (u a b c z : ℝ) (h : a+b ≤ u+c)
    (h' : z ≤ b) : a ≤ u+c-z := by
  linarith

theorem reflection_pair (a b c d : ℝ) (ha : b ≤ a) (hc : d ≤ c) :
    a*d+b*c ≤ a*c+b*d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]

theorem first_ball_exit (p q : ℝ)
    (he : p = 1+q) (hr : 24*q=24+p+8*q) :
    p = 8/3 ∧ q = 5/3 := by
  constructor <;> linarith

theorem first_ball_table :
    (8/3:ℝ)+24*(5/3) = 128/3 ∧
    (8/3:ℝ)^2 + 24*(5/3)^2 - 128/3 = 280/9 ∧
    (((128/3:ℝ)^2/25-128/3)/(280/9)) = 848/875 := by
  norm_num

theorem variance_test (x e s b k v m g z : ℝ)
    (hx : x ≤ m*g + s*e) (hk : v ≤ k*e+z)
    (hl : 2*b*s*e-b^2*v ≤ x) :
    (2*b*s-b^2*k-s)*e ≤ m*g + b^2*z := by
  nlinarith only [hx, hl, mul_le_mul_of_nonneg_left hk (sq_nonneg b)]

theorem variance_value (s k : ℝ) (hk : k ≠ 0) :
    2*(s/k)*s-(s/k)^2*k-s = s^2/k-s := by
  field_simp
  ring

theorem variance_margin (s k : ℝ) (hk : 0 < k) (hs : k < s) :
    0 < s^2/k-s := by
  rw [sub_pos, lt_div_iff₀ hk]
  nlinarith

theorem resolvent_line (x : ℝ) (h : 0 ≤ x) :
    3*x - 4*x/(1+x) ≤ x^2 := by
  rw [sub_le_comm, le_div_iff₀ (by linarith : 0 < 1+x)]
  nlinarith [mul_nonneg h (sq_nonneg (x-1))]

theorem response_test (x e s k v m g z : ℝ)
    (hx : x ≤ m*g+s*e) (hk : v ≤ k*e+z)
    (hl : 3*s*e-4*v ≤ x) :
    (2*s-4*k)*e ≤ m*g+4*z := by
  linarith

theorem signed_test (x e s k m g z : ℝ)
    (hx : x ≤ m*g+s*e) (hk : 2*s*e-x ≤ k*e+z) :
    (s-k)*e ≤ m*g+z := by
  linarith

theorem stochastic_zero (s x : ℝ) :
    4*s*x ≤ (1+s*x)^2 := by
  nlinarith [sq_nonneg (1-s*x)]

theorem orthogonal_budget (a b r s m e : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : a ≤ m) (hb : b ≤ m) (hm : 0 ≤ m) (he : r+s ≤ e) :
    a*r+b*s ≤ m*e := by
  nlinarith [mul_le_mul_of_nonneg_right ha hr,
    mul_le_mul_of_nonneg_right hb hs, mul_le_mul_of_nonneg_left he hm]

theorem exponent_choice (c u : ℝ) (h : 0 ≤ u) (hu : u ≤ 1) (hc : 6*u^2 ≤ c) :
    12*u^2 ≤ 2*c ∧ ((1+u)^2-1)^2 ≤ 2*c := by
  have h1 : (1+u)^2-1 ≤ 3*u := by nlinarith
  have h2 : 0 ≤ (1+u)^2-1 := by nlinarith
  constructor
  · linarith
  · nlinarith [sq_le_sq₀ h2 (by linarith : 0 ≤ 3*u) |>.mpr h1]

theorem partition_loss (x : ℝ) :
    1-x^2 ≤ 2-2*x := by
  nlinarith [sq_nonneg (x-1)]

theorem normalized_pair (x y c : ℝ) :
    x^2 + y^2 - 2*x*y*c = (x-y)^2+x*y*(2-2*c) := by
  ring

theorem partition_cost (v e g b : ℝ) (hv : 0 < v) (he : 0 ≤ e)
    (hg : g ≤ b*v) (h : v^2 ≤ (v+g)*e) :
    v ≤ (1+b)*e := by
  apply le_of_mul_le_mul_left _ hv
  nlinarith only [h, mul_le_mul_of_nonneg_right hg he]

theorem product_control (x u : ℝ) (hx : u ≤ x) (hu : 0 ≤ u) :
    x/(1+x) ≤ x/(1+u) := by
  have h : 0 ≤ x := by linarith
  exact div_le_div_of_nonneg_left h (by linarith) (by linarith)

theorem padded_check :
    (18:ℝ)*32^2*68=1253376 ∧ (1+1253376/2506752:ℝ)*14449 < 22507 := by
  norm_num

theorem diffusion_price (b : ℝ) (h : b < 3/14) :
    0 < 1-14*b/3 ∧ (3-14*b)/(3-14*b+14*b)=1-14*b/3 := by
  rw [sub_add_cancel]
  constructor
  · linarith
  · ring

end UnifiedTheory.Audit.WilsonCellResponseBounds
