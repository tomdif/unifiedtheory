/-
  Scalar parts of the tilted interval estimate.  The sliding sums,
  applicability to Wilson histories and field passage are analytic.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonBridgeWeightChecks

def ch (x : ℝ) := (x+1/x)/2
def sh (x : ℝ) := (x-1/x)/2

theorem parabolic (i n : ℝ) :
    i*(n+1-i) - (i-1)*(n+2-i)/2 - (i+1)*(n-i)/2 = 1 := by ring

theorem general_recurrence (i a t v : ℝ) (ht : t ≠ 0) :
    (i-a*(v-1))*(t+1)
    - t*(i-1-a*(v/t-1)) - (i+1-a*(v*t-1))
    = t-1 := by
  field_simp
  ring

theorem shifted (r x : ℝ) (hr : 0 < r) (hx : 0 < x) :
    (r^2/(r^2+1))/x + (1/(r^2+1))*x = ch (r/x) / ch r := by
  unfold ch
  field_simp

theorem mass_rate (r x : ℝ) (hr : 0 < r) (hx : 0 < x) :
    1 - ch x * (ch (r/x) / ch r) = sh x * sh (r/x) / ch r := by
  unfold ch sh
  field_simp
  ring

theorem sh_pos (x : ℝ) (h : 1 < x) : 0 < sh x := by
  have h0 : 0 < x := by linarith
  have hl : 1/x < x := by rw [div_lt_iff₀ h0]; nlinarith
  unfold sh
  linarith

theorem strict_mass_rate (r x : ℝ) (h : 1 < x) (hx : x < r) :
    0 < 1 - ch x * (ch (r/x) / ch r) := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < r := by linarith
  rw [mass_rate r x h1 h0]
  have h2 := sh_pos x h
  have h3 := sh_pos (r/x) (by rw [lt_div_iff₀ h0]; linarith)
  have h4 : 0 < ch r := by unfold ch; positivity
  positivity

theorem far_terms (a u b v z : ℝ)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hz : 0 ≤ z) (hb : a ≤ b) (hv : u ≤ v) :
    u*a*z ≤ v*b*z :=
  mul_le_mul_of_nonneg_right (mul_le_mul hv hb ha (by linarith)) hz

theorem tilted_estimate (A B C E d z f g h k : ℝ)
    (hC : 0 < C) (hk : 0 ≤ k)
    (he : (A-B)*E+2*C*z+f ≥ -d)
    (hf : k*f ≤ C*g) (hh : h = E + 2*k*z + g) :
    (1-k*((A-B)/C))*E-(k/C)*d ≤ h := by
  have hmul := mul_le_mul_of_nonneg_left he hk
  rw [show (1-k*((A-B)/C))*E-(k/C)*d = (C*E-k*((A-B)*E)-k*d)/C by
    field_simp]
  rw [div_le_iff₀ hC, hh]
  linarith

theorem two_rounds (S e x y : ℝ) (hs : 0 < S) :
    x-e ≤ y ↔
    4*x/S - 2*y/S^2 ≤ (2-1/S)*(2*x/S) + 2*e/S^2 := by
  field_simp
  constructor <;> intro h <;> linarith

theorem projection_tangent (u v a : ℝ) :
    2*a*u*v - a^2*v^2 ≤ u^2 := by nlinarith [sq_nonneg (u-a*v)]

theorem optimal_scale (g B C : ℝ) (hg : 0 < g) (hC : 0 < C) :
    2*(g*B/C)*B - (g*B/C)^2*C/g = g*B^2/C := by
  field_simp
  ring

theorem sufficient_rate (g B C : ℝ) (hB : 0 < B) (hC : 0 < C)
    (h : C/B < g) : B < g*B^2/C := by
  rw [div_lt_iff₀ hB] at h
  rw [lt_div_iff₀ hC]
  linarith [mul_lt_mul_of_pos_left h hB]

theorem zero_threshold (n : ℝ) (hn : 0 < n) :
    n/(n*(n+1)*(n+2)/6) = 6/((n+1)*(n+2)) := by
  field_simp

theorem negative_witness (w c d h : ℝ) (hw : 0 < w) (hc : 0 < c)
    (hd : 0 < d) (hh : h < c) : w*c*(h-c)*d < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hh)) hd

end UnifiedTheory.Audit.WilsonBridgeWeightChecks
