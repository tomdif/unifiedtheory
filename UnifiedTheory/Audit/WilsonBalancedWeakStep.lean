/-
  Finite steps for WILSON_BALANCED_WEAK_STEP.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonBalancedWeakStep
open Real Finset


theorem shifted_coupling {u T t : ℝ} (hu : 0 ≤ u) (hT : 0 ≤ T)
    (ht : t^2 ≤ u^2*T^2) (h : u ≤ 1) : t ≤ T := by
  have h1 := mul_le_mul_of_nonneg_right h hT
  nlinarith [mul_nonneg hu hT]

theorem six_link_exponent {r : ℝ} (hr : r ≤ 19/1000) :
    6*(-3/8 + r/4) + (3-7/8) + r ≤ -(31/400) := by linarith

theorem remainder_exponent {r : ℝ} (hr : r ≤ 19/1000) :
    10*(-3/8 + r/4) + 3 + r ≤ -(1367/2000) := by linarith

theorem rates :
    (-3/8+(1/80)/4 : ℝ) = -119/320 ∧
    (-3/8+(19/1000)/4 : ℝ) = -1481/4000 ∧
    (16:ℝ)^2*8 < 64^2 := by norm_num

theorem gaussian_center {x y b : ℝ} (hb : 0 < b) :
    y^2 + b/2*(y-x)^2 = (b+2)/2*(y-b*x/(b+2))^2 + b*x^2/(b+2) := by
  have hn : 0 < b+2 := by linarith
  field_simp
  ring

theorem cap_substitution {a b a' b' : ℝ} :
    a*b - a'*b' = (a-a')*b+a'*(b-b') := by ring

theorem conditional_tail {a b c : ℝ} (ha : 0 ≤ a)
    (h : b^2 ≤ a*c) (hc : c ≤ 1) : b^2 ≤ a := by nlinarith

theorem trace_tail {q r : ℝ} (hq : 0 ≤ q) (h : q ≤ r) :
    q^2 ≤ r*q := by nlinarith

theorem rank_head {q t x y z : ℝ} (hq : 0 ≤ q)
    (hx : x ≤ y) (hy : z ≤ t) :
    q*(x+z) ≤ q*(y+t) := mul_le_mul_of_nonneg_left (add_le_add hx hy) hq

theorem marginal_floor {m v a b : ℝ} (h : v ≤ 1)
    (ha : m = a-v) (hb : 1+b ≤ a) :
    b ≤ m := by linarith

theorem joint_ends {y u v m e : ℝ}
    (h1 : u ≤ e) (h2 : m ≤ v+e)
    (h3 : y = v-u) : m ≤ y+2*e := by linarith

theorem two_sided_threshold {x s a : ℝ} (hs : 0 < s)
    (hx : x^2*(1+s) < s) (h : s ≤ a) :
    x^2*(1+a) < a := by
  have hb : x^2 < 1 := by
    by_contra! hh
    nlinarith [mul_le_mul_of_nonneg_right hh hs.le]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr h)]

theorem feature_cut_interpolation {r d a : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (h : r^4*a ≤ d^4) :
    r^2*a ≤ r*d := by
  have h1 : a^4 ≤ a := by
    calc
      a^4 = a^2*a^2 := by ring
      _ ≤ a*a := mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg a) ha
      _ ≤ a := by nlinarith
  have h2 : (r*a)^4 ≤ d^4 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r^4)).trans h
  have h3 : r*a ≤ d := by
    by_contra! hc
    have h4 : d^2 < (r*a)^2 := by nlinarith
    have hp : 0 < (r*a)^2+d^2 := by nlinarith [sq_nonneg d]
    nlinarith [mul_pos (sub_pos.mpr h4) hp]
  nlinarith [mul_le_mul_of_nonneg_left h3 hr]

end UnifiedTheory.Audit.WilsonBalancedWeakStep
