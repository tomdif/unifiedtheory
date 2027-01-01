/-
  Finite inequalities and identities used in the smoothed variance comparison.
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
namespace UnifiedTheory.Audit.WilsonSmoothedVarianceChecks
open Finset
open scoped RealInnerProductSpace


theorem two_costs (a b x y : ℝ) :
    (a^2+b^2/2)*(x^2+2*y^2)-(a*x+b*y)^2=(2*a*y-b*x)^2/2 := by ring

theorem split_variance (a b x y V : ℝ)
    (hq : x^2+2*y^2 ≤ V) (hv : V=a*x+b*y) :
    V ≤ a^2+b^2/2 := by
  have h0 : 0 ≤ a^2+b^2/2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hq h0
  have h2 := two_costs a b x y
  have h3 : V^2 ≤ (a^2+b^2/2)*V := by
    rw [hv] at h1 ⊢
    nlinarith [sq_nonneg (2*a*y-b*x)]
  nlinarith

theorem posterior_covariance (c s d : ℝ)
    (hc : 0 ≤ c) (hs : s ≤ 1+d) (hd : 0 ≤ d) (hk : 1 ≤ c*s) :
    1-d ≤ c := by
  have h := mul_le_mul_of_nonneg_left hs hc
  by_contra! hn
  have h' := mul_lt_mul_of_pos_right hn (show 0 < 1+d by positivity)
  nlinarith [sq_nonneg d]

theorem conditional_score_variance (x a b k : ℝ)
    (hs : x=k+a) :
    x-2*a+b=k-a+b := by linarith

theorem kinetic_lift (w k : ℝ) (hk : 0 < k) (hw : 0 < w) :
    (w+w^2/k)*(k/(w+k))^2=k*w/(w+k) := by
  field_simp
  ring

theorem determinant_ratio (L s u w : ℝ) (hu : 0 < u) (hw : 0 < w) :
    u^3*L^2*((w*s)^2/(w*u))=w*u^2*L^2*s^2 := by
  field_simp

theorem real_log_cancellation (d m l w t : ℝ)
    (h : d=w+2*t+2*l+2*m) :
    d/2-l-m=w/2+t := by linarith

theorem second_log (x y z : ℝ) (hx : 0 < x) :
    (z*x-y^2)/x^2=z/x-(y/x)^2 := by
  field_simp

theorem kernel_coefficient (k l : ℝ) (hl : 0 < l) (hk : 0 < k) :
    (1+k/l)/(k+l)=1/l := by
  field_simp
  exact add_comm l k

theorem posterior_marginal_cost (a b e k l : ℝ)
    (ha : a ≤ e) (hb : b ≤ k/l*e) (hl : 0 < l) (hk : 0 < k) :
    (a+b)/(k+l) ≤ e/l := by
  have h : a+b ≤ (1+k/l)*e := by linarith
  have hp : 0 < k+l := by positivity
  apply (div_le_iff₀ hp).mpr
  refine h.trans ?_
  apply le_of_eq
  field_simp
  ring

theorem truncation_cost : (2:ℝ)/20+2/50+(1/20-1)/2 < -1/100 := by norm_num

theorem cubic_cost : (1:ℝ)/2000-1/500 < -1/1000 := by norm_num

theorem quartic_cost : (2:ℝ)/2000-1/250 < -1/1000 := by norm_num

theorem variance_floor (E V d k : ℝ) (h : k*(V-d) ≤ E) :
    -2*E ≤ -2*k*(V-d) := by linarith

theorem spectral_exponents (a k d r e : ℝ)
    (h : a < e*k) (h' : a+2*r*k < d) :
    -e*k < -a ∧ 2*r*k-d < -a := by
  constructor <;> linarith

end UnifiedTheory.Audit.WilsonSmoothedVarianceChecks

