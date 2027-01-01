/-
  Identities for reverse quadratic scores and the projected response.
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
namespace UnifiedTheory.Audit.WilsonProjectionResponseChecks
open Finset
open scoped RealInnerProductSpace


theorem quadratic_score (v c a : ℝ) (h : 2*v+c=a) :
    v-a/2 = -c/2 := by linarith

theorem variance_remainder (v c a b e : ℝ)
    (h : 2*v+c=a) (hc : |c| ≤ e) (ha : |a-b| ≤ e) :
    |v-b/2| ≤ e := by
  rw [abs_le] at hc ha ⊢
  constructor <;> linarith

theorem test_variance (q l u : ℝ) :
    (q+l-u)^2=(q-u)^2+2*(q-u)*l+l^2 := by ring

theorem posterior_slope (x k p : ℝ) (hk : k ≠ 0)
    (h : p=k-k^2*x) : 1-p/k=k*x := by
  rw [h]
  field_simp
  ring

theorem pin_inverse (k w : ℝ) (hk : 0 < k) (hw : 0 < w) :
    1-(k*w/(w+k))/k=k/(w+k) := by
  field_simp
  ring

theorem two_independent_channels (x k : ℝ) (hx : 0 < x) (hk : 0 < k) :
    x/(x+k)+k/(x+k)=1 := by
  rw [← add_div, div_self (by positivity)]

theorem error_multiplier (k x : ℝ) :
    (k/(x+k))^2*x=(k*x/(x+k))*(k/(x+k)) := by ring

theorem field_scaling (a s l : ℝ) (hl : l ≠ 0) :
    l*s*(a/l)=s*a := by
  field_simp

theorem normalized_curvature_cost :
    (1:ℝ)/2000-1/500 = -3/2000 := by norm_num

theorem strip_cost :
    (1:ℝ)/5000+(1/20-1)/2 < -1/500 := by norm_num

theorem response_cost :
    (-1:ℝ)+2/5000+1/50 < -1/500 := by norm_num

theorem coefficient_cost :
    (1:ℝ)/2000+1/20-1 < -1/1000 := by norm_num

theorem shifted_dot (u v a b : ℝ) :
    (u+v)*(a+b)-u*a = v*a+u*b+v*b := by ring

end UnifiedTheory.Audit.WilsonProjectionResponseChecks

