/-
  Finite steps for WILSON_POSTERIOR_WINDOW.md. Analytic arguments are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonPosteriorWindow
open Real Finset


theorem width :
    (-3/4+(32/1000)/2 : ℝ) = -367/500 ∧
    (-3/4+(1/80)/2 : ℝ) = -119/160 ∧
    2*(32/1000 : ℝ)-7/100 = -(6/1000) ∧
    3+10*(-0.367+0.04 : ℝ) = -0.27 ∧
    (4*0.04 : ℝ) > 3*0.1/2 := by norm_num

theorem pair_filter :
    (0.077-0.002-0.072 : ℝ) ≥ 0.002 ∧
    (0.084-2*0.002-0.077 : ℝ) ≥ 0.002 ∧
    (0.10-0.002-0.084 : ℝ) ≥ 0.002 ∧
    (2*0.032 : ℝ) < 0.0642 ∧
    (2*0.032 : ℝ)-0.065 < -0.00075 := by norm_num

theorem radial_pair {x y v w : ℝ} :
    4*x*y*v*w - ((2*x*y+2*v*w)^2/2 - ((2*x*y)^2+(2*v*w)^2)/2) = 0 := by ring

theorem hermite_log {b b' v t p : ℝ} :
    (b-v^2/2-(b'+t)+p)+v^2/2 = b+p-b'-t := by ring

theorem small_density {p : ℝ} (hp : p ≤ 1/2) :
    4*p ≤ 8*(p-1)^2 := by nlinarith [sq_nonneg (p-1/2)]

theorem gaussian_product {r z w t u : ℝ} (hr : 1-r ≠ 0) (hp : 1+r ≠ 0) :
    ((u-t*z)^2+(u-t*w)^2)/(1-r)-u^2 =
    (1+r)/(1-r)*(u-t*(z+w)/(1+r))^2 -
        t^2/(1-r^2)*(2*z*w-r*(z^2+w^2)) := by
  have h : 1-r^2 ≠ 0 := by
    rw [show (1:ℝ)-r^2 = (1-r)*(1+r) by ring]
    exact mul_ne_zero hr hp
  field_simp
  ring

theorem gauge_quadratic {x y m : ℝ} :
    2*m^2 - m/2*((4*m+2*x)+(4*m+2*y)) + (4*m+2*x)*(4*m+2*y)/8 =
    x*y/2 := by ring

theorem gaussian_quartic {t x u : ℝ} :
    (t*x)^4+6*(t*x)^2*(1-t^2*u)+3*(1-t^2*u)^2
      -6*((t*x)^2+(1-t^2*u))+3 = t^4*(x^4-6*u*x^2+3*u^2) := by ring

theorem combine_quartic {x y m : ℝ} :
    (x+y)^4-12*m*(x+y)^2+12*m^2 =
     (x^4-6*m*x^2+3*m^2)+(y^4-6*m*y^2+3*m^2)+
      6*(x^2-m)*(y^2-m)+4*(x^3-3*m*x)*y+4*x*(y^3-3*m*y) := by ring

theorem matching_cost {e b a p q t : ℝ}
    (he : e = b+a/2) (hp : e = p+q) :
    (b+a/2) + p - (2*p+t) = q-t := by linarith

theorem coefficient_bound {u v w : ℝ}
    (h1 : |u| ≤ v) (h2 : |w| ≤ v) : |u-w| ≤ 2*v := by
  have h := abs_sub u w
  linarith

theorem lift_to_ratio {x y k : ℝ} (hk : 0 ≤ k)
    (h1 : x ≤ 2*y) (h2 : y^2 ≤ k) : x ≤ 2*Real.sqrt k := by
  have a := Real.sq_sqrt hk
  have b := Real.sqrt_nonneg k
  have hx : y ≤ Real.sqrt k := by nlinarith
  linarith

theorem middle_threshold {u s : ℝ}
    (h : u ≤ s) : (1+u)*0.09362 < u → (1+s)*0.09362 < s := by
  intro h1
  linarith

end UnifiedTheory.Audit.WilsonPosteriorWindow
