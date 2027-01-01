/-
  Identities for low-mode gradient, Stein and path comparisons.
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
namespace UnifiedTheory.Audit.WilsonConditionalDynamicChecks
open Finset
open scoped RealInnerProductSpace


theorem restored_inner (a b t s : ℝ) :
    a*(b-t*s)=a*b-a*t*s := by ring

theorem multiplier_split (w k : ℝ) (hw : 0 < w) (hk : 0 < k) :
    w/(w+k)+k/(w+k)=1 := by
  rw [← add_div,div_self (by positivity)]

theorem residual_scale (m b l a : ℝ) (hb : b ≠ 0) (hl : l ≠ 0) :
    (m^2*l^2)*(a/(b*l))=(m^2/b^2)*(b*l)*a := by
  field_simp

theorem eigen_error (x y z d : ℝ)
    (h : |x-y| ≤ d) (k : |y-z| ≤ d) : |x-z| ≤ 2*d := by
  rw [abs_le] at h k ⊢
  constructor <;> linarith

theorem product_control (u v x y : ℝ) :
    (u*x+v*y)^2 ≤ 2*(u*x)^2+2*(v*y)^2 := by
  nlinarith [sq_nonneg (u*x-v*y)]

theorem terminal_increment (a b r : ℝ) :
    ((b-a+r)-(a-b+r))/2=b-a := by ring

theorem heat_correlation (x y z t : ℝ) :
    (x-t*y)^2+(z-t*y)^2=x^2+z^2-2*t*y*(x+z)+2*t^2*y^2 := by ring

theorem spectral_residual (a b c t : ℝ) :
    a-2*t*b+t^2*c=(a-t^2*c)-2*t*(b-t*c) := by ring

theorem window_tail {ι : Type} (s : Finset ι)
    (f p : ι → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ i ∈ s, d ≤ |f i|) (hp : ∀ i ∈ s, 0 ≤ p i) :
    d^2*(∑ i ∈ s, p i) ≤ ∑ i ∈ s, (f i)^2*p i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (hp i hi)
  have h' := pow_le_pow_left₀ hd (h i hi) 2
  rwa [sq_abs] at h'

theorem curvature_power :
    (3:ℝ)/4*(-3/2000)+(1/4)*(7/5000) = -31/40000 := by norm_num

theorem time_budget : (-31:ℝ)/40000 < -3/4000 := by norm_num

theorem dyadic_moment : (1:ℝ)/16 < 1/8 := by norm_num

theorem potential_tail (s t : ℝ) (h : 2*t < s-1) :
    1+4*t-2*s < -1 := by linarith

theorem curl_tail (u t : ℝ) (h : 2*t < u-2) :
    3+4*t-2*u < -1 := by linarith

end UnifiedTheory.Audit.WilsonConditionalDynamicChecks

