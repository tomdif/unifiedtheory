/-
  Real identities in the midpoint, angular, heat and path arguments.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonShiftKernelChecks
open Finset
open scoped RealInnerProductSpace

theorem gaussian_shift (x y z h : ℝ) :
    (z-x)^2+(z-y)^2-((z-h)-x)^2-((z+h)-y)^2 =
      2*h*(y-x)-2*h^2 := by ring

theorem two_density (x z d q : ℝ) :
    q*((z-x)^2-(z-(x+d))^2)+((z-x)^2-(z-(x-q*d))^2)
    = -q*(1+q)*d^2 := by ring

theorem unit_rotation (c s t : ℝ) (hc : c=1-t) (hs : s^2=t*(2-t)) :
    c^2+s^2=1 := by rw [hc,hs]; ring

theorem center_change (t s u a : ℝ) (hs : s^2=t*(2-t)) :
    t^2*(1+u)/2+s^2*(1-u)/2-t*s*a =
           t-(1-t)*t*u-t*s*a := by rw [hs]; ring

theorem angular_cost (s t u a q : ℝ) (hs : s^2=t*(2-t)) :
    (1-t)*s*a-s^2*u-(1+q)*(t-(1-t)*t*u-t*s*a)
      = s*(1+q*t)*a-t*(2+q*t)-t*(q*(1-t)-1)*(1-u) := by
  rw [hs]
  ring

theorem penalty (q t : ℝ) (hq : 1 ≤ q) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2+q*t ≤ (2-t)*(1+q*t)^2 := by
  have h : 0 ≤ 3*q-1+2*q*(q-1)*t-q^2*t^2 := by
    have end0 : 0 ≤ 3*q-1 := by linarith
    have end1 : 0 ≤ q^2+q-1 := by nlinarith
    have h0 : 0 ≤ (1-t)*(3*q-1) := mul_nonneg (by linarith) end0
    have h1 : 0 ≤ t*(q^2+q-1) := mul_nonneg ht end1
    have h2 : 0 ≤ q^2*t*(1-t) := mul_nonneg (by positivity) (by linarith)
    linarith only [h0,h1,h2]
  linarith only [mul_nonneg ht h]

theorem one_twist (s t u a : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hu : u ≤ 1) (hs : s^2=t*(2-t)) :
    s*(1+t)*a-(s*(1+t))^2 ≤
        s*(1+t)*a-t*(2+t)-t*((1-t)-1)*(1-u) := by
  have h := mul_le_mul_of_nonneg_left (penalty 1 t le_rfl ht ht') ht
  have k : 0 ≤ t^2*(1-u) := mul_nonneg (sq_nonneg _) (by linarith)
  rw [mul_pow, hs]
  linarith only [k,h]

theorem ordered_bound (q t s : ℝ) (hq : 1 ≤ q) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (hs : s^2=t*(2-t)) :
    t*(q*(1-t)-1) ≤ q*(s*(1+q*t))^2 := by
  have h := mul_le_mul_of_nonneg_left (penalty q t hq ht ht')
    (mul_nonneg (show 0 ≤ q by linarith) ht)
  rw [mul_pow,hs]
  have q0 : 0 ≤ q := by linarith
  have add : 0 ≤ q*t+t+q*t^2+q^2*t^2 := by positivity
  linarith only [h,add]

theorem radial_laplacian (a : ℝ) :
    a*(a-1)+3*a+4*a = a*(a+6) := by ring

theorem inverse_heat (t d e u : ℝ) :
    (-d+t*e)+(d-t*e+t^2*u/2)=t^2*u/2 := by ring

theorem reverse_coefficient (r b : ℝ) (hr : 0 < r) (hb : 0 < b) :
    1+8/(8*b*r^2)+64/(2*(8*b)^2*r^4)=
        1+1/(b*r^2)+1/(2*b^2*r^4) := by
  field_simp
  ring

theorem averaged_path {R : Type*} [Ring R] (x y a b : R) :
    (x+y)*(a+b)+(x-y)*(a-b) = x*a+x*a+(y*b+y*b) := by
  simp only [mul_add, add_mul, sub_mul, mul_sub]
  abel

theorem dyadic_diameter (r d : ℕ) (hr : 1 ≤ r) (h : d ≤ 7*(r-1)) :
    2*d+7 ≤ 7*(2*r-1) := by omega

theorem endpoint_gain (R b : ℝ) (hb : 0 < b)
    (h : R^5 ≤ b^2) :
    R^5/b^2 ≤ 1 := by
  exact (div_le_one (by positivity)).mpr h

end UnifiedTheory.Audit.WilsonShiftKernelChecks

