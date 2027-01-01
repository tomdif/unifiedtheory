import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Discrete moment calculations used in WILSON_FLUX_WARD. -/
namespace UnifiedTheory.Audit.WilsonFluxWard

open Finset

theorem cubic_own (x y : ℝ) :
    (x+1/2)*y^2 - (x-1/2)*y^2 = y^2 := by ring

theorem cubic_cross (x y : ℝ) :
    x*(y+1/2)^2 - x*(y-1/2)^2 = 2*x*y := by ring

theorem ward_exact (b d : ℝ) (hw : b+2*d=0) :
    (b-d)/3=b/2 ∧ d= -b/2 := by
  constructor <;> linarith

theorem ward_error (b d : ℝ) : (b-d)/3 - b/2 = -(b+2*d)/6 := by ring

theorem ward_symmetric (b c d e : ℝ) (h : d=e) :
    b-c=(b+2*d)-(c+2*e) := by rw [h]; ring

theorem covariant_pair (x y u v : ℝ) :
    (x-y)*(u-v)=x*u-x*v-y*u+y*v := by ring

theorem midpoint_area {ι : Type*} (s : Finset ι) (a r : ι → ℝ)
    (ha : ∑ i ∈ s, a i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, a i*a j*(r i-r j)^2) =
    -2*(∑ i ∈ s, a i*r i)^2 := by
  have h (i : ι) :
      (∑ j ∈ s, a i*a j*(r i-r j)^2) =
      a i*r i^2*(∑ j ∈ s, a j) +
      a i*(∑ j ∈ s, a j*r j^2) -
      2*(a i*r i)*(∑ j ∈ s, a j*r j) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  simp only [h, ha, mul_zero, zero_add, sum_sub_distrib, ← sum_mul,
    ← mul_sum]
  ring

theorem independent_radial (a b c d h : ℝ) :
    ((a+b+c)-(a-b+c))*d/2 - b*h = b*(d-h) := by ring

theorem plaquette_scale (a b d : ℝ) :
    a^3*b * (a*d) = a^4*(b*d) := by ring

theorem first_error (a b c d e : ℝ) :
    (a^3*b+a^5*c)*(a*d+a^3*e)-a^4*(b*d) =
      a^6*(c*d+b*e+a^2*c*e) := by ring

theorem curvature_price (x y z t : ℝ) :
    ((x+t*y)*(x+t*y) + (z+t*x)*(z+t*x) - (x*x+z*z))/2 =
    t*(x*y+z*x) + t^2*(y*y+x*x)/2 := by ring

theorem score_sign (b m : ℝ) :
    -(1/2)*(-(b^2)*m) = (b^2/2)*m := by ring

end UnifiedTheory.Audit.WilsonFluxWard
