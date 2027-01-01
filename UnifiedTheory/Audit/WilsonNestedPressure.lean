/-
Finite identities in the nested Wilson transfer comparison.
No infinite-dimensional integration is assumed formalized.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
open Finset
namespace UnifiedTheory.Audit.WilsonNestedPressure

theorem trace_factor (a b h : ℝ) (hu : a ≤ 0.280436922) (hv : b ≤ 0.379808795)
    (hg : h ≤ (a+b)/2) :
    h < 0.330122859 := by linarith

theorem trace_nested (a b h : ℝ) (hu : a ≤ 5.270412528)
    (hv : b ≤ 6.759759177) (hg : h ≤ (a+b)/2) :
    h < 6.015085853 := by linarith

theorem vacuum_price (x y z p q : ℝ) (hx : x ≤ 0.000000000000000000154)
    (hy : y ≤ 0.330122859) (hz : z ≤ 6.015085853)
    (hp : p ≤ 6*x + 6*y + z) (hq : 0.624017064 ≤ q) :
    p-q < 7.371806 := by linarith

theorem block_det (s t z y : ℝ) (h : z*y=1) :
    (1-(s-t)*z)*(1-(s-t)*y)-t*y*(t*z) =
    1-(s-t)*(z+y)+s^2-2*s*t := by
  linear_combination ((s-t)^2-t^2)*h

theorem adjugate_sum (s t z y : ℝ) (h : z*y=1) :
    z*(1-(s-t)*y-t*y)+y*(1-(s-t)*z-t*z)=z+y-2*s := by
  linear_combination (-2*s)*h

theorem rank_one_factor (a b c x y z t : ℝ) :
    a*b*c*(1-t*(x+y+z)) =
    a*b*c-t*((a*x)*b*c+(b*y)*c*a+(c*z)*a*b) := by ring

theorem mass_cap (x y : ℝ) (hx : x ≤ 0.183027743) (hy : y ≤ 0.193942958) :
    x+4*y < 0.959 := by linarith

theorem open_mass (x y : ℝ) (hx : x ≤ 0.173947291) (hy : y ≤ 0.187977798) :
    x+4*y < 0.926 := by linarith

theorem corners (e a b c d : ℝ) (h : a+2*b+3*c+4*d=4*e) :
    b + 3*c/2 + 2*d ≤ 2*e ↔ 0 ≤ a := by
  constructor <;> intro h' <;> linarith

theorem splits (m z f k : ℝ) :
    z/2*f + (m-z/2)*k = m*f + (m-z/2)*(k-f) := by ring

theorem volume_accounting (u v a b c d : ℝ) (h : a+2*b+3*c+4*d=4*u)
    (w x y z : ℝ) :
    v*u+2*(a*w+b*x+c*y+d*z) =
    (v+8*w)*u+2*(b*(x-2*w)+c*(y-3*w)+d*(z-4*w)) := by
  linear_combination 2*w*h

theorem visited_pairs (a b c : ℝ) :
    a*b+a*c+b*c ≤ (a+b+c)^2/3 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

theorem loop_split {ι : Type*} (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (a b : ℝ) (ha : a ≤ b) :
    a * ∑ i ∈ s, p i ≤ ∑ i ∈ s, b * p i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right ha (hp i hi))

theorem exposure (a b c d : ℝ) (ha : a ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*c+a*d ≤ b*(c+d) := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_right ha (add_nonneg hc hd)

theorem repeat_step (a b c : ℝ) (ha : 0 ≤ a) (hb : a ≤ b)
    (hc : 0 ≤ c) (d : ℝ) (hd : c ≤ d) :
    2*a*c ≤ 2*b*d := by
  have h := mul_le_mul hb hd hc (ha.trans hb)
  linarith

theorem lower_square (t a q : ℝ) (ha : 2*q ≤ a) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    4*t*q^2 ≤ t*a^2 := by
  have h : 4*q^2 ≤ a^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h ht]

end UnifiedTheory.Audit.WilsonNestedPressure
