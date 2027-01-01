/-
  Harmonic response, energy windows and finite lifetime bounds.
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
namespace UnifiedTheory.Audit.WilsonPairResponseBounds
open Finset
open scoped RealInnerProductSpace


theorem sum_of_readings {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v B u : E) :
    ⟪v+B,u⟫ + ⟪v-B,u⟫ = 2*⟪v,u⟫ := by
  rw [inner_add_left,inner_sub_left]
  ring

theorem split_cauchy (a b n p x y d : ℝ)
    (ha : a^2 ≤ n*x) (hb : b^2 ≤ p*y) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : x+y ≤ 2*d) (hd : a+b = 2*d) : 2*d ≤ n+p := by
  have hc : 2*a*b ≤ n*y+p*x := by
    have hr : (a*b)^2 ≤ n*x*(p*y) := by
      convert mul_le_mul ha hb (sq_nonneg _) (mul_nonneg hn hx) using 1
      ring
    by_contra! h
    have h' := mul_self_lt_mul_self (add_nonneg (mul_nonneg hn hy) (mul_nonneg hp hx)) h
    nlinarith only [hr,h',sq_nonneg (n*y-p*x)]
  by_contra! h
  have hd' : 0 < 2*d := by linarith
  nlinarith only [ha,hb,hc,congrArg (fun z : ℝ => z^2) hd,
       mul_le_mul_of_nonneg_left ht (add_nonneg hn hp),mul_lt_mul_of_pos_left h hd']

theorem optimum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((2*a/(a+b))^2/a+(2*b/(a+b))^2/b)/2=2/(a+b) := by
  field_simp

theorem completing_square (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (c^2/a+(2-c)^2/b)/2 - 2/(a+b) = ((a+b)*c-2*a)^2/(2*a*b*(a+b)) := by
  field_simp
  ring

theorem concave_gap (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    2*(a+c)*(b+d)/(a+b+c+d)-2*a*b/(a+b)-2*c*d/(c+d) =
       2*(a*d-b*c)^2/((a+b)*(c+d)*(a+b+c+d)) := by
  field_simp
  ring

theorem pure_frequencies (E x q : ℝ) :
    (E^2+(x+q)^2)+(E^2+(x-q)^2)=2*(E^2+x^2+q^2) := by ring

theorem bernstein_target (E x q : ℝ) (hq : 0 < q) :
    1+2*x*q/(E^2+x^2+q^2)=(E^2+(x+q)^2)/(E^2+x^2+q^2) := by
  field_simp
  ring

theorem zero_shift (q : ℝ) (hq : 0 < q) :
    1+2*(-q)*q/((0:ℝ)^2+(-q)^2+q^2)=0 := by
  have h : 0 < (0:ℝ)^2+(-q)^2+q^2 := by positivity
  field_simp
  ring

theorem decay_test (x s e q : ℝ) (hs : 0 < s) (he : 0 < e)
    (hp : s^2=x^2+q^2) (h : x^2 * (1-e^2) < e^2*q^2) : x/s < e := by
  rw [div_lt_iff₀ hs]
  by_contra! hn
  nlinarith only [h,congrArg (fun z : ℝ => e^2*z) hp, mul_self_le_mul_self (mul_pos he hs).le hn]

theorem resolvent_rate (x s l : ℝ) (hl : 0 < l) (hs : 0 < s) (h : l ≤ x) :
    l/(l+s) ≤ x/(x+s) := by
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

theorem exponential_lower (y a : ℝ) (hy : 0 < y) (ha : 0 ≤ a) (h : 1+a ≤ y) :
    a/(1+a) ≤ 1-1/y := by
  field_simp
  linarith

theorem short_displacement (E q t r : ℝ) (he : 0 < E) (hq : 0 < q)
    (ht : 0 < t) (h : E < r*q-1/t) :
    E/q < r*(t*E/(1+t*E)) := by
  have h' : (1:ℝ)/t < r*q-E := by linarith
  rw [div_lt_iff₀ ht] at h'
  field_simp
  nlinarith [mul_pos he (sub_pos.mpr h')]

theorem tangent_gap (x y q : ℝ) (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) :
    y/(y+q)+q/(y+q)^2*(x-y)-x/(x+q)=q*(x-y)^2/((y+q)^2*(x+q)) := by
  field_simp
  ring

theorem interval_monotone (x y q : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hq : 0 < q) (h : y < x) : y/(y+q) < x/(x+q) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem interval_mass (E a q r : ℝ) (ha : 0 ≤ a) (hq : 0 < q)
    (hr : r < 1) (h : E^2 < r*q^2/(1-r)-a) :
    (E^2+a)/(E^2+a+q^2) < r := by
  have h' : E^2+a < r*q^2/(1-r) := by linarith
  rw [lt_div_iff₀ (sub_pos.mpr hr)] at h'
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem band_example :
    (1/2:ℝ)*(5/4)^2/(1-1/2)-((1/4)^2+(1/4)*(3/4)+(3/4)^2)/3=31/24 := by norm_num

theorem one_lifetime : (3:ℝ)*(1/2)^2/(1-(1/2)^2)=1 := by norm_num

theorem displacement_example : (1/2:ℝ)*4-1/1=1 := by norm_num

end UnifiedTheory.Audit.WilsonPairResponseBounds

