/-
Algebra for WILSON_CUBIC_FISHER.md. Complex analysis, transfers and interval enclosures
are independent inputs to these deductions.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonCubicFisher

theorem cubic_scaling (x a b f : ℝ) :
    (f*x)^3 + 3*(f^2*a)*(f*x)+2*(f^3*b) =
       f^3*(x^3+3*a*x+2*b) := by ring

theorem cancellation (a b f : ℝ) :
    (f^2*a)^3+(f^3*b)^2=f^6*(a^3+b^2) := by ring

theorem viete (x a b : ℝ) :
    (x+2*a)*((x-a)^2+b^2)=
     x^3+3*((b^2-3*a^2)/3)*x+2*(a*(a^2+b^2)) := by ring

theorem discriminant (a b : ℝ) :
    -108*(((b^2-3*a^2)/3)^3+(a*(a^2+b^2))^2) =
       -4*b^2*(9*a^2+b^2)^2 := by ring

theorem slope_parameter {a b : ℝ} (h : 3*a^2 < b^2) :
    (9*a^2-b^2)/(9*a^2+b^2) < 1/2 := by
  have hp : 0 < 9*a^2+b^2 := by nlinarith [sq_nonneg a]
  rw [div_lt_iff₀ hp]
  linarith

theorem cube_ratio (a b c : ℝ)
    (hc : c*(9*a^2+b^2)=9*a^2-b^2) :
    2*(1-2*c)^3*(9*a^2+b^2)^3 = 54*(b^2-3*a^2)^3 ∧
    27*(1-c)*(9*a^2+b^2) = 54*b^2 := by
  have he : (1-2*c)*(9*a^2+b^2)=3*(b^2-3*a^2) := by linarith
  constructor
  · rw [mul_assoc, ← mul_pow, he]
    ring
  · linarith

theorem real_identity (a b : ℝ) :
    b^2*(9*a^2+b^2)^2 - (b^2-3*a^2)^3 =
      27*(a*(a^2+b^2))^2 := by ring

theorem purity {u v p : ℝ} (hu : 0 < u) (hv : v^2 ≤ u*p) :
    v^2/u^3 ≤ p/u^2 := by
  field_simp
  linarith

theorem real_range_start :
    1 < 27*(1-(-3/5))/(2*(1-2*(-3/5))^3) - (1:ℝ) := by norm_num

theorem derivative_value :
    27*(5-4*(-3/5))/(2*(1-2*(-3/5))^4) = (124875:ℝ)/29282 := by norm_num

theorem arc_rate {c y : ℝ} (hc : c ≤ -3/5) (hy : c^2+y^2=1) :
    y ≤ 4/5 := by nlinarith

theorem derivative_mono_sign {c : ℝ} (hc : c ≤ -3/5) :
    0 < -4*(1-2*c)+8*(5-4*c) := by linarith

theorem angular_estimate {r a d : ℝ} (hd : 0 ≤ d)
    (ha : a ≤ 2*(438/100)*d)
    (h : 1-r ≤ (124875/29282)*(4/5)*a) : 1-r ≤ 30*d := by linarith

theorem thermal_test {p r d : ℝ} (hu : d ≤ 1/601)
    (hp : r ≤ p) (hr : 1-r ≤ 30*d/(1-d)) : 95/100 ≤ p := by
  have hb : 30*d/(1-d) ≤ 1/20 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-d)]
    linarith
  linarith

theorem strip_scale {n z : ℝ} (hn : (16/10)*z ≤ 4*n) (hz : 0 < z) :
    64/10 ≤ 16*n/z := by
  rw [le_div_iff₀ hz]
  linarith

theorem puncture_weight {c m u : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hu : 0 ≤ u) (hv : u ≤ m) (hr : c*m < 1) :
    c*u/(1-c*u) ≤ (c*m/(1-c*m))*(u/m) := by
  have he : c*u ≤ c*m := mul_le_mul_of_nonneg_left hv hc
  have h1 : 0 < 1-c*m := by linarith
  have h2 : 0 < 1-c*u := by linarith
  have ht : 1-c*m ≤ 1-c*u := by linarith
  have hi : c*m/(1-c*m)*(u/m) = c*u/(1-c*m) := by field_simp
  rw [hi]
  exact div_le_div_of_nonneg_left (by positivity) h1 ht

theorem half_line {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    1-x ≤ 1-x^2 := by nlinarith

theorem factorial_step (j : ℕ) : 6*(j+1) ≤ (2*j+2)*(2*j+3) := by nlinarith

theorem puncture_integral {m a e v y : ℝ}
    (hm : 0 < m) (he : 0 ≤ e) (hv : v ≤ 2*a)
    (hy : y ≤ v*(e/m)) :
    y ≤ 2*a*(e/m) := le_trans hy (mul_le_mul_of_nonneg_right hv (by positivity))

end UnifiedTheory.Audit.WilsonCubicFisher
