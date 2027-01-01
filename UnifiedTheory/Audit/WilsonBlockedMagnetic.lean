import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Algebra for WILSON_BLOCKED_MAGNETIC. -/
namespace UnifiedTheory.Audit.WilsonBlockedMagnetic

theorem aperture_four (z : ℝ) :
    (1-z)^2+z^2=1-(4*z*(1-z))/2 := by ring

theorem aperture_six (z : ℝ) :
    (1-z)^3+z^3=1-3*(4*z*(1-z))/4 := by ring

theorem component_alias (x y z : ℝ) :
    (1-x/2)*(1-3*y/4)*(1-z/2) =
    (1-x/2)*(1-y/2)*(1-z/2) - (1-x/2)*(y/4)*(1-z/2) := by ring

theorem inverse_loss (x : ℝ) (h : x ≤ 1) :
    (1+x)*(1-x/2)^2 ≤ 1 - x^2/2 := by
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]

theorem noise_polynomial (r : ℝ) :
    (1+r)*(11+5*r+4*r^2)*(2+r) =
    22+43*r+34*r^2+17*r^3+4*r^4 := by ring

theorem equal_time_floor :
    (22:ℝ)/15 * (22/15) * (11/119) > (445/1000)^2 := by norm_num

theorem first_three_innovations :
    (120:ℝ)/90 + ((1+1/4)*(11+5/4+4/16)*(2+1/4))/180 +
    ((1+1/16)*(11+5/16+4/256)*(2+1/16))/360 > 1597/1000 := by norm_num

theorem variance_excess (x : ℝ) (hx : 1597/1000+445/1000 ≤ x) :
    39/100 < (3/32)*x^2 := by nlinarith

theorem contact_second :
    (2:ℝ)*(6*(11/20)*(2/3)+2/3+(11/20)*2)=119/15 := by norm_num

theorem wick_connected (g : ℝ) :
    3*2*g^2/8^2 = (3/32)*g^2 := by ring

theorem tail_factor (j k : ℝ) (hj : 0 ≤ j) (hk : 0 ≤ k) :
    (j+k+2)*(j+k+1)/2 ≤ ((j+2)*(j+1)/2)*((k+2)*(k+1)/2) := by
  have h1 : 0 ≤ j*k := by positivity
  have h2 : 0 ≤ j^2*k := by positivity
  have h3 : 0 ≤ j*k^2 := by positivity
  have h4 : 0 ≤ j^2*k^2 := by positivity
  nlinarith

theorem direction_minimum (t c a : ℝ) (hc : c ≤ a^2) (ht : t^2 ≤ 1) :
    (1+3*c)/4-a^2 ≤ (1-c)/4+(c-a^2)*t^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr ht)]

theorem concentration_monotone (dc da c a : ℝ) (hda : 0 ≤ da)
    (hd : 3*dc/4 ≤ da) (hc : 0 ≤ c) (hu : c ≤ a) :
    3*dc*c/4-da*a ≤ 0 := by
  nlinarith [mul_le_mul_of_nonneg_right hd hc, mul_le_mul_of_nonneg_left hu hda]

theorem ode_gap (a v c x : ℝ) (hv : v = 1-3*x*a-a^2) (hc : c = 1-4*x*a) :
    a^2-c=x*a-v := by linarith

theorem slope_crossing (s r z : ℝ) (hr : r < 0) (hz : 0 < z) :
    -2*s^2+6*r*z < 0 := by
  nlinarith [mul_neg_of_neg_of_pos hr hz]

theorem four_link_asymptotic :
    (3:ℝ)/4 * (4*6+6*4^2) - (8*(3/8)+28*(3/2)^2) = 24 := by norm_num

end UnifiedTheory.Audit.WilsonBlockedMagnetic
