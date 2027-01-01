/-
Finite algebra for WILSON_THERMAL_HALF.md and the two supporting notes.
The measure-theoretic, Fourier and gauge arguments remain separate.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonThermalHalf

theorem shift_square (x u t : ℝ) :
    -x^2/2 + t*x*u = -(x-t*u)^2/2+t^2*u^2/2 := by ring

theorem ibp_forward {du f2 g u2 b2 : ℝ}
    (h : du=f2) (k : u2+b2=f2) :
    g+du-u2/2-b2/2 = g+f2/2 := by linarith

theorem odd_under_inversion {x y : ℝ} (hs : x = -y) (hi : x = y) :
    x = 0 := by linarith

theorem entropy_coupling {s d M t : ℝ}
    (hs : 0 ≤ s) (h : s ≤ d+t*M+s/2) :
    s^2 ≤ 8*(d^2+t^2*M^2) := by
  have k : s ≤ 2*(d+t*M) := by linarith
  have k' := mul_self_le_mul_self hs k
  nlinarith only [k',sq_nonneg (d-t*M)]

theorem absorb_gradient (g s t : ℝ) :
    t^2*g*s ≤ 16*t^4*g^2 + s^2/64 := by
  nlinarith only [sq_nonneg (4*t^2*g-s/8)]

theorem absorb_remainder (g s t r : ℝ) (h : (t*r)^2 ≤ 1) :
    t^3*r*g*s ≤ 16*t^4*g^2 + s^2/64 := by
  have a := absorb_gradient (t*r*g) s t
  nlinarith only [a,mul_le_mul_of_nonneg_left h (show 0 ≤ 16*t^4*g^2 by positivity)]

theorem pay_transport {s2 d2 tm2 grad rem a : ℝ}
    (h : s2 ≤ 8*(d2+tm2))
    (hg : grad ≤ a+s2/64) (hr : rem ≤ a+s2/64) :
    grad+rem+s2/32 ≤ 2*a+tm2/2+d2/2 := by linarith

theorem entropy_subtraction {entropy d2 val budget : ℝ}
    (h : d2/2 ≤ entropy) (k : val ≤ budget+d2/2) :
    val-entropy ≤ budget := by linarith

theorem gauge_absorb {hi lo inv d : ℝ}
    (h : hi ≤ (hi+lo)/4+inv*d) (h' : inv*d ≤ (hi+lo)/4) :
    hi ≤ lo := by linarith

theorem midpoint_exact (a b c : ℝ) :
    (a+b+c)-a=b+2*c*(1/2) := by ring

theorem jacobian_cubic (a n : ℝ) :
    (-(2*a*n)/2+a*a*a/3) = -a*n+a^3/3 := by ring

theorem radial (t : ℝ) :
    t*(-(3:ℝ)/3+15/24) = -3*t/8 := by ring

theorem normalization :
    (3:ℝ)/2-9/2 = -3 ∧ (-3:ℝ)*(-3/8)=9/8 := by norm_num

theorem mode_shift {s c a : ℝ}
    (ha : a=2-2*c) (trig : c^2+s^2=1) : a*(4-a) = 4*s^2 := by
  subst a
  linarith

/-- Two charged colors. The variable u is the inverse scalar Laplacian eigenvalue. -/
theorem flat_coefficient {s c a : ℝ} (u : ℝ)
    (ha : a=2-2*c) (trig : c^2+s^2=1) :
    -1/3+2*(-a*u/3-(2*s*u)^2/2) -
     (12*c*u-(1/3+(4-a)*u)*(1-a*u)) + 24*s^2*u^2 =
    -4*(2*c*u-4*s^2*u^2) := by
  have H := mode_shift ha trig
  linear_combination -u^2*H - 2*u*ha

theorem omitted_link {W q k D : ℝ} (h : W*q+k/3 = -4*D) :
    W*q = -k/3-4*D := by linarith

theorem quartic_background {q a d : ℝ} (h : q ≤ d) (w : ℝ) :
    q*a^2-2*w^2 ≤ d*a^2 := by
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a),sq_nonneg w]

theorem pressure_difference {p v I Im c b dp dv : ℝ}
    (hp : p = -3*Im+c/b+dp) (hv : v = -3*I+c/b+dv) :
    p-v = -3*(Im-I)+(dp-dv) := by rw [hp,hv]; ring

theorem thermal_error (m b r : ℝ) (hb : 0 < b) (hr : 0 < r) :
    m^3*(m/b^2+m/(b*r^2)) = (m^2/b)^2+(m^2/b)*(m/r)^2 := by
  field_simp

theorem scale_cost {m L r : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hr : m*L^3 ≤ r) : m^3*L/r^3 ≤ 1/L^8 := by
  have h : 0 < m*L^3 := by positivity
  have hr' := lt_of_lt_of_le h hr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc := pow_le_pow_left₀ (le_of_lt h) hr 3
  linarith only [hc]

end UnifiedTheory.Audit.WilsonThermalHalf
