/-
Algebraic steps for WILSON_TERMINAL_NET, WILSON_TERMINAL_DENSITY,
WILSON_TERMINAL_HOLONOMIES and WILSON_TERMINAL_CALIBRATION.
No implication for the analytic flow estimates is assumed here.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.WilsonTerminalDensity

theorem two_widths (N a b : ℝ) :
    ((N-2*a)+(N-2*b))/2 = N-a-b := by ring

theorem weighted_variation (x y p q : ℝ) :
    2*|x*y*p*q| ≤ x^2*p^2 + y^2*q^2 := by
  rw [show x*y*p*q=x*p*(y*q) by ring, abs_mul]
  nlinarith [sq_nonneg (|x*p|-|y*q|), sq_abs (x*p), sq_abs (y*q)]

theorem determinant_three (x y z : ℝ) :
    (1-z*z) - x*(x-y*z) + y*(x*z-y) =
    1 - x^2 - y^2 - z^2 + 2*x*y*z := by ring

theorem first_joint_term (x y z : ℝ) :
    (1+(3/2)*(x^2+y^2+z^2-2*x*y*z)) -
    (1+(3/2)*x^2) - (1+(3/2)*y^2) - (1+(3/2)*z^2) + 2 =
    -3*x*y*z := by ring

theorem triple_margin (p x y z u r : ℝ) (hp : 0 < p)
    (hx : p ≤ x) (hy : p ≤ y) (hz : p ≤ z)
    (hu : u ≤ -3*x*y*z+r) (hr : r ≤ p^3) :
    u ≤ -2*p^3 := by
  have h : p*p ≤ x*y := mul_le_mul hx hy hp.le (hp.le.trans hx)
  have i := mul_le_mul h hz hp.le ((by positivity : 0 ≤ p*p).trans h)
  linarith

theorem move_extremes (a b c h : ℝ)
    (ha : |a| ≤ h) (hb : |b| ≤ h) (hc : |c| ≤ h) :
    |a-b| ≤ 2*h ∧ |c-b| ≤ 2*h := by
  rw [abs_le] at ha hb hc
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem poisson_residue (p : ℝ) (hp : 0 < p) :
    (8*p/3) / (2*(2*p)^3) = 1/(6*p^2) := by
  field_simp
  ring

theorem convolution_six (p a : ℝ) (hp : 0 < p) (ha : 0 < a) :
    (6/a^5) * (1/(6*p^2))^2 * (1/4-3/5+3/6-1/7) =
    1/(840*p^4*a^5) := by
  field_simp
  ring

theorem leading_laplace (p a : ℝ) (hp : 0 < p) (ha : 0 < a) :
    5040 * (1/(840*p^4*a^5)) = 6/(p^4*a^5) := by
  field_simp
  ring

theorem radial_price (r t : ℝ) (hr : 0 < r) :
    (r*(t/r)^2)^3 * r^2 = t^6 / r := by
  field_simp

theorem torus_rank (m : ℝ) :
    4*m-(m-1)-4 = 3*(m-1) := by ring

theorem zero_mode (m l : ℝ) :
    3*(m-1)*(-(3/2)*l) - 3*l = -(9/2)*m*l + (3/2)*l := by ring

theorem secant (x y z w ε t : ℝ)
    (h : z ≥ y + t*(y-x)) (h₁ : z ≤ (1-t)*y+t*w) (hw : |w| ≤ ε)
    (hx : |x| ≤ ε) (hy : |y| ≤ ε)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : |z| ≤ 3*ε := by
  rw [abs_le] at *
  have hp : 0 ≤ ε := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show x-y ≤ 2*ε by linarith) ht,
        mul_le_mul_of_nonneg_right ht' (show 0 ≤ 2*ε by positivity)]
  · linarith [mul_le_mul_of_nonneg_left hw.2 ht,
        mul_le_mul_of_nonneg_left hy.2 (by linarith : 0 ≤ 1-t)]

theorem common_term (m l a c : ℝ) :
    (a*l+c)+(a*(2*m-l)+c)-2*(a*m+c) = 0 := by ring

theorem four_cost (ε : ℝ) :
    3*(3*(3*(3*ε))) = 81*ε := by ring

theorem maximal_filter (x : ℝ) :
    x*(1-x) = 1/4 - (x-1/2)^2 := by ring

theorem window_forcing (x r η : ℝ)
    (hx : |x-1/2| ≤ r) (hη : η < 1/4-r^2) :
    η < x*(1-x) := by
  rw [maximal_filter]
  rw [abs_le] at hx
  nlinarith

theorem running_separation (B C x y m c : ℝ)
    (hc : 0 < c) (h : c*(B-C) ≤ x-y) (h' : x-y ≤ m) :
    B ≤ C + m/c := by
  have a : B-C ≤ m/c := by rw [le_div_iff₀ hc]; linarith
  linarith

theorem interval_rank (x y m c : ℝ) (hc : 0 ≤ c) (hy : y ≤ 1)
    (hx : 0 ≤ x) (hm : c ≤ m) (h : m^2 ≤ x*y) :
    c^2 ≤ x := by
  nlinarith [mul_le_mul_of_nonneg_left hy hx]

end UnifiedTheory.Audit.WilsonTerminalDensity
