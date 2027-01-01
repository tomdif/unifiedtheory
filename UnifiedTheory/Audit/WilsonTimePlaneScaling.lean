import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Checks of the algebraic scaling rates and alias sums, independent of
the analytic estimates and the transverse projection in the note. -/
namespace UnifiedTheory.Audit.WilsonTimePlaneScaling

theorem noise_step (z a : ℝ) :
    (1-z)^2 * (1-a*z) + z^2 * (1-a*(1-z)) =
      1-(1/2+a/4)*(4*z*(1-z)) := by ring

theorem noise_coefficient (u : ℝ) :
    1/2+(2/3*(1-u))/4 = 2/3*(1-u/4) := by ring

theorem contact_step (u : ℝ) :
    1/12+(1-u)/6/2 = (1-u/2)/6 := by ring

theorem tail_difference (a b c d t : ℝ) :
    (2*a*c*t + 8/7*(a*d+b*c)*t^3 + 32/31*b*d*t^5) -
    (2*a*c*(t/2) + 8/7*(a*d+b*c)*(t/2)^3 + 32/31*b*d*(t/2)^5) =
    t*(a+b*t^2)*(c+d*t^2) := by ring

theorem pythagorean (p : ℝ) :
    (3*p/5)^2+(4*p/5)^2=p^2 := by ring

theorem fourth_defect (p : ℝ) :
    p^4-(3*p/5)^4-(4*p/5)^4=(288/625)*p^4 := by ring

theorem split_limit : (288:ℝ)/625/24=12/625 := by norm_num

theorem amplitude_correction (x q : ℝ) :
    x/6 + q/24 - x/8 = (x+q)/24 := by ring

theorem full_correction (x q t : ℝ) :
    x/6 + (q/24 - x/8) + (x+q)*t/24 = (x+q)*(1+t)/24 := by ring

theorem scaled_sine_gap (r s : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1/1440) (hs : 0 ≤ s) (hs' : s ≤ 1/1440) :
    288/625/48 - 1/1440 ≤ 288/625/48+r-s ∧
    288/625/48+r-s ≤ 288/625/48 + 1/1440 := by
  constructor <;> linarith

theorem scaled_energy_gap (x y : ℝ)
    (hx : 288/625/48 - 1/1440 ≤ x) (hx' : x ≤ 288/625/48 + 1/1440)
    (hy : 7/4 ≤ y) (hy' : y ≤ 24/11) :
    1/65 < x*y ∧ x*y < 1/44 := by
  have h : 0 ≤ y := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hx h]
  · nlinarith [mul_le_mul_of_nonneg_right hx' h]

theorem two_copy_gap (x : ℝ) (hl : 1/65 < x) (hu : x < 1/44) :
    2/65 < 2*x ∧ 2*x < 1/22 := by
  constructor <;> linarith

theorem adjacent_contact (x : ℝ) : x/2 = (1/2)*x := by ring

theorem adjacent_dispersion (x : ℝ) : (x/2)^2 = (1/4)*x^2 := by ring

theorem extrapolate (x y : ℝ) :
    (4*(x+y/4)-(x+y))/3 = x := by ring

end UnifiedTheory.Audit.WilsonTimePlaneScaling
