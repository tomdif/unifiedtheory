import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra for WILSON_CURRENT_SUBDIVISION. -/
namespace UnifiedTheory.Audit.WilsonCurrentSubdivision

theorem singleton_balance (a b c d : ℝ) (h : a+b+c+d=0) :
    (7*a/3)^2+(b/3-2*a/3)^2+(c/3-2*a/3)^2+(d/3-2*a/3)^2 =
    ((a^2+b^2+c^2+d^2)+64*a^2)/9 := by
  have e : (a+b+c+d)*a=0 := by rw [h, zero_mul]
  linarith

theorem pair_balance (x c d : ℝ) (h : x+c+d=0) :
    2*(2*x/3)^2+(2*c/3-x/3)^2+(2*d/3-x/3)^2 =
    (4*(c^2+d^2)+14*x^2)/9 := by
  have e : (x+c+d)*x=0 := by rw [h, zero_mul]
  linarith

theorem pair_tally (a b c d : ℝ) (h : a+b+c+d=0) :
    (a+b)^2+(a+c)^2+(a+d)^2+(b+c)^2+(b+d)^2+(c+d)^2 =
    2*(a^2+b^2+c^2+d^2) := by
  have e : (a+b+c+d)^2=0 := by rw [h]; norm_num
  linarith

theorem triple_balance (x : ℝ) :
    3*(-x/3)^2+x^2=4*x^2/3 := by ring

theorem square_gain : ((16:ℝ)+68+40+12)/(9*16)=17/18 := by norm_num

theorem mean_channel : ((4:ℝ)+4)/16=1/2 := by norm_num

theorem adjacent_even (x y : ℝ) :
    (-4*x/3+(7/3)*((x+y)/2))/2 = -x/12+7*y/12 := by ring

theorem adjacent_one (x y a b : ℝ) :
    (x/3-2*a/3+2*((x+y)/2+(a+b)/2)/3)/2 =
    x/3-a/6+(y+b)/6 := by ring

theorem adjacent_two (x a b : ℝ) :
    (x+a/3-(a+b)/6)/2=x/2+(a-b)/12 := by ring

theorem adjacent_worst : (1:ℝ)/3+1/6+2/6=5/6 := by norm_num

theorem two_step_gain :
    (7:ℝ)/3*(5/6)=35/18 ∧ (4:ℝ)^2/3^2<35/18 ∧ (35:ℝ)/18<2 := by norm_num

theorem propagate (x y z r : ℝ) (hy : 0 ≤ y)
    (h : z ≤ max (4/3*y) (35/18*x)) (hr : 4/3 ≤ r)
    (hx : 35/18*x ≤ r*y) : z ≤ r*y := by
  exact h.trans (max_le (mul_le_mul_of_nonneg_right hr hy) hx)

theorem normalization (n : ℝ) : n^2*n=n^3 := by ring

end UnifiedTheory.Audit.WilsonCurrentSubdivision
