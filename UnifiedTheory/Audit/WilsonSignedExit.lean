/-
Scalar inequalities used in the negative-rectangle test.
The construction of the invariant functions, stochastic estimates and
rational checks are in WILSON_SIGNED_EXIT and its companion script.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSignedExit

theorem coefficient_bounds :
    (7116:ℝ)/100000 * (1 - 12/100) > 6/100 ∧
    (99:ℝ)/100 * (1 - (1/100)*(102/100)/(2*(6/100))) > 89/100 ∧
    (4:ℝ)/5*(89/100) - 8/25*(106/100) > 36/100 := by norm_num

theorem harmonic (f m a b : ℝ) :
    (f-m)*(a-b) = f*a-f*b-m*a+m*b := by ring

theorem radial_error (h : ℝ) (hn : 0 ≤ h) (hs : h ≤ 1/100) :
    h^2/2*(102/100)*(6/100) ≤ 85/1000*h*(6/100)^2 := by
  nlinarith [mul_le_mul_of_nonneg_left hs hn]

theorem signed_test (h w z : ℝ) (hn : 0 < h) (hs : h ≤ 1/100)
    (hw : 0 < w) (hu : w ≤ 100/99)
    (hz : z ≤ -h*(6/100)^2+h^2/2*(102/100)*(6/100)) :
    z/w ≤ -(89/100)*h*(6/100)^2 := by
  apply (div_le_iff₀ hw).2
  linarith [radial_error h (le_of_lt hn) hs, mul_le_mul_of_nonneg_left hu (le_of_lt hn)]

theorem test_mgf (z v h : ℝ) (hn : 0 ≤ h)
    (hz : z ≤ -(89/100)*h*(6/100)^2)
    (hv : v ≤ (106/100)*(6/100)^2) :
    1+(4/5*h)*z+(4/5*h)^2/2*v ≤ 1-36/100*(6/100)^2*h^2 := by
  linarith [mul_le_mul_of_nonneg_left hz hn,
    mul_le_mul_of_nonneg_left hv (sq_nonneg h), sq_nonneg h]

theorem variation (p q v h : ℝ) (hp : 0 ≤ p) (hq : q ≤ -(89/100)*h*(6/100)^2)
    (hv : p-q ≤ 8*v) : (89/100)*h*(6/100)^2/8 ≤ v := by linarith

theorem cross_minor (l r m : ℝ) (a : 0 ≤ l)
    (c : l < m) (d : r < m) : l+r-2*m < 0 ∧ 0 < m := by
  constructor <;> linarith

theorem gap_direction (u v w x : ℝ) (hv : 0 < v) (hu : u ≤ w) (hw : w ≤ v*x) :
    u/v ≤ x := by
  apply (div_le_iff₀ hv).2
  linarith

theorem packing (t n k : ℝ) (ht : t ≤ 9*n) (hk : 1 ≤ 25*k)
    (hn : 0 ≤ n) : t ≤ 225*n*k := by
  linarith [mul_le_mul_of_nonneg_left hk hn]

end UnifiedTheory.Audit.WilsonSignedExit
