/-
   Scalar deductions for signs on a physical cut and the numerical
   bootstrap after a bound on a quarter-period covariance.
   The transfer hypotheses and analytic estimates remain external.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonSlitChecks

theorem gaussian_average (s a b d p : ℝ)
    (h : a-b ≤ s) (ha : 1-d ≤ a) (hb : b ≤ p) :
    1-p ≤ s+d := by linarith

theorem bit_agreement (x p d : ℝ) (h : 1-d ≤ 1-2*p-x^2) (hp : 0 ≤ p) :
    2*p ≤ d ∧ x^2 ≤ d := by constructor <;> nlinarith [sq_nonneg x]

theorem mean_reciprocal (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 < y)
    (hz : 0 < z) (h : 1 ≤ x*w) (hw : w ≤ y/z) :
    z/y ≤ x := by
  have h' := mul_le_mul_of_nonneg_left hw hx
  field_simp at h' ⊢
  nlinarith [mul_le_mul_of_nonneg_right h hz.le]

theorem pair_cost (d e q s r : ℝ)
    (hd : d ≤ 4*e) (hq : q ≤ d) (hs : (r+s)/2 ≤ d) (hr : 0 ≤ r) :
    q ≤ 4*e ∧ s ≤ 8*e := by constructor <;> linarith

theorem charge_event (e q s : ℝ) (he : e ≤ 25/10^20)
    (hq : q ≤ 4*e) (hs : s ≤ 8*e) :
    q ≤ 1/10^18 ∧ s ≤ 99/100 := by constructor <;> linarith

theorem exponent_budget : 4*1200000*(1/10^9 : ℝ) < 1/100 := by norm_num

theorem p0_floor (p s d : ℝ) (h : 1-p ≤ s+d)
    (hs : s ≤ 99/100) (hd : d ≤ 5/1000) : 5/1000 ≤ p := by linarith

theorem clipped_first (p t : ℝ)
    (hp : 5/1000 ≤ p) (ht : p*t^2 ≤ 21/10^18) :
    t^2 < (7/10^8)^2 := by
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg t)]

theorem center_from_first (x w t r L : ℝ) (hr : 0 ≤ r)
    (hl : 0 ≤ L) (hL : L ≤ 8256*r) (ht : t ≤ 7/10^8)
    (h : x-w ≤ 2*L*t) : x-w ≤ 12/10000*r := by
  nlinarith [mul_le_mul_of_nonneg_left ht hl]

theorem entropy_step (H x w B r : ℝ) (hb : 1 ≤ B)
    (hr : r^2 = B) (hw : w ≤ 53/10) (hx : x-w ≤ 12/10000*r)
    (he : H-x ≤ 5/10^5 * B) :
    H ≤ 53/10+2/1000*B := by
  have : r ≤ B := by nlinarith [sq_nonneg (r-1)]
  linarith

theorem tail_turn (u : ℝ) (h : u ≤ 53/10+2/1000*(1+u)) :
    1+u < 7 := by linarith

theorem late_center (x w r : ℝ) (hr : r^2 ≤ 7)
    (hx : x-w ≤ 12/10000*r) : x-w < 4/1000 := by
  have : r < 3 := by nlinarith
  linarith

theorem excitation (x w v : ℝ) (hw : x-w < 4/1000)
    (hv : 30 < v-w) : 29 < v-x := by linarith

theorem total_probability (p : ℝ) (hp : p*(1/1000)^2 ≤ 21/10^18) :
    p ≤ 21/10^12 := by linarith

theorem late_entropy (p H : ℝ) (hp : p ≤ 21/10^12)
    (h : H ≤ 2*p*(57+25)) : H < 1/10^7 := by linarith

theorem earlier_trace (y b : ℝ) (h : y ≤ 8*b) (hb : b ≤ 1/10^7) :
    y ≤ 8/10^7 := by linarith

theorem purity (u y : ℝ) (h : 1-2*y ≤ u) (hy : y ≤ 8/10^7) :
    9369/10000 < u := by linarith

end UnifiedTheory.Audit.WilsonSlitChecks
