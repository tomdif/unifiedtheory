/-
  Algebra for WILSON_GAUGE_PROBE_COST.md. Gauge disintegration, sphere
  integration by parts, stopping and continuum limits are analytic inputs.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonGaugeProbeCost
open Real Finset

theorem sphere_laplacian {u : ℝ} (hl : -1 ≤ u) (hu : u ≤ 1) :
    3*u/(2+u)+(1-u^2)/(2+u)^2 ≤ 1 := by
  have hp : 0 < 2+u := by linarith
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 3+u)]

theorem fisher_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, f i ≤ 1) : ∑ i ∈ s, f i ≤ (s.card : ℝ) := by
  simpa using (Finset.sum_le_sum h)

theorem local_mean {n m a : ℝ} (hn : 0 ≤ n) (hm : m^2 ≤ a)
    (h : 9*m^2 ≤ n*(1-a)) : m^2 ≤ n/(n+9) := by
  rw [le_div_iff₀ (by linarith : 0 < n+9)]
  linarith only [h,mul_le_mul_of_nonneg_left hm hn]

theorem repeated_axis {m n : ℝ} (h : 1-m ≤ 9/(2*n+5)) :
    1-m^2 ≤ 18/(2*n+5) := by
  have e : 18/(2*n+5) = 2*(9/(2*n+5)) := by ring
  rw [e]
  nlinarith only [h,sq_nonneg (1-m)]

theorem site_monotonicity {n r : ℝ} (hn : 0 ≤ n) (hr : n ≤ r) :
    n/(n+9) ≤ r/(r+9) := by
  have hn' : 0 < n+9 := by linarith
  have hr' : 0 < r+9 := by linarith
  field_simp
  linarith

theorem diagonal_floor {n a : ℝ} (hn : 0 ≤ n) (ha : a ≤ n/(n+9)) :
    3+9/(9+n) ≤ 4-a := by
  have h : n/(n+9)+9/(9+n) = 1 := by
    rw [add_comm (9:ℝ) n]
    have hp : 0 < n+9 := by linarith
    field_simp
  linarith

theorem projection {m v c e : ℝ} (hv : 0 < v)
    (hc : c^2 ≤ v*(e-m^2)) : m^2+c^2/v ≤ e := by
  rw [← le_sub_iff_add_le',div_le_iff₀ hv]
  linarith

theorem reciprocal {q m e : ℝ} (hn : 0 ≤ q) (he : e ≤ 1)
    (h : m^2+q ≤ e) :
    1/(1-q/(4-m^2)) ≤ 1+q/(4-e) := by
  have ha : 0 < 4-m^2 := by linarith
  have hb : 0 < 4-m^2-q := by linarith
  have hc : 0 < 4-e := by linarith
  have hi : 1/(1-q/(4-m^2)) = 1+q/(4-m^2-q) := by
    rw [one_sub_div ha.ne']
    field_simp
    ring
  rw [hi]
  linarith only [div_le_div_of_nonneg_left hn hc (by linarith : 4-e ≤ 4-m^2-q)]

theorem count_ratio {r : ℝ} (hr : 0 ≤ r) :
    3/(3+9/(9+r)) = 1-3/(r+12) := by
  field_simp
  ring

theorem unit_loss {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ 3/(r+12) ∧ 3/(r+12) ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith : 0 < r+12)]
    linarith

theorem log_loss {x a : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/12)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    Real.log (1+(1-a)*x) ≤ (1-12/13*a)*Real.log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have hq : 0 < 1+(1-a)*x := by nlinarith
  have e := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at e
  have g : (1+(1-a)*x)/(1+x)-1 ≤ -(12/13)*a*x := by
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg ha hx)]
  linarith only [e,g,mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) ha]

theorem log_count_coefficient {r : ℝ} :
    12/13*(3/(r+12)) = 36/(13*(r+12)) := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem rate {p k u : ℝ} (hp : 1/3 ≤ p) (hk : 0 < k) :
    256*u^2/k^2 ≤ p^2*(18432*u^2/k^2)/8 := by
  have h : 1/9 ≤ p^2 := by nlinarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg u)]

theorem transfer_cost {w x y s : ℝ} (hw : w < 1) (hx : x ≤ 1)
    (h : s < (1-w)*(x+y)) : s/(1-w)-1 < y := by
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (by linarith : 0 < 1-w)]
  linarith only [h,mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1-w)]

theorem coefficient : (72:ℚ)/(13*8) = 9/13 ∧
    (1:ℚ)/2 - 1 < 0 ∧ 32*4 = (128:ℕ) := by norm_num

end UnifiedTheory.Audit.WilsonGaugeProbeCost
