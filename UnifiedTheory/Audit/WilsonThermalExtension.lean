/-
Checks for WILSON_THERMAL_EXTENSION.md.
The Wilson law, analytic translation estimates and spectral limit are outside this file.
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonThermalExtension

noncomputable def cost (L z : ℝ) : ℝ := min 1 (Real.sqrt (max z 0 / L))

theorem cost_range (L z : ℝ) : 0 ≤ cost L z ∧ cost L z ≤ 1 :=
  ⟨le_min zero_le_one (Real.sqrt_nonneg _), min_le_left _ _⟩

theorem cost_add {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    cost L (x + y) ≤ cost L x + cost L y := by
  have hn (z : ℝ) : 0 ≤ max z 0 / L := div_nonneg (le_max_right _ _) hL.le
  have hp : max (x + y) 0 ≤ max x 0 + max y 0 :=
    max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  by_cases hx : 1 ≤ Real.sqrt (max x 0 / L)
  · have ha : cost L x = 1 := min_eq_left hx
    linarith [(cost_range L (x + y)).2, (cost_range L y).1]
  by_cases hy : 1 ≤ Real.sqrt (max y 0 / L)
  · have ha : cost L y = 1 := min_eq_left hy
    linarith [(cost_range L (x + y)).2, (cost_range L x).1]
  unfold cost
  rw [min_eq_right (le_of_not_ge hx), min_eq_right (le_of_not_ge hy)]
  apply le_trans (min_le_right _ _)
  apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
  apply le_trans (div_le_div_of_nonneg_right hp hL.le)
  rw [add_div]
  nlinarith only [Real.sq_sqrt (hn x), Real.sq_sqrt (hn y),
    mul_nonneg (Real.sqrt_nonneg (max x 0 / L)) (Real.sqrt_nonneg (max y 0 / L))]

/-- Apply this twice in each step of the conditional likelihood telescope. -/
theorem discard_cost {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    cost L x ≤ cost L (x + y) + cost L (-y) := by
  simpa using cost_add hL (x + y) (-y)

theorem cost_difference {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    |cost L x - cost L y| ≤ Real.sqrt (|x - y| / L) := by
  have aux (u v : ℝ) : cost L u - cost L v ≤ Real.sqrt (|u - v| / L) := by
    have h := cost_add hL v (u - v)
    rw [add_sub_cancel] at h
    have h' : cost L (u - v) ≤ Real.sqrt (|u - v| / L) := by
      apply le_trans (min_le_right _ _)
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (max_le (le_abs_self _) (abs_nonneg _)) hL.le)
    linarith
  have h := aux y x
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith, aux x y⟩

/-- Comparing the truncated square roots at two different volume scales. -/
theorem smaller_scale {L M : ℝ} (hM : 0 < M) (h : M ≤ L) (z : ℝ) :
    cost M z ≤ Real.sqrt (L / M) * cost L z := by
  have hL := lt_of_lt_of_le hM h
  unfold cost
  by_cases hz : 1 ≤ Real.sqrt (max z 0 / L)
  · rw [min_eq_left hz, mul_one]
    exact le_trans (min_le_left _ _) (Real.one_le_sqrt.mpr ((one_le_div hM).mpr h))
  rw [min_eq_right (le_of_not_ge hz), ← Real.sqrt_mul (div_nonneg hL.le hM.le)]
  have heq : L / M * (max z 0 / L) = max z 0 / M := by field_simp
  rw [heq]
  exact min_le_right _ _

/-- A finite comparison law with p/q ≤ a outside the exceptional set.
The test event is an arbitrary finite set S. -/
theorem likelihood_split {ι : Type*} (S : Finset ι) (p q bad : ι → ℝ) (a : ℝ)
    (h : ∀ i ∈ S, p i ≤ bad i + a * q i) :
    ∑ i ∈ S, p i ≤ (∑ i ∈ S, bad i) + a * ∑ i ∈ S, q i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum h

/-- The signed sum of (7) and the bound from the earlier mean sandwich. -/
theorem eight_means {pos neg τ e : ℝ} (h₁ : pos ≤ 2 * τ + 6 * e)
    (h₂ : neg - pos ≤ 3 * τ + 2 * e) : pos + neg ≤ 7 * τ + 14 * e := by linarith

theorem eight_errors (d : Fin 8 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    ∑ i, Real.sqrt (2 * d i) ≤ 4 * Real.sqrt (∑ i, d i) := by
  have h := Real.sum_sqrt_mul_sqrt_le (f := fun _ : Fin 8 => (2:ℝ))
    (g := d) Finset.univ (fun _ => by norm_num) hd
  have ht : Real.sqrt (16:ℝ) = 4 := by
    rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  simpa [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ht, show (8:ℝ) * 2 = 16 by norm_num] using h

/-- The low part of the original information bound (9). -/
theorem low_cost {L t z : ℝ} (hL : 0 < L) (ht : t ≤ L)
    (hz : 0 ≤ z) (hzt : z ≤ t) : z ≤ Real.sqrt (t * L) * cost L z := by
  have ht0 := hz.trans hzt
  unfold cost
  rw [max_eq_left hz, min_eq_right (Real.sqrt_le_one.mpr
      ((div_le_one hL).mpr (hzt.trans ht))), ← Real.sqrt_mul (mul_nonneg ht0 hL.le)]
  have heq : t * L * (z / L) = t * z := by field_simp
  rw [heq]
  apply Real.le_sqrt_of_sq_le
  simpa [sq] using mul_le_mul_of_nonneg_right hzt hz

end UnifiedTheory.Audit.WilsonThermalExtension
