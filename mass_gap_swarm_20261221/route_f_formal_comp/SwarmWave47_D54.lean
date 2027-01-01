/-
SwarmWave47_D54.lean

Route D Wave 54 (WAVE54_FULL4D_LEAKAGE_AND_BLOCK_TILINGS.md, cleared E73):
Six zero-sorry algebraic/rational Lean 4.28.0 cores (D54-1 .. D54-6):
  1. routeD_w54_bulk_chebyshev_2_4_rate (D54-1)
  2. routeD_w54_all_cycle_tree_weight (D54-2)
  3. routeD_w54_block_tree_tiling_exponents (D54-3)
  4. routeD_w54_prism_2x2x4_beats_flat_o4 (D54-4)
  5. routeD_w54_q3_rg_invariance_identity (D54-5)
  6. routeD_w54_dimer_conditional_break_past_inv_sqrt3 (D54-6)

Strictly confined to route_f_formal_comp/. Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

namespace SwarmWave47_D54

/-- D54-1: Exact [2, 4] bulk Chebyshev rate ((2 - sqrt 2) / (2 + sqrt 2))^2 = 17 - 12 * sqrt 2 < 3/100. -/
theorem routeD_w54_bulk_chebyshev_2_4_rate :
    ((2 - Real.sqrt 2) / (2 + Real.sqrt 2)) ^ 2 = 17 - 12 * Real.sqrt 2 ∧
    17 - 12 * Real.sqrt 2 < (3 : ℝ) / 100 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 2 + Real.sqrt 2 := by positivity
  constructor
  · rw [div_pow, div_eq_iff (pow_ne_zero 2 (ne_of_gt hpos))]
    nlinarith [h2]
  · have hsq : (1697 : ℝ) / 1200 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

/-- D54-2: All-cycle tree weight identity (n/2 + 1)(2n - n/2) = (3/4) n(n + 2)
    and reciprocal 6 / ((3/4) n(n + 2)) = 8 / (n(n + 2)). -/
theorem routeD_w54_all_cycle_tree_weight (n : ℝ) (hn : n ≠ 0) (hn2 : n + 2 ≠ 0) :
    (n / 2 + 1) * (2 * n - n / 2) = (3 / 4 : ℝ) * n * (n + 2) ∧
    6 / ((3 / 4 : ℝ) * n * (n + 2)) = 8 / (n * (n + 2)) := by
  constructor
  · ring
  · have hden1 : (3 / 4 : ℝ) * n * (n + 2) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) hn) hn2
    have hden2 : n * (n + 2) ≠ 0 := mul_ne_zero hn hn2
    rw [div_eq_div_iff hden1 hden2]
    ring

/-- D54-3: Exact block-tree tiling exponents for Q_3, 2x2x3, and 2x2x4 prisms. -/
theorem routeD_w54_block_tree_tiling_exponents :
    2 * ((3 : ℚ) / 2 - 1 / 8) = 11 / 4 ∧
    2 * ((4 : ℚ) / 3 - 1 / 12) = 5 / 2 ∧
    2 * ((5 : ℚ) / 4 - 1 / 16) = 19 / 8 := by
  norm_num

/-- D54-4: 2 x 2 x 4 prism Dobrushin threshold g_Dob = sqrt 3 * (5 - sqrt 5) / 5 > 957/1000 > 9359/10000. -/
theorem routeD_w54_prism_2x2x4_beats_flat_o4 :
    (9359 : ℝ) / 10000 < (957 : ℝ) / 1000 ∧
    (957 : ℝ) / 1000 < Real.sqrt 3 * (5 - Real.sqrt 5) / 5 := by
  refine ⟨by norm_num, ?_⟩
  have h5 : Real.sqrt 5 < (22361 : ℝ) / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3 : (173205 : ℝ) / 100000 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hdiff : (27639 : ℝ) / 10000 < 5 - Real.sqrt 5 := by linarith
  have hprod : ((173205 : ℝ) / 100000) * ((27639 : ℝ) / 10000) <
      Real.sqrt 3 * (5 - Real.sqrt 5) :=
    mul_lt_mul'' h3 hdiff (by norm_num) (by norm_num)
  linarith

/-- D54-5: Exact Q_3 checkerboard RG-invariance fixed-point identity. -/
theorem routeD_w54_q3_rg_invariance_identity (x : ℝ) (hx : 1 - x ≠ 0) :
    1 - x / (1 - x) = (1 - 2 * x) / (1 - x) := by
  rw [eq_div_iff hx, sub_mul, one_mul, div_mul_cancel₀ x hx]
  ring

/-- D54-6: 2-site dimer conditional break past 1/sqrt 3 at g = 583/1000. -/
theorem routeD_w54_dimer_conditional_break_past_inv_sqrt3 :
    let g : ℚ := 583 / 1000
    (1 : ℚ) / 3 < g ^ 2 ∧
    (25 * g ^ 2) / (4 - g) < 3 - (17321 / 20000 : ℚ) * g := by
  norm_num

end SwarmWave47_D54

#print axioms SwarmWave47_D54.routeD_w54_bulk_chebyshev_2_4_rate
#print axioms SwarmWave47_D54.routeD_w54_all_cycle_tree_weight
#print axioms SwarmWave47_D54.routeD_w54_block_tree_tiling_exponents
#print axioms SwarmWave47_D54.routeD_w54_prism_2x2x4_beats_flat_o4
#print axioms SwarmWave47_D54.routeD_w54_q3_rg_invariance_identity
#print axioms SwarmWave47_D54.routeD_w54_dimer_conditional_break_past_inv_sqrt3
