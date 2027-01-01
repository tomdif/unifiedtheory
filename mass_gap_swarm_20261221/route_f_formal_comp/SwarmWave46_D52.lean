/-
  SwarmWave46_D52.lean
  Route F (Agent 6) — Wave 46 Lean 4.28.0 Certification of Route D Wave 52
  (`D52-1` .. `D52-6`, cleared by Route E Wave 71 `AUDIT_WAVE71_52D_AND_23A_PROMO.md`).

  Includes the 3-line Universal `S^3` Zero-Metastability trace identity (`D52-4`)
  and exact `S^1` cycle mountain-pass barrier certificates (`D52-6`).

  Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
  Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace SwarmWave46D52

/-! ### D52-1: Exact `s = 0` Heat-Bath Spectral Variance Identity -/

theorem routeD_w52_s0_hb_spectral_variance (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (4 + 10 * ε + 2 * ε ^ 2) - (2 + 2 * ε) ^ 2 = 2 * ε * (1 - ε) ∧
    0 ≤ 2 * ε * (1 - ε) := by
  exact ⟨by ring, by nlinarith⟩

/-! ### D52-2: Exact Chebyshev Contraction Rate on `[2, 6]` -/

theorem routeD_w52_chebyshev_contraction_2_6 :
    ((Real.sqrt 6 - Real.sqrt 2) / (Real.sqrt 6 + Real.sqrt 2)) ^ 2 = 7 - 4 * Real.sqrt 3 ∧
    (277 / 40 : ℝ) ^ 2 < 48 ∧
    7 - 4 * Real.sqrt 3 < 3 / 40 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hprod : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    have h23 : Real.sqrt 6 * Real.sqrt 2 = Real.sqrt (6 * 2) := (Real.sqrt_mul (by norm_num) 2).symm
    rw [h23]
    have : (6 * 2 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hden : Real.sqrt 6 + Real.sqrt 2 ≠ 0 := by linarith
  have hid : ((Real.sqrt 6 - Real.sqrt 2) / (Real.sqrt 6 + Real.sqrt 2)) ^ 2 =
      7 - 4 * Real.sqrt 3 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)]
    nlinarith [hsq2, hsq3, hsq6, hprod]
  have hrat : (277 / 40 : ℝ) ^ 2 < 48 := by norm_num
  have hineq : 7 - 4 * Real.sqrt 3 < 3 / 40 := by
    have h4sq3 : (277 / 40 : ℝ) < 4 * Real.sqrt 3 := by
      have hsq : (4 * Real.sqrt 3) ^ 2 = 48 := by nlinarith [hsq3]
      nlinarith
    linarith
  exact ⟨hid, hrat, hineq⟩

/-! ### D52-3: `#100` `L = 8192` Exact Arithmetic Parameters -/

theorem routeD_w52_seam_poisson_L8192_arithmetic :
    (8183 : ℝ) ^ 2 - 4 = 66961485 ∧
    (24 : ℝ) / 66961485 < 36 / (10 ^ 8 : ℝ) ∧
    (3 : ℝ) / 8192 < 1 / 2500 := by
  norm_num

/-! ### D52-4: Universal `S^{d-1}` Hessian Trace Factorization (3-Line `S^3` Zero-Metastability!) -/

theorem routeD_w52_universal_sphere_hessian_trace_factorization
    (d c : ℝ) (hc2 : c ≤ 1) :
    (d - 1) * c - (d - 2 + c ^ 2) = -(1 - c) * ((d - 2) - c) ∧
    ((4 - 1 : ℝ) * c - (4 - 2 + c ^ 2) = -(1 - c) * (2 - c)) ∧
    ((4 - 1 : ℝ) * c - (4 - 2 + c ^ 2) ≤ -(1 - c)) ∧
    ((2 - 1 : ℝ) * c - (2 - 2 + c ^ 2) = c * (1 - c)) := by
  refine ⟨by ring, by ring, ?_, by ring⟩
  have h1mc : 0 ≤ 1 - c := by linarith
  have h2mc : 1 ≤ 2 - c := by linarith
  nlinarith

/-! ### D52-5: Exact Tree Weight Monotonicity Bound -/

theorem routeD_w52_tree_weight_monotonicity (m D : ℝ) (hD : D ≤ m - 1) :
    m * (m + 1) - (D + 1) * (2 * m - D) = (m - 1 - D) * (m - D) ∧
    (D + 1) * (2 * m - D) ≤ m * (m + 1) := by
  have hid : m * (m + 1) - (D + 1) * (2 * m - D) = (m - 1 - D) * (m - D) := by ring
  have hnn : 0 ≤ (m - 1 - D) * (m - D) := mul_nonneg (by linarith) (by linarith)
  exact ⟨hid, by linarith⟩

/-! ### D52-6: Exact `S^1` Cycle Mountain-Pass Barrier Separation & Rational Lower Bounds (`C_5, C_6, C_8`) -/

theorem routeD_w52_S1_cycle_barriers (n : ℝ) (hn : 5 ≤ n) :
    (n - 3) / (n - 2) - 2 / n = (n - 1) * (n - 4) / (n * (n - 2)) ∧
    0 < (n - 3) / (n - 2) - 2 / n ∧
    (9 / 200 : ℝ) < (5 * Real.sqrt 5 - 11) / 4 ∧
    (17 / 100 : ℝ) < 3 - 2 * Real.sqrt 2 ∧
    (46 / 100 : ℝ) < 4 * Real.sqrt 2 - 3 * Real.sqrt 3 := by
  have hn_pos : 0 < n := by linarith
  have hnm2_pos : 0 < n - 2 := by linarith
  have hsep : (n - 3) / (n - 2) - 2 / n = (n - 1) * (n - 4) / (n * (n - 2)) := by
    have h1 : n - 2 ≠ 0 := ne_of_gt hnm2_pos
    have h2 : n ≠ 0 := ne_of_gt hn_pos
    field_simp [h1, h2]
    ring
  have hsep_pos : 0 < (n - 3) / (n - 2) - 2 / n := by
    rw [hsep]
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hn_pos hnm2_pos)
  have hC5 : (9 / 200 : ℝ) < (5 * Real.sqrt 5 - 11) / 4 := by
    have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5s : (559 / 50 : ℝ) < 5 * Real.sqrt 5 := by
      have : (5 * Real.sqrt 5) ^ 2 = 125 := by nlinarith [hsq5]
      have : (559 / 50 : ℝ) ^ 2 < 125 := by norm_num
      nlinarith
    linarith
  have hC6 : (17 / 100 : ℝ) < 3 - 2 * Real.sqrt 2 := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h2s : 2 * Real.sqrt 2 < (283 / 100 : ℝ) := by
      have : (2 * Real.sqrt 2) ^ 2 = 8 := by nlinarith [hsq2]
      have : (8 : ℝ) < (283 / 100 : ℝ) ^ 2 := by norm_num
      nlinarith
    linarith
  have hC8 : (46 / 100 : ℝ) < 4 * Real.sqrt 2 - 3 * Real.sqrt 3 := by
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h42 : (56568 / 10000 : ℝ) < 4 * Real.sqrt 2 := by
      have : (4 * Real.sqrt 2) ^ 2 = 32 := by nlinarith [hsq2]
      have : (56568 / 10000 : ℝ) ^ 2 < 32 := by norm_num
      nlinarith
    have h33 : 3 * Real.sqrt 3 < (51962 / 10000 : ℝ) := by
      have : (3 * Real.sqrt 3) ^ 2 = 27 := by nlinarith [hsq3]
      have : (27 : ℝ) < (51962 / 10000 : ℝ) ^ 2 := by norm_num
      nlinarith
    linarith
  exact ⟨hsep, hsep_pos, hC5, hC6, hC8⟩

#print axioms routeD_w52_s0_hb_spectral_variance
#print axioms routeD_w52_chebyshev_contraction_2_6
#print axioms routeD_w52_seam_poisson_L8192_arithmetic
#print axioms routeD_w52_universal_sphere_hessian_trace_factorization
#print axioms routeD_w52_tree_weight_monotonicity
#print axioms routeD_w52_S1_cycle_barriers

end SwarmWave46D52
