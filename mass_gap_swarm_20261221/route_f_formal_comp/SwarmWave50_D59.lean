/-
SwarmWave50_D59.lean

Route D Wave 59 (WAVE59_B1_DIMER_CUBE_FLOOR_AND_121_FUSION.md, cleared E88 with Patch D59-1):
Six zero-sorry algebraic/rational Lean 4.28.0 cores (D59-1 .. D59-6):
  1. routeD_w59_pythagorean_radial_dominance (D59-1)
  2. routeD_w59_weighted_barta_173_1920_and_eq6 (D59-2 — Patch D59-1 strictly enforced!)
  3. routeD_w59_dimer_1step_068_beats_2_3 (D59-3)
  4. routeD_w59_four_color_square_indep_0495_236x_115 (D59-4)
  5. routeD_w59_disjoint_slab_variance_identity (D59-5)
  6. routeD_w59_extensive_R1_obstruction_L501 (D59-6)

Strictly confined to route_f_formal_comp/. Zero sorry, zero admit, zero native_decide.
-/
import Mathlib

namespace SwarmWave50_D59

/-- D59-1: Exact Pythagorean triple (3, 4, 5) for tilted S^3 diffusion gap and 1-line radial
    dominance V_2(t) - V_1(t) = a * (2/5) r (r/5 + k t) >= 0. -/
theorem routeD_w59_pythagorean_radial_dominance (r k t a : ℝ) :
    let V1 := 3 + 5 * k * t ^ 2 + a * ((4 / 25 : ℝ) * r ^ 2 - k - (3 / 5 : ℝ) * r * k * t - k ^ 2 * t ^ 2)
    let V2 := 3 + 5 * k * t ^ 2 + a * ((6 / 25 : ℝ) * r ^ 2 - k - (1 / 5 : ℝ) * r * k * t - k ^ 2 * t ^ 2)
    (V2 - V1 = a * (2 / 5 : ℝ) * r * (r / 5 + k * t)) ∧
    (((3 : ℝ) / 5) ^ 2 + 16 / 25 = 1) ∧
    (0 ≤ a → 0 ≤ r → 0 ≤ k → k ≤ r / 5 → -1 ≤ t → t ≤ 1 → 0 ≤ V2 - V1) := by
  dsimp only
  refine ⟨by ring, by norm_num, ?_⟩
  intro ha hr hk hkr ht1 ht2
  have hid :
      (3 + 5 * k * t ^ 2 + a * ((6 / 25 : ℝ) * r ^ 2 - k - (1 / 5 : ℝ) * r * k * t - k ^ 2 * t ^ 2)) -
      (3 + 5 * k * t ^ 2 + a * ((4 / 25 : ℝ) * r ^ 2 - k - (3 / 5 : ℝ) * r * k * t - k ^ 2 * t ^ 2)) =
      a * (2 / 5 : ℝ) * r * (r / 5 + k * t) := by ring
  rw [hid]
  have hkt : -(r / 5) ≤ k * t := by nlinarith
  have hfac : 0 ≤ r / 5 + k * t := by linarith
  positivity

/-- D59-2 (Patch D59-1 ENFORCED): Exact rational small-r weighted-Barta coefficient
    13/144 - 1/(15*384) = 173/1920 satisfying (173/1920)*(1115/100) = 38579/38400 > 1,
    AND exact sharpened #121 Eq. (6) polynomial factorization. -/
theorem routeD_w59_weighted_barta_173_1920_and_eq6 :
    ((13 : ℚ) / 144 - 1 / (15 * 384) = 173 / 1920) ∧
    ((173 : ℚ) / 1920 * (1115 / 100) = 38579 / 38400) ∧
    ((38579 : ℚ) / 38400 > 1) ∧
    (∀ S x K a b0 a1 a2 b1 g1 d : ℝ, S ≠ 0 → d ≠ 0 →
      let R := S + x ^ 2
      let Q := R ^ 2 + S * (4 * a1 * x ^ 2 + 8 * b1 * x + 4 * g1) + 2 * a2 * (1 - 1 / d) * S ^ 2
      let u := 2 * K - a / S - 4 * b0 * a1
      let v := (K - 2 * b0 * a2 * (1 - 1 / d)) * S - a - 4 * b0 * g1
      (K + b0) * R ^ 2 - (a * R + b0 * Q) =
        S * ((K / S) * x ^ 4 + u * x ^ 2 - 8 * b0 * b1 * x + v)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro S x K a b0 a1 a2 b1 g1 d hS hd
  dsimp only
  field_simp [hS, hd]
  ring

/-- D59-3: Exact 1-step dimer vs single-spin pure-rational beat at g = 68/100 > 2/3
    using CF3 upper bound u_3(g) = g / (4 + g^2/(6 + g^2/8)). -/
theorem routeD_w59_dimer_1step_068_beats_2_3 :
    let g : ℚ := 68 / 100
    let u3 : ℚ := g / (4 + g ^ 2 / (6 + g ^ 2 / 8))
    g > 2 / 3 ∧ (5 / 4 : ℚ) * g * (1 + u3) < 1 ∧ (3 / 2 : ℚ) * g > 1 := by
  dsimp only
  norm_num

/-- D59-4: 4-color square-independent sublattice pure-rational + exp certification beating #115
    by > 2.35x at B = 2.30, G = 0.94, s = 669/100, t = 18, ε = 495/1000. -/
theorem routeD_w59_four_color_square_indep_0495_236x_115 :
    let s : ℝ := 669 / 100
    let t : ℝ := 18
    let eps : ℝ := 495 / 1000
    let L1_pow8 : ℝ := (s / (s - 1)) ^ 8 * (s / (s + 3 * t)) ^ 12
    let zt_sq : ℝ := (1 - (3 : ℝ) / 64 / t) ^ 2 / (((22 : ℝ) / 7) * (32 * t) ^ 3)
    ((((106 : ℝ) / 25) ^ 4 * L1_pow8) ^ 2 * Real.exp (2 * t * eps) < zt_sq) ∧
    (eps / ((21 : ℝ) / 100) > 235 / 100) := by
  dsimp only
  refine ⟨?_, by norm_num⟩
  have hlt18 : 2 * (18 : ℝ) * (495 / 1000) < 18 := by norm_num
  have hexp_lt : Real.exp (2 * (18 : ℝ) * (495 / 1000)) < Real.exp 18 :=
    Real.exp_lt_exp.mpr hlt18
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpow18 : (Real.exp 1) ^ (18 : ℕ) < (2.7182818286 : ℝ) ^ (18 : ℕ) :=
    pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hexp18 : (Real.exp 1) ^ (18 : ℕ) = Real.exp 18 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp18] at hpow18
  have hexp_ub : Real.exp (2 * (18 : ℝ) * (495 / 1000)) < (2.7182818286 : ℝ) ^ (18 : ℕ) :=
    lt_trans hexp_lt hpow18
  have hpos : (0 : ℝ) < (((106 : ℝ) / 25) ^ 4 *
      (((669 : ℝ) / 100 / ((669 : ℝ) / 100 - 1)) ^ 8 *
        ((669 : ℝ) / 100 / ((669 : ℝ) / 100 + 3 * 18)) ^ 12)) ^ 2 := by positivity
  have hnum :
      ((((106 : ℝ) / 25) ^ 4 *
        (((669 : ℝ) / 100 / ((669 : ℝ) / 100 - 1)) ^ 8 *
          ((669 : ℝ) / 100 / ((669 : ℝ) / 100 + 3 * 18)) ^ 12)) ^ 2) *
        (2.7182818286 : ℝ) ^ (18 : ℕ) <
      (1 - (3 : ℝ) / 64 / 18) ^ 2 / (((22 : ℝ) / 7) * (32 * 18) ^ 3) := by norm_num
  nlinarith

/-- D59-5: Exact #107 disjoint-slab variance identity (Thm W59-2A). -/
theorem routeD_w59_disjoint_slab_variance_identity (Vm Cs : ℝ) :
    (2 * Vm + 2 * Cs = 4 * Cs + 2 * (Vm - Cs)) ∧
    (Cs ≤ Vm → 4 * Cs ≤ 2 * Vm + 2 * Cs) := by
  exact ⟨by ring, fun h => by linarith⟩

/-- D59-6: Exact extensive R = 1 obstruction on L = 501 (Obstruction W59-2B). -/
theorem routeD_w59_extensive_R1_obstruction_L501 :
    ((4 * 501 : ℝ) ^ 3 * Real.exp (-(376 / 100 : ℝ)) > 10 ^ 8) := by
  have he : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hpow4 : (Real.exp 1) ^ (4 : ℕ) < (2.7182818286 : ℝ) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have hexp4 : (Real.exp 1) ^ (4 : ℕ) = Real.exp 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp4] at hpow4
  have hlt4 : Real.exp (376 / 100 : ℝ) < Real.exp 4 := Real.exp_lt_exp.mpr (by norm_num)
  have hub : Real.exp (376 / 100 : ℝ) < (2.7182818286 : ℝ) ^ (4 : ℕ) := lt_trans hlt4 hpow4
  have hpos : (0 : ℝ) < Real.exp (376 / 100 : ℝ) := Real.exp_pos _
  rw [gt_iff_lt, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ hpos]
  have hnum : (10 : ℝ) ^ 8 * (2.7182818286 : ℝ) ^ (4 : ℕ) < (4 * 501 : ℝ) ^ 3 := by norm_num
  nlinarith

#print axioms routeD_w59_pythagorean_radial_dominance
#print axioms routeD_w59_weighted_barta_173_1920_and_eq6
#print axioms routeD_w59_dimer_1step_068_beats_2_3
#print axioms routeD_w59_four_color_square_indep_0495_236x_115
#print axioms routeD_w59_disjoint_slab_variance_identity
#print axioms routeD_w59_extensive_R1_obstruction_L501

end SwarmWave50_D59
