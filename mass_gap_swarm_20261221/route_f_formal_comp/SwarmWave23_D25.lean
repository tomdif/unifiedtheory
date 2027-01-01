/-
  SwarmWave23_D25.lean — Wave 23 Machine-Checked Lean 4.28.0 Certification
  ========================================================================
  Standalone formalization of all 5 Red-Team-cleared algebraic/analytic cores
  from Route D Wave 25 (`WAVE25_PILLAR4_CLUSTER_SCORE_HESSIAN_AND_MULTILEVEL_BRIDGE.md`)
  and Route E's companion audit (`AUDIT_OPENAI_CYLINDER_SWITCH_AND_WAVE25D.md`):

    1. `routeD_w25_denom_cancel_cumulant` (`D25-1`):
         Exact denominator cancellation `(-δ / (1 + ρ)) * ((1 + ρ) * R) = -δ * R`
         in the Theorem W25-1B cluster-score cumulant identity.
    2. `routeD_w25_irred_sheet_dfs_radius` (`D25-2`, labelled explicitly as the
         irreducible-sheet DFS radius per Route E `Patch D25-2`):
         With `z_* = 2^(1/5) - 1`, proves `2 - (1 + z_*)^5 = 0` and
         `exp(-3 / (2 * 0.642)) < z_* < 0.2536`.
    3. `routeD_w25_complete_dfs_lyapunov_radius` (`D25-2b`, Route E `Patch D25-2`):
         Exact 2-parameter Lyapunov potential certification of the complete
         all-link-finalization zero-omission DFS convergence radius
         `u_* = min(((1 + β)^(1/5) - 1) / (g/β)^3, (g^(1/4) - 1) / β^3)`
         with `0.0721956 < u_* < 0.0721957` at `β = 11723/10000`, `g = 15529/10000`,
         together with both branching inequalities (`d = 1` and `d ≥ 2`) on `[0, 0.0721956]`.
    4. `routeD_w25_schur_intertwiner_norm` (`D25-3`):
         Schur's Lemma intertwiner trace normalization `Tr(c • I_d) = d * c = 1`
         implies `c = 1 / d` and `√c = 1 / √d` (Theorem W25-1E tree-fusion factor).
    5. `routeD_w25_running_error_absorption_and_tangent` (`D25-4`):
         OpenAI `RUNNING_ERROR` order-`P ≥ 24` nonlinear absorption exponent
         `1 + (5/4)(1 - P) ≤ -P - 15/4 < -P` AND strict convexity tangent lower bound
         `x^(1 - P) + (P - 1) σ x^(-P) < (x - σ)^(1 - P)` for all `P ≥ 2`, `0 < σ < x`.

  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
  All theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section

namespace SwarmWave23D25

/-! ### Core 1 (`D25-1`): Exact Denominator Cancellation in Theorem W25-1B -/

/-- Exact denominator cancellation in Route D Wave 25 Theorem W25-1B:
    for all `ρ, δ, R : ℝ` with `1 + ρ ≠ 0`, `(-δ / (1 + ρ)) * ((1 + ρ) * R) = -δ * R`. -/
theorem routeD_w25_denom_cancel_cumulant (ρ δ R : ℝ) (hρ : 1 + ρ ≠ 0) :
    (-δ / (1 + ρ)) * ((1 + ρ) * R) = -δ * R := by
  have h : (-δ / (1 + ρ)) * (1 + ρ) = -δ := div_mul_cancel₀ (-δ) hρ
  calc
    (-δ / (1 + ρ)) * ((1 + ρ) * R) = ((-δ / (1 + ρ)) * (1 + ρ)) * R := by ring
    _ = -δ * R := by rw [h]

/-! ### Core 2 (`D25-2`): Irreducible-Sheet DFS Radius & Separation (`Patch D25-2` Label) -/

/-- Irreducible-sheet DFS radius (`Patch D25-2` accurate label; see `D25-2b` for the
    complete all-link-finalization zero-omission DFS Lyapunov radius `u_* > 0.0721956`):
    with `z_* = 2^(1/5) - 1`, proves `2 - (1 + z_*)^5 = 0` and the separation
    `u_{1/2}^{HK}(0.642) = exp(-3 / (2 * 0.642)) < z_* < 0.2536`. -/
theorem routeD_w25_irred_sheet_dfs_radius :
    let zstar : ℝ := (2 : ℝ) ^ (1 / 5 : ℝ) - 1
    2 - (1 + zstar) ^ 5 = 0 ∧
    Real.exp (-3 / (2 * (642 / 1000 : ℝ))) < zstar ∧
    zstar < 2536 / 10000 := by
  dsimp only
  set zstar : ℝ := (2 : ℝ) ^ (1 / 5 : ℝ) - 1 with hz_def
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h1z : 1 + zstar = (2 : ℝ) ^ (1 / 5 : ℝ) := by
    rw [hz_def]; ring
  have h1z_nonneg : 0 ≤ 1 + zstar := by
    rw [h1z]; positivity
  have hpow5 : (1 + zstar) ^ 5 = 2 := by
    rw [h1z, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul h2pos.le]
    norm_num
  refine ⟨by linarith [hpow5], ?_, ?_⟩
  · -- Lower bound: `exp(-3 / (2 * 0.642)) < 0.1486 < zstar`
    have h5_lo : (11486 / 10000 : ℝ) ^ 5 < (1 + zstar) ^ 5 := by
      rw [hpow5]; norm_num
    have h1z_lo : (11486 / 10000 : ℝ) < 1 + zstar :=
      lt_of_pow_lt_pow_left₀ 5 h1z_nonneg h5_lo
    have hz_lo : (1486 / 10000 : ℝ) < zstar := by linarith
    have hexp_ge : ((1 + (125 / 428 : ℝ)) ^ 8) ≤ Real.exp (250 / 107 : ℝ) := by
      have h1 : 1 + (125 / 428 : ℝ) ≤ Real.exp (125 / 428 : ℝ) := by
        simpa [add_comm] using Real.add_one_le_exp (125 / 428 : ℝ)
      have hpow : (1 + (125 / 428 : ℝ)) ^ 8 ≤ (Real.exp (125 / 428 : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) h1 8
      have hmul : (Real.exp (125 / 428 : ℝ)) ^ 8 = Real.exp (250 / 107 : ℝ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      linarith
    have hnum_gt : (10000 / 1486 : ℝ) < (1 + (125 / 428 : ℝ)) ^ 8 := by norm_num
    have hexp_gt : (10000 / 1486 : ℝ) < Real.exp (250 / 107 : ℝ) := lt_of_lt_of_le hnum_gt hexp_ge
    have hexp_lt : Real.exp (-3 / (2 * (642 / 1000 : ℝ))) < 1486 / 10000 := by
      have harg : (-3 : ℝ) / (2 * (642 / 1000 : ℝ)) = -(250 / 107 : ℝ) := by norm_num
      rw [harg, Real.exp_neg]
      have hinv : (Real.exp (250 / 107 : ℝ))⁻¹ < (10000 / 1486 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) hexp_gt
      have hval : (10000 / 1486 : ℝ)⁻¹ = (1486 / 10000 : ℝ) := by norm_num
      linarith
    linarith
  · -- Upper bound: `zstar < 0.2536`
    have h5_hi : (1 + zstar) ^ 5 < (12536 / 10000 : ℝ) ^ 5 := by
      rw [hpow5]; norm_num
    have h1z_hi : 1 + zstar < (12536 / 10000 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 5 (by norm_num) h5_hi
    linarith

/-! ### Core 3 (`D25-2b`): Complete Zero-Omission DFS 2-Parameter Lyapunov Potential -/

/-- Route E `Patch D25-2` 2-parameter Lyapunov potential certification of the complete
    all-link-finalization zero-omission DFS convergence radius `u_*`:
    with `β = 11723/10000`, `g = 15529/10000`, `M₁ = g / β`, and `u₀ = 721956/10000000`,
    proves:
    (1) `u₀ < u_* < 721957/10000000`, where
        `u_* := min (((1 + β)^(1/5) - 1) / M₁^3) ((g^(1/4) - 1) / β^3)`;
    (2) for every `u ∈ [0, u₀]`, both Lyapunov branching inequalities
        `β⁻¹ * ((1 + u * M₁^3)^5 - 1) ≤ 1` (`d = 1` open-link step) and
        `g⁻¹ * (1 + u * β^3)^4 ≤ 1` (`d ≥ 2` closed-link finalization step) hold. -/
theorem routeD_w25_complete_dfs_lyapunov_radius :
    let β : ℝ := 11723 / 10000
    let g : ℝ := 15529 / 10000
    let M1 : ℝ := g / β
    let u0 : ℝ := 721956 / 10000000
    let ustar : ℝ := min (((1 + β) ^ (1 / 5 : ℝ) - 1) / M1 ^ 3) ((g ^ (1 / 4 : ℝ) - 1) / β ^ 3)
    u0 < ustar ∧
    ustar < 721957 / 10000000 ∧
    ∀ u : ℝ, 0 ≤ u → u ≤ u0 →
      β⁻¹ * ((1 + u * M1 ^ 3) ^ 5 - 1) ≤ 1 ∧ g⁻¹ * (1 + u * β ^ 3) ^ 4 ≤ 1 := by
  dsimp only
  set β : ℝ := 11723 / 10000 with hβ_def
  set g : ℝ := 15529 / 10000 with hg_def
  set M1 : ℝ := g / β with hM1_def
  set u0 : ℝ := 721956 / 10000000 with hu0_def
  have hβ_pos : 0 < β := by rw [hβ_def]; norm_num
  have hg_pos : 0 < g := by rw [hg_def]; norm_num
  have hM1_pos : 0 < M1 := by rw [hM1_def]; positivity
  have h1β_pos : 0 < 1 + β := by linarith
  have hpow5_β : ((1 + β) ^ (1 / 5 : ℝ)) ^ 5 = 1 + β := by
    rw [← Real.rpow_natCast ((1 + β) ^ (1 / 5 : ℝ)) 5, ← Real.rpow_mul h1β_pos.le]
    norm_num
  have hpow4_g : (g ^ (1 / 4 : ℝ)) ^ 4 = g := by
    rw [← Real.rpow_natCast (g ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hg_pos.le]
    norm_num
  have hbranch1_u0 : (1 + u0 * M1 ^ 3) ^ 5 < 1 + β := by
    rw [hu0_def, hM1_def, hg_def, hβ_def]; norm_num
  have hbranch2_u0 : (1 + u0 * β ^ 3) ^ 4 < g := by
    rw [hu0_def, hg_def, hβ_def]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- `u0 < ustar`
    apply lt_min
    · rw [lt_div_iff₀ (pow_pos hM1_pos 3)]
      have h5 : (1 + u0 * M1 ^ 3) ^ 5 < ((1 + β) ^ (1 / 5 : ℝ)) ^ 5 := by
        rw [hpow5_β]; exact hbranch1_u0
      have h1 : 1 + u0 * M1 ^ 3 < (1 + β) ^ (1 / 5 : ℝ) :=
        lt_of_pow_lt_pow_left₀ 5 (by positivity) h5
      linarith
    · rw [lt_div_iff₀ (pow_pos hβ_pos 3)]
      have h4 : (1 + u0 * β ^ 3) ^ 4 < (g ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [hpow4_g]; exact hbranch2_u0
      have h1 : 1 + u0 * β ^ 3 < g ^ (1 / 4 : ℝ) :=
        lt_of_pow_lt_pow_left₀ 4 (by positivity) h4
      linarith
  · -- `ustar < 721957 / 10000000` (via the second branch `g^(1/4)`)
    apply lt_of_le_of_lt (min_le_right _ _)
    rw [div_lt_iff₀ (pow_pos hβ_pos 3)]
    have h4_hi : (g ^ (1 / 4 : ℝ)) ^ 4 < (1 + (721957 / 10000000 : ℝ) * β ^ 3) ^ 4 := by
      rw [hpow4_g, hg_def, hβ_def]; norm_num
    have h1_hi : g ^ (1 / 4 : ℝ) < 1 + (721957 / 10000000 : ℝ) * β ^ 3 :=
      lt_of_pow_lt_pow_left₀ 4 (by positivity) h4_hi
    linarith
  · -- Both Lyapunov branching inequalities on `[0, u0]`
    intro u hu0 hu_le
    constructor
    · have hbase : 1 + u * M1 ^ 3 ≤ 1 + u0 * M1 ^ 3 := by
        have hmul : u * M1 ^ 3 ≤ u0 * M1 ^ 3 :=
          mul_le_mul_of_nonneg_right hu_le (pow_nonneg hM1_pos.le 3)
        linarith
      have hnonneg : 0 ≤ 1 + u * M1 ^ 3 := by positivity
      have hpow : (1 + u * M1 ^ 3) ^ 5 ≤ (1 + u0 * M1 ^ 3) ^ 5 :=
        pow_le_pow_left₀ hnonneg hbase 5
      have hle : (1 + u * M1 ^ 3) ^ 5 - 1 ≤ β := by linarith [hbranch1_u0]
      calc
        β⁻¹ * ((1 + u * M1 ^ 3) ^ 5 - 1) ≤ β⁻¹ * β :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hβ_pos.le)
        _ = 1 := inv_mul_cancel₀ hβ_pos.ne'
    · have hbase : 1 + u * β ^ 3 ≤ 1 + u0 * β ^ 3 := by
        have hmul : u * β ^ 3 ≤ u0 * β ^ 3 :=
          mul_le_mul_of_nonneg_right hu_le (pow_nonneg hβ_pos.le 3)
        linarith
      have hnonneg : 0 ≤ 1 + u * β ^ 3 := by positivity
      have hpow : (1 + u * β ^ 3) ^ 4 ≤ (1 + u0 * β ^ 3) ^ 4 :=
        pow_le_pow_left₀ hnonneg hbase 4
      have hle : (1 + u * β ^ 3) ^ 4 ≤ g := by linarith [hbranch2_u0]
      calc
        g⁻¹ * (1 + u * β ^ 3) ^ 4 ≤ g⁻¹ * g :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hg_pos.le)
        _ = 1 := inv_mul_cancel₀ hg_pos.ne'

/-! ### Core 4 (`D25-3`): Schur's Lemma Intertwiner Operator-Norm Normalization -/

/-- Schur's Lemma intertwiner trace normalization (Theorem W25-1E):
    for any dimension `d ≥ 1` and scalar `c : ℝ`, the scalar matrix `c • I_d` satisfies
    `Tr(c • I_d) = d * c`, and unit trace `Tr(c • I_d) = 1` forces `c = 1 / d` and
    operator norm `√c = 1 / √d`. -/
theorem routeD_w25_schur_intertwiner_norm (d : ℕ) (hd : 1 ≤ d) (c : ℝ) :
    Matrix.trace (c • (1 : Matrix (Fin d) (Fin d) ℝ)) = (d : ℝ) * c ∧
    (Matrix.trace (c • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 →
      c = 1 / (d : ℝ) ∧ Real.sqrt c = 1 / Real.sqrt (d : ℝ)) := by
  have htr : Matrix.trace (c • (1 : Matrix (Fin d) (Fin d) ℝ)) = (d : ℝ) * c := by
    simp [Matrix.trace, Matrix.diag]
  refine ⟨htr, ?_⟩
  intro h1
  rw [htr] at h1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc : c = 1 / (d : ℝ) := eq_one_div_of_mul_eq_one_right h1
  refine ⟨hc, ?_⟩
  rw [hc, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-! ### Core 5 (`D25-4`): `RUNNING_ERROR` Absorption Exponent & Strict Convexity Tangent -/

/-- OpenAI `RUNNING_ERROR` order-`P ≥ 24` nonlinear absorption exponent
    `1 + (5/4)(1 - P) ≤ -P - 15/4 < -P` AND strict convexity tangent lower bound
    `x^(1 - P) + (P - 1) σ x^(-P) < (x - σ)^(1 - P)` for all `P ≥ 2`, `0 < σ < x`. -/
theorem routeD_w25_running_error_absorption_and_tangent :
    (∀ P : ℕ, 24 ≤ P →
      1 + (5 / 4 : ℝ) * (1 - (P : ℝ)) ≤ -(P : ℝ) - 15 / 4 ∧
      -(P : ℝ) - 15 / 4 < -(P : ℝ)) ∧
    (∀ P : ℕ, 2 ≤ P → ∀ x σ : ℝ, 0 < σ → σ < x →
      x ^ (1 - (P : ℤ)) + ((P : ℝ) - 1) * σ * x ^ (-(P : ℤ)) < (x - σ) ^ (1 - (P : ℤ))) := by
  constructor
  · intro P hP
    have hPR : (24 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    constructor <;> linarith
  · intro P hP x σ hσ hσx
    set m : ℕ := P - 1 with hm_def
    have hm1 : 1 ≤ m := by omega
    have hm0 : m ≠ 0 := by omega
    have hP_eq : P = m + 1 := by omega
    have hP_real : (P : ℝ) - 1 = (m : ℝ) := by
      have : (P : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hP_eq
      linarith
    have h1P_int : (1 : ℤ) - (P : ℤ) = -(m : ℤ) := by omega
    have hnegP_int : -(P : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
    have hx_pos : 0 < x := lt_trans hσ hσx
    have hxσ_pos : 0 < x - σ := sub_pos.mpr hσx
    rw [h1P_int, hnegP_int, hP_real, zpow_neg, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, zpow_natCast]
    -- Factor out `(x ^ m)⁻¹ > 0`
    have hxm_pos : 0 < x ^ m := pow_pos hx_pos m
    have hxm_inv_pos : 0 < (x ^ m)⁻¹ := inv_pos.mpr hxm_pos
    have hlhs : (x ^ m)⁻¹ + (m : ℝ) * σ * (x ^ (m + 1))⁻¹ =
        (x ^ m)⁻¹ * (1 + (m : ℝ) * (σ / x)) := by
      rw [pow_succ, mul_inv]
      ring
    have hrhs : ((x - σ) ^ m)⁻¹ = (x ^ m)⁻¹ * (x / (x - σ)) ^ m := by
      rw [div_pow, div_eq_mul_inv]
      have hcancel : (x ^ m)⁻¹ * x ^ m = 1 := inv_mul_cancel₀ hxm_pos.ne'
      calc
        ((x - σ) ^ m)⁻¹ = 1 * ((x - σ) ^ m)⁻¹ := by ring
        _ = ((x ^ m)⁻¹ * x ^ m) * ((x - σ) ^ m)⁻¹ := by rw [hcancel]
        _ = (x ^ m)⁻¹ * (x ^ m * ((x - σ) ^ m)⁻¹) := by ring
    rw [hlhs, hrhs]
    apply mul_lt_mul_of_pos_left _ hxm_inv_pos
    -- Elementary chain: `1 + m * (σ / x) ≤ (1 + σ / x)^m < (x / (x - σ))^m`
    set s : ℝ := σ / x with hs_def
    have hs_pos : 0 < s := div_pos hσ hx_pos
    have hbern : 1 + (m : ℝ) * s ≤ (1 + s) ^ m := by
      have hm2_neg : (-2 : ℝ) ≤ s := by linarith
      simpa [add_comm] using one_add_mul_le_pow hm2_neg m
    have hratio : 1 + s < x / (x - σ) := by
      rw [lt_div_iff₀ hxσ_pos, hs_def]
      have hσ2 : 0 < σ ^ 2 / x := div_pos (sq_pos_of_pos hσ) hx_pos
      have hident : (1 + σ / x) * (x - σ) = x - σ ^ 2 / x := by
        field_simp [hx_pos.ne']
        ring
      linarith
    have hpow_strict : (1 + s) ^ m < (x / (x - σ)) ^ m :=
      pow_lt_pow_left₀ hratio (by linarith) hm0
    exact lt_of_le_of_lt hbern hpow_strict

/-! ### Complete Axiom Audit (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms routeD_w25_denom_cancel_cumulant
#print axioms routeD_w25_irred_sheet_dfs_radius
#print axioms routeD_w25_complete_dfs_lyapunov_radius
#print axioms routeD_w25_schur_intertwiner_norm
#print axioms routeD_w25_running_error_absorption_and_tangent

end SwarmWave23D25
