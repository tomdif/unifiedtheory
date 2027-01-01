import DirectSU2WilsonTransferOpenLemmaAndNonCircularFrontierSynthesis

/-! The explicit high-field compression error on a Wave 24 trajectory.
The estimates are per trajectory and eventual in the stage. They give
no contraction estimate for the retained excited transfer operator. -/

namespace YangMillsMassGap.PhysicalWilsonCompressionError

open Filter Topology
open UnifiedTheory.Clay.YangMills
open WilsonTimeSlab WilsonHighFieldNormalization WilsonHighFieldReduction
open DirectSU2WilsonTransferOpenLemmaAndNonCircularFrontierSynthesis

/-- A finite-volume inequality which only needs a positive bare coupling. -/
theorem sqrt_rate_le_volume_exp (n : ℕ) [NeZero n] {β : ℝ} (hβ : 0 < β) :
    Real.sqrt (rate n β (shrinkingThreshold β)) ≤
      Real.exp (-(56 * Real.log 5) * (n : ℝ)^3) := by
  have hl : Real.log 5 ≤ Real.log (2*β+5) :=
    Real.log_le_log (by norm_num) (by linarith)
  have henv : β * WilsonGroundSlabEnergy.envelope β =
      1568/β + (28/3) * Real.log (2*β+5) := by
    unfold WilsonGroundSlabEnergy.envelope
    field_simp
  have hfloor : (28/3) * Real.log 5 ≤ β * WilsonGroundSlabEnergy.envelope β := by
    rw [henv]
    linarith [show 0 ≤ 1568 / β by positivity]
  have hlinks : links n = (n : ℝ)^3 * 3 := by
    simp [links, SpatialVertex, Fintype.card_prod, ZMod.card]
  rw [rate, shrinkingThreshold, hlinks, Real.sqrt_eq_rpow, ← Real.exp_mul]
  apply Real.exp_le_exp.mpr
  have hb := mul_le_mul_of_nonneg_right hfloor (show 0 ≤ (n : ℝ)^3 by positivity)
  linarith only [show (28/3) * Real.log 5 * (n : ℝ)^3 ≤
    β * WilsonGroundSlabEnergy.envelope β * (n : ℝ)^3 from hb]

/-- Every real mesh power dominates the block error along each expanding trajectory. -/
theorem block_error_isLittleO_mesh_rpow (T : PhysicalWeakCouplingTrajectory) (s : ℝ) :
    Asymptotics.IsLittleO atTop
      (fun j => 2 * (T.k j : ℝ) *
        Real.sqrt (rate (T.n j) (T.β j) (shrinkingThreshold (T.β j))))
      (fun j => T.a j ^ s) := by
  let c := 56 * Real.log 5
  have hc : 0 < c := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hx : Tendsto (fun j => (T.a j)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨T.ha_zero, Eventually.of_forall T.ha_pos⟩)
  have hu : Tendsto (fun j => 2*T.t₀ *
      (((T.a j)⁻¹)^(s+1) * Real.exp (-c * (T.a j)⁻¹))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s+1) c hc).comp hx).const_mul
        (2*T.t₀)
  apply Asymptotics.isLittleO_of_tendsto (fun j h => ((Real.rpow_pos_of_pos (T.ha_pos j) s).ne' h).elim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun j => by
      exact div_nonneg (by positivity) (Real.rpow_pos_of_pos (T.ha_pos j) s).le
  · filter_upwards [T.hvol_atTop.eventually_ge_atTop 1] with j hj
    have ha := T.ha_pos j
    have hn : 1 ≤ (T.n j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (T.n j))
    have hsmall : (T.a j)⁻¹ ≤ (T.n j : ℝ) := by
      rw [← one_div, div_le_iff₀ ha]
      exact hj
    have hcub : (T.n j : ℝ) ≤ (T.n j : ℝ)^3 := by
      calc
        _ = (T.n j : ℝ)^1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hn (by decide : 1 ≤ 3)
    have he : Real.sqrt (rate (T.n j) (T.β j) (shrinkingThreshold (T.β j))) ≤
        Real.exp (-c * (T.a j)⁻¹) :=
      (sqrt_rate_le_volume_exp _ (T.hβ_pos j)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hsmall.trans hcub) (neg_nonpos.mpr hc.le)))
    have hk : (T.k j : ℝ) = T.t₀ * (T.a j)⁻¹ := by
      rw [← T.hblock_time j, mul_assoc, mul_inv_cancel₀ ha.ne', mul_one]
    calc
      _ ≤ (2 * (T.k j : ℝ) * Real.exp (-c * (T.a j)⁻¹)) / T.a j^s :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
          (Real.rpow_pos_of_pos ha s).le
      _ = _ := by
        rw [hk, Real.rpow_add_one (inv_ne_zero ha.ne') s, Real.inv_rpow ha.le]
        ring

/-- A strict physical-rate margin for the retained block absorbs the error on a tail. -/
theorem eventually_absorb_block_error (T : PhysicalWeakCouplingTrajectory)
    (q : ℕ → ℝ) {Δ Δ' : ℝ} (hΔ : Δ' < Δ)
    (hq : ∀ᶠ j in atTop, q j ≤ Real.exp (-Δ * T.t₀)) :
    ∀ᶠ j in atTop, q j + 2 * (T.k j : ℝ) *
      Real.sqrt (rate (T.n j) (T.β j) (shrinkingThreshold (T.β j))) ≤
        Real.exp (-Δ' * T.t₀) := by
  have herr : Tendsto (fun j => 2 * (T.k j : ℝ) *
      Real.sqrt (rate (T.n j) (T.β j) (shrinkingThreshold (T.β j)))) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, div_one] using
      (block_error_isLittleO_mesh_rpow T 0).tendsto_div_nhds_zero
  have hmargin : 0 < Real.exp (-Δ' * T.t₀) - Real.exp (-Δ * T.t₀) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hΔ) T.ht₀_pos))
  filter_upwards [hq, herr.eventually_lt_const hmargin] with j hj he
  linarith

/-- The numeric error alone can be arbitrarily large at a prescribed finite box
when the fixed-time constraint is met by setting the mesh to the time divided by k. -/
theorem finite_box_block_error_unbounded (n : ℕ) [NeZero n] (β B : ℝ) :
    ∃ k : ℕ, 0 < k ∧ B < 2*(k : ℝ)*Real.sqrt (rate n β (shrinkingThreshold β)) := by
  let w := Real.sqrt (rate n β (shrinkingThreshold β))
  have hw : 0 < w := Real.sqrt_pos.2 (Real.exp_pos _)
  obtain ⟨m, hm⟩ := exists_nat_gt (B/(2*w))
  refine ⟨m+1, Nat.succ_pos _, ?_⟩
  have hg := (div_lt_iff₀ (show 0 < 2*w by positivity)).mp hm
  change B < 2 * ((m+1 : ℕ) : ℝ) * w
  push_cast
  nlinarith only [hg, hw]

end YangMillsMassGap.PhysicalWilsonCompressionError
