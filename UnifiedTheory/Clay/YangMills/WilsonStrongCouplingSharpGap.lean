/-
A wider strong-coupling transfer gap for the original SU(2) Wilson lattice.

The sharp conditional influence `β·sqrt(cosh(12β))` per shared square
(`WilsonCylinderSharpInfluence`) replaces the oscillation coefficient `2β`.
The same random-color update, locality and spectral bridge then give a
volume-independent excited-to-top spectral ratio whenever
`18 β sqrt(cosh(12β)) < 1`, in particular for every `0 ≤ β < 1/20`
(the previous module needed `β < 1/36`). This is a regulated lattice
result at strong coupling, not a continuum construction.
-/
import UnifiedTheory.Clay.YangMills.WilsonCylinderSharpInfluence
import UnifiedTheory.Clay.YangMills.WilsonStrongCouplingTransferGap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonStrongCouplingSharpGap
noncomputable section
open MeasureTheory WilsonCylinderGeometry WilsonCylinderConditionalInfluence
open WilsonCylinderContraction WilsonCylinderUpdateLocality WilsonSingleLinkStaples
open ReversibleLocalClustering ParallelOscillation WilsonCylinderSharpInfluence
open WilsonSlabOperator WilsonSlabContraction WilsonCylinderContraction TransferEnergySurvival

/-- Total sharp influence of all neighbours of one link. -/
def alpha (β : ℝ) : ℝ := 18 * (β * Real.sqrt (Real.cosh (12 * β)))

/-- The sharp auxiliary update rate, independent of the lattice volume. -/
def sharpRate (β : ℝ) : ℝ := 1 - (1 - alpha β) / 8

theorem alpha_nonneg (β : ℝ) (hβ : 0 ≤ β) : 0 ≤ alpha β := by unfold alpha; positivity

theorem sharpRate_eq_colorRate (β : ℝ) :
    sharpRate β = colorRate (Color := WilsonCylinderColors.Color) (alpha β) := by
  unfold sharpRate colorRate
  rw [WilsonCylinderColors.color_card]
  norm_num

theorem sharpRate_nonneg (β : ℝ) (hβ : 0 ≤ β) : 0 ≤ sharpRate β := by
  rw [sharpRate_eq_colorRate]
  exact colorRate_nonneg _ (alpha_nonneg β hβ)

theorem sharpRate_pos (β : ℝ) (hβ : 0 ≤ β) : 0 < sharpRate β := by
  unfold sharpRate; have := alpha_nonneg β hβ; linarith

theorem sharpRate_lt_one (β : ℝ) (h : alpha β < 1) : sharpRate β < 1 := by
  unfold sharpRate; linarith

/-- `exp (9/50) ≤ 100/81`, used to control `cosh(12β)` on `β < 1/20`. -/
theorem exp_small_le : Real.exp (9 / 50) ≤ 100 / 81 := by
  have h := Real.add_one_le_exp (-(9 / 50 : ℝ))
  have hpos := Real.exp_pos (9 / 50 : ℝ)
  have hmul : Real.exp (9 / 50) * Real.exp (-(9 / 50)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

/-- The explicit range: every `0 ≤ β < 1/20` has total sharp influence below one. -/
theorem alpha_lt_one (β : ℝ) (hβ : 0 ≤ β) (hsmall : β < 1 / 20) : alpha β < 1 := by
  have hc : Real.cosh (12 * β) ≤ (10 / 9) ^ 2 := by
    calc Real.cosh (12 * β) ≤ Real.exp ((12 * β) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
      _ ≤ Real.exp (9 / 50) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ 100 / 81 := exp_small_le
      _ = (10 / 9) ^ 2 := by norm_num
  have hs : Real.sqrt (Real.cosh (12 * β)) ≤ 10 / 9 := by
    rw [show (10 / 9 : ℝ) = Real.sqrt ((10 / 9) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt hc
  unfold alpha
  nlinarith

variable (n : ℕ) [NeZero n]

section Cylinder
variable (L : ℕ)
local instance linkDecidableEq'' : DecidableEq (Link n L) := Classical.decEq _
local instance colorDecidableEq'' : DecidableEq WilsonCylinderColors.Color := Classical.decEq _
local instance coordinateProbability'' (β : ℝ) (a : Link n L) (U : State n L) :
    IsProbabilityMeasure (coordinateLaw n L β U a) := coordinateLaw_probability n L β U a

theorem centered_moment_bound (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n)
    (F : C(State n L, ℝ)) (hmean : (∫ U, F U ∂law n L β) = 0) (k : ℕ) :
    |∫ U, F U * updateIterate (update n L β heven) k F U ∂law n L β| ≤
      (2 * Fintype.card (Link n L) * ‖F‖ ^ 2) * sharpRate β ^ k := by
  simpa only [← sharpRate_eq_colorRate] using
    stationary_correlation_uniform (fun a V => coordinateLaw n L β V a)
      (WilsonCylinderColors.color n L heven)
      (sharpCoefficient n L β)
      (sharpLocalInfluence n L β hβ heven)
      (sharpCoefficient_nonneg n L β hβ)
      (update n L β heven) (update_eq_colorAverage n L β heven) (law n L β)
      (update_stationary n L β heven) F hmean (alpha β) (alpha_nonneg β hβ)
      (sharpCoefficient_row_le n L β hβ) k

theorem centered_norm_contraction (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n)
    (F : C(State n L, ℝ)) (hmean : (∫ U, F U ∂law n L β) = 0) :
    ‖ContinuousMap.toLp 2 (law n L β) ℝ (update n L β heven F)‖ ≤
      sharpRate β * ‖ContinuousMap.toLp 2 (law n L β) ℝ F‖ := by
  apply ContinuousUpdateContraction.norm_le_of_moments (law n L β) (update n L β heven)
    (update_reversible n L β heven) F (sharpRate β)
    (2 * Fintype.card (Link n L) * ‖F‖^2) (sharpRate_nonneg β hβ)
  intro k
  simpa only [ContinuousUpdateGap.pairing, iterate_eq] using
    centered_moment_bound n L β hβ heven F hmean k

theorem covariance_supnorm_bound (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n)
    (F G : C(State n L, ℝ)) (A B : Finset (Link n L))
    (hF : DependsOn (F : State n L → ℝ) (A : Set (Link n L)))
    (hG : DependsOn (G : State n L → ℝ) (B : Set (Link n L)))
    (d : ℕ) (hsep : ∀ j, j < d → Disjoint (neighborhood n L A j) B) :
    |GibbsCrossCovariance.covariance (law n L β) F G| ≤
      (4 * ‖F‖ * ‖G‖) * sharpRate β^d := by
  have hnorm : |GibbsCrossCovariance.covariance (law n L β) F G| ≤
      sharpRate β^d * ‖ContinuousMap.toLp 2 (law n L β) ℝ (centered (law n L β) F)‖ *
        ‖ContinuousMap.toLp 2 (law n L β) ℝ (centered (law n L β) G)‖ := by
    rw [GibbsCrossCovariance.covariance_eq_centered _ F G F.continuous G.continuous]
    exact ReversibleLocalClustering.covariance_norm_bound (law n L β) (update n L β heven)
      (update_stationary n L β heven) (sharpRate β) (sharpRate_nonneg β hβ)
      (centered_norm_contraction n L β hβ heven) (neighborhood n L)
      (fun F A hF k => iterate_dependsOn n L β hβ heven F A hF k)
      (fun F G A B hAB hF hG => disjoint_pairing_eq_update n L β heven A B hAB F G hF hG)
      F G A B hF hG d hsep
  calc
    _ ≤ _ := hnorm
    _ ≤ sharpRate β^d * (2 * ‖F‖) * (2 * ‖G‖) := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_left (centered_norm_le (law n L β) F)
          (pow_nonneg (sharpRate_nonneg β hβ) d))
        (centered_norm_le (law n L β) G) (norm_nonneg _)
      exact mul_nonneg (pow_nonneg (sharpRate_nonneg β hβ) d)
        (mul_nonneg (by norm_num) (norm_nonneg F))
    _ = _ := by ring

theorem slice_covariance_bound (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n)
    (s t : Fin (L + 1)) (F G : C(WilsonSlabOperator.Slice n, ℝ))
    (d : ℕ) (hgap : s.val + d ≤ t.val) :
    |GibbsCrossCovariance.covariance (law n L β)
      (WilsonCylinderClustering.sliceObservable n L s F)
      (WilsonCylinderClustering.sliceObservable n L t G)| ≤
        (4 * ‖F‖ * ‖G‖) * sharpRate β^d := by
  have h := covariance_supnorm_bound n L β hβ heven
    (WilsonCylinderClustering.sliceObservable n L s F)
    (WilsonCylinderClustering.sliceObservable n L t G)
    (sliceSupport n L s) (sliceSupport n L t)
    (slice_observable_dependsOn n L s F) (slice_observable_dependsOn n L t G)
    d (fun j hj => sliceSupport_separation n L s t d j hgap hj)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sharpRate_nonneg β hβ) d))
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (WilsonCylinderClustering.sliceObservable_norm_le n L s F)
      (by norm_num))
    (WilsonCylinderClustering.sliceObservable_norm_le n L t G) (norm_nonneg _) (by positivity)
end Cylinder

/-- Uniform decay of actual interior connected correlations at the sharp rate. -/
theorem interior_covariance_bound (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n)
    (F G : C(WilsonSlabOperator.Slice n, ℝ)) (j k : ℕ) :
    |WilsonInteriorVacuum.covariance n β j k F G| ≤ (4 * ‖F‖ * ‖G‖) * sharpRate β^k := by
  rw [WilsonCylinderClustering.interior_covariance_eq]
  apply slice_covariance_bound n (j + k + j) β hβ heven _ _ F G k
  simp only [WilsonCylinderGluing.mark, WilsonCylinderGluing.secondMark]
  omega

theorem cylinderDecay (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n) :
    WilsonCylinderSpectralBridge.CylinderDecay n β (sharpRate β) := by
  intro F
  refine ⟨4 * ‖F‖^2, fun j k => ?_⟩
  simpa only [pow_two, mul_assoc] using interior_covariance_bound n β hβ heven F F j k

/-- The sharp rate contracts the original transfer on the vacuum-orthogonal space. -/
theorem full_orthogonal_contraction (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n)
    (v : Hilbert n) (hv : inner ℂ (WilsonVacuumConvergence.vacuum n β hβ) v = 0) :
    ‖normalized n β v‖ ≤ sharpRate β * ‖v‖ :=
  WilsonCylinderSpectralBridge.full_orthogonal_contraction n β hβ (sharpRate β)
    (sharpRate_nonneg β hβ) (cylinderDecay n β hβ heven) v hv

/-- Excited-to-top spectral ratio of the original transfer, with no volume factor. -/
theorem spectral_ratio (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n) (ρ : ℝ)
    (hspec : ρ ∈ spectrum ℝ (transfer n β)) (hρ : ρ ≠ ‖transfer n β‖) :
    |ρ / ‖transfer n β‖| ≤ sharpRate β :=
  WilsonCylinderSpectralBridge.spectral_ratio n β hβ (sharpRate β)
    (sharpRate_nonneg β hβ) (cylinderDecay n β hβ heven) ρ hspec hρ

/-- **Wider strong-coupling gap.** For `0 ≤ β < 1/20` every excited spectral value of the
original Wilson transfer is strictly separated from the top, uniformly in spatial volume. -/
theorem spectral_ratio_lt_one (β : ℝ) (hβ : 0 ≤ β) (hsmall : β < 1 / 20)
    (heven : 2 ∣ n) (ρ : ℝ) (hspec : ρ ∈ spectrum ℝ (transfer n β))
    (hρ : ρ ≠ ‖transfer n β‖) : |ρ / ‖transfer n β‖| < 1 :=
  (spectral_ratio n β hβ heven ρ hspec hρ).trans_lt
    (sharpRate_lt_one β (alpha_lt_one β hβ hsmall))

/-- Dimensionless lattice energy floor per transfer step at the sharp rate. -/
def energyFloor (β : ℝ) : ℝ := -Real.log (sharpRate β)

omit [NeZero n] in
theorem energyFloor_pos (β : ℝ) (hβ : 0 ≤ β) (hsmall : β < 1 / 20) :
    0 < energyFloor β :=
  neg_pos.mpr (Real.log_neg (sharpRate_pos β hβ) (sharpRate_lt_one β (alpha_lt_one β hβ hsmall)))

theorem lattice_energy_lower (β : ℝ) (hβ : 0 ≤ β) (heven : 2 ∣ n) (ρ : ℝ)
    (hρpos : 0 < ρ) (hspec : ρ ∈ spectrum ℝ (transfer n β))
    (hρ : ρ ≠ ‖transfer n β‖) :
    energyFloor β ≤ -Real.log (ρ / ‖transfer n β‖) := by
  have hl := (PositiveKernelGroundState.transfer_top_eigenvector n β hβ).1
  have hr : 0 < ρ / ‖transfer n β‖ := div_pos hρpos hl
  have hb := spectral_ratio n β hβ heven ρ hspec hρ
  rw [abs_of_pos hr] at hb
  exact neg_le_neg (Real.log_le_log hr hb)

/-- The sharp rate is never worse than the earlier oscillation rate. -/
theorem sharpRate_le_rate (β : ℝ) (hβ : 0 ≤ β) (hsmall : β < 1 / 20) :
    sharpRate β ≤ WilsonCylinderContraction.rate β := by
  have hc : Real.cosh (12 * β) ≤ (10 / 9) ^ 2 := by
    calc Real.cosh (12 * β) ≤ Real.exp ((12 * β) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
      _ ≤ Real.exp (9 / 50) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ 100 / 81 := exp_small_le
      _ = (10 / 9) ^ 2 := by norm_num
  have hs : Real.sqrt (Real.cosh (12 * β)) ≤ 10 / 9 := by
    rw [show (10 / 9 : ℝ) = Real.sqrt ((10 / 9) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt hc
  unfold sharpRate alpha WilsonCylinderContraction.rate
  nlinarith

end
end UnifiedTheory.Clay.YangMills.WilsonStrongCouplingSharpGap
