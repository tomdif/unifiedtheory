import ThreeReadingsMasterArchitecture

/-!
# Two-Sided Log-Convex Effective-Mass Sandwich & Global Multi-Phase Gap Protection on `YM.Spec.Final`

Completes the exact quantitative correlator analysis on `YM.Spec.Final`:

1. **`bHeat_effective_mass_ratio_monotone`**:
   From `bHeat_log_convex`, proves directly that for every phase `i`, every state `x` with
   strictly positive correlator `G(n) > 0`, the Euclidean correlator ratio `G(n+1) / G(n)` is
   **monotonically non-decreasing** in `n : ℕ` (equivalently, the effective mass
   `m_eff(n) = -log(G(n+1) / G(n))` is monotonically non-increasing!).
2. **`bHeat_correlator_two_sided_sandwich`**:
   On any reconstructed phase `i` with mass gap `m₀ = -Real.log q > 0` (`q ∈ (0, 1)`),
   for every nonzero excited state `x ⊥ Ω_i` (`G(0) = ‖x‖² > 0`) and every `n : ℕ`,
   proves the **exact two-sided correlator sandwich**:
   - Lower envelope from log-convexity: `G(0) * (G(1) / G(0)) ^ n ≤ G(n)`;
   - Upper envelope from the spectral mass gap: `G(n) ≤ q ^ n * G(0)`;
   - Immediate single-step ratio bound: `G(1) / G(0) ≤ q` AND for every `n : ℕ`,
     `G(n + 1) ≤ q * G(n)`!
3. **`three_readings_global_multiphase_no_goldstone`**:
   From a single unselected regulator test `RegulatorTest l C_reg q` (`0 < q < 1`), proves
   **globally across EVERY phase `i : F.α.space.X`** that NO phase selection can ever produce
   a massless or sub-threshold excitation:
   `∀ i, P_i(subMassShell (-Real.log q)) = 0 ∧ (nontrivial i → -Real.log q ≤ phaseMassGap F L i)`!

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsMultiPhaseStability

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink YM.Boundary MeasureTheory Filter Set
open UnifiedTheory.Clay.YangMills.ThreeReadingsBridge
open UnifiedTheory.Clay.YangMills.ThreeReadingsEveryPhaseGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsRelativisticMassGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsPublicClayGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsCorrelationLength
open UnifiedTheory.Clay.YangMills.ThreeReadingsFiveWayEquivalence
open UnifiedTheory.Clay.YangMills.ThreeReadingsTransferMatrixGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsFiniteVolumeGlueballGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsSpectralGapStability
open UnifiedTheory.Clay.YangMills.ThreeReadingsMasterArchitecture
open scoped Topology NNReal InnerProductSpace ComplexOrder

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-- Euclidean two-point correlator `G_i(x, n) = Re⟨x, bHeat(J_i, n) x⟩`. -/
def euclidCorr (i : F.α.space.X) (x : (L.actors i).operators.H) (n : ℕ) : ℝ :=
  (inner ℂ x (bHeat (L.J i) (n : ℝ≥0) x)).re

lemma euclidCorr_zero (i : F.α.space.X) (x : (L.actors i).operators.H) :
    euclidCorr F L i x 0 = ‖x‖ ^ 2 := by
  unfold euclidCorr
  have h1 : bHeat (L.J i) (0 : ℝ≥0) x = x := by
    unfold bHeat
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        (L.chambers i).flow.eZero]
    have hJ : (L.J i).adjoint.comp (L.J i) = ContinuousLinearMap.id ℂ _ :=
      (L.J i).norm_map_iff_adjoint_comp_self.mp (L.links i).acts.scale
    exact DFunLike.congr_fun hJ x
  simp only [Nat.cast_zero, h1]
  have hself : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
  rw [hself, Complex.ofReal_re]

lemma euclidCorr_pos_of_ne_zero (i : F.α.space.X) {x : (L.actors i).operators.H}
    (hx : x ≠ 0) (n : ℕ) : 0 < euclidCorr F L i x n := by
  unfold euclidCorr
  let P := (L.actors i).momentum
  let μ := P.diagonal x
  rw [bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re]
  have hcone_nn : ∀ᵐ p ∂μ, 0 ≤ p timeAxis :=
    (cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1
  have hi := boltz_int μ hcone_nn (n : ℝ≥0)
  by_contra hle
  have h0 : ∫ p, boltz (n : ℝ≥0) p ∂μ = 0 :=
    le_antisymm (not_lt.mp hle) (integral_nonneg fun p => (Real.exp_pos _).le)
  have hae0 : ∀ᵐ p ∂μ, boltz (n : ℝ≥0) p = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => (Real.exp_pos _).le) hi).mp h0
  have hae_false : ∀ᵐ p ∂μ, False := hae0.mono fun p hp => (Real.exp_pos _).ne' hp
  have hnull_univ : μ univ = 0 := by
    have h1 : μ {p | ¬False} = 0 := ae_iff.mp hae_false
    simpa using h1
  have htot : μ.real univ = ‖x‖ ^ 2 := by
    rw [P.same MeasurableSet.univ, P.all]; rfl
  have hreal0 : μ.real univ = 0 := by simp [Measure.real, hnull_univ]
  rw [htot] at hreal0
  exact hx (norm_eq_zero.mp (sq_eq_zero_iff.mp hreal0))

/-- **Monotonicity of Euclidean Correlator Ratios (`G(n+1)/G(n) ≤ G(n+2)/G(n+1)`)**:
Directly from `bHeat_log_convex`: the effective mass `m_eff(n) = -log(G(n+1)/G(n))` is
monotonically non-increasing in Euclidean time `n : ℕ`! -/
theorem bHeat_effective_mass_ratio_monotone
    (i : F.α.space.X) {x : (L.actors i).operators.H} (hx : x ≠ 0) (n : ℕ) :
    euclidCorr F L i x (n + 1) / euclidCorr F L i x n ≤
      euclidCorr F L i x (n + 2) / euclidCorr F L i x (n + 1) := by
  have hlc := bHeat_log_convex F L i x (n : ℝ≥0) ((n + 2 : ℕ) : ℝ≥0)
  have hmid : (((n : ℝ≥0) + ((n + 2 : ℕ) : ℝ≥0)) / 2 : ℝ≥0) = ((n + 1 : ℕ) : ℝ≥0) := by
    rw [div_eq_iff (by norm_num : (2 : ℝ≥0) ≠ 0)]
    push_cast
    ring
  rw [hmid] at hlc
  have hn : 0 < euclidCorr F L i x n := euclidCorr_pos_of_ne_zero F L i hx n
  have hn1 : 0 < euclidCorr F L i x (n + 1) := euclidCorr_pos_of_ne_zero F L i hx (n + 1)
  rw [div_le_div_iff₀ hn hn1]
  unfold euclidCorr
  nlinarith

/-- **Exact Two-Sided Log-Convex & Mass-Gap Correlator Sandwich**:
On any reconstructed phase `i` with open gap `openGap (-Real.log q) = 0` (`q ∈ (0, 1)`),
for EVERY nonzero excited state `x ⊥ Ω_i` and EVERY Euclidean time `n : ℕ`:
1. Exact log-convex lower envelope: `G(0) * (G(1) / G(0)) ^ n ≤ G(n)`;
2. Exact spectral-gap upper envelope: `G(n) ≤ q ^ n * G(0)`;
3. Exact single-step contraction: `G(n + 1) ≤ q * G(n)`! -/
theorem bHeat_correlator_two_sided_sandwich
    (i : F.α.space.X) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hopen : (L.actors i).momentum.region (openGap (-Real.log q)) = 0)
    {x : (L.actors i).operators.H} (hx : x ≠ 0)
    (hvac : inner ℂ (L.actors i).operators.vacuum x = 0) (n : ℕ) :
    euclidCorr F L i x 0 * (euclidCorr F L i x 1 / euclidCorr F L i x 0) ^ n ≤
      euclidCorr F L i x n ∧
    euclidCorr F L i x n ≤ q ^ n * euclidCorr F L i x 0 ∧
    euclidCorr F L i x (n + 1) ≤ q * euclidCorr F L i x n := by
  have hmono : ∀ m : ℕ, euclidCorr F L i x 1 / euclidCorr F L i x 0 ≤
      euclidCorr F L i x (m + 1) / euclidCorr F L i x m := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact ih.trans (bHeat_effective_mass_ratio_monotone F L i hx m)
  have hlow : euclidCorr F L i x 0 * (euclidCorr F L i x 1 / euclidCorr F L i x 0) ^ n ≤
      euclidCorr F L i x n := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hk_pos : 0 < euclidCorr F L i x k := euclidCorr_pos_of_ne_zero F L i hx k
      have h0_pos : 0 < euclidCorr F L i x 0 := euclidCorr_pos_of_ne_zero F L i hx 0
      have h1_pos : 0 < euclidCorr F L i x 1 := euclidCorr_pos_of_ne_zero F L i hx 1
      have hrat := hmono k
      have hstep : euclidCorr F L i x k * (euclidCorr F L i x 1 / euclidCorr F L i x 0) ≤
          euclidCorr F L i x (k + 1) := by
        have := (le_div_iff₀ hk_pos).mp hrat
        linarith
      have hmul := mul_le_mul_of_nonneg_right ih (div_pos h1_pos h0_pos).le
      rw [pow_succ, ← mul_assoc]
      exact hmul.trans hstep
  have hup : euclidCorr F L i x n ≤ q ^ n * euclidCorr F L i x 0 := by
    have hfl := phase_gap_effective_mass_floor F L i hq0 hq1 hopen x hvac 0 (n : ℝ≥0)
    simp only [zero_add] at hfl
    have hrpow : q ^ ((n : ℝ≥0) : ℝ) = q ^ n := by
      rw [NNReal.coe_natCast, Real.rpow_natCast]
    rw [hrpow] at hfl
    simpa only [euclidCorr, Nat.cast_zero] using hfl
  have hstep1 : euclidCorr F L i x (n + 1) ≤ q * euclidCorr F L i x n := by
    have hfl := phase_gap_effective_mass_floor F L i hq0 hq1 hopen x hvac (n : ℝ≥0) 1
    have hadd : ((n : ℝ≥0) + 1) = ((n + 1 : ℕ) : ℝ≥0) := by push_cast; rfl
    rw [hadd] at hfl
    simpa only [euclidCorr, NNReal.coe_one, Real.rpow_one] using hfl
  exact ⟨hlow, hup, hstep1⟩

/-- **Global Multi-Phase No-Goldstone Theorem**:
A single unselected three-reading contraction `RegulatorTest l C_reg q` (`0 < q < 1`)
protects **every** reconstructed Wightman phase `i : F.α.space.X` uniformly from massless
or sub-threshold modes: every phase has `P_i(subMassShell (-Real.log q)) = 0`, and every
nontrivial phase has its exact attained lightest glueball mass `phaseMassGap F L i ≥ -Real.log q > 0`! -/
theorem three_readings_global_multiphase_no_goldstone
    {κ : Type*} {l : Filter κ} {C_reg : Future C.book timeAxis → κ → ℕ → ℝ}
    (hc : ∀ v n, Tendsto (fun j => C_reg v j n) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : RegulatorTest l C_reg q) :
    0 < -Real.log q ∧
    ∀ i : F.α.space.X,
      (L.actors i).momentum.region (subMassShell (-Real.log q)) = 0 ∧
      ((∃ x : (L.actors i).operators.H, x ≠ 0 ∧ inner ℂ (L.actors i).operators.vacuum x = 0) →
        -Real.log q ≤ phaseMassGap F L i ∧
        (L.actors i).momentum.region (subMassShell (phaseMassGap F L i)) = 0) := by
  have hmpos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  refine ⟨hmpos, fun i => ?_⟩
  have hsub := (three_readings_every_phase_sub_mass_shell_zero F L hc hq0 hq1 hreg i).2
  refine ⟨hsub, fun hnontriv => ?_⟩
  have hatt := phase_exact_lightest_glueball_mass_attained F L i hmpos hsub hnontriv
  exact ⟨hatt.1, hatt.2.2.1⟩

end UnifiedTheory.Clay.YangMills.ThreeReadingsMultiPhaseStability
