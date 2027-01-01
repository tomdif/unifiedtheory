import ThreeReadingsSpectralClusteringRate

/-!
# Relativistic Excited-State Spectral-Measure Support & Lightest-Glueball Essential Infimum on `YM.Spec.Final`

Proves the complete spectral-measure support dichotomy on EVERY nontrivial gapped reconstructed
Wightman phase `i : F.α.space.X` of `F : YM.Spec.Final C o S` (`L : EveryPhase.Almanac F`):

1. **`phase_excited_spectral_support_above_phaseMassGap`**:
   For EVERY excited state `x ⊥ Ω_i` on a nontrivial gapped phase `i` (`M_gap := phaseMassGap F L i`),
   the diagonal spectral measure `μ_x := (L.actors i).momentum.diagonal x` puts ZERO mass below
   `M_gap` in BOTH rest-frame energy AND Lorentz-invariant squared mass:
   - `μ_x {p : E4 | p timeAxis < M_gap} = 0` (`∀ᵐ p ∂μ_x, M_gap ≤ p timeAxis`);
   - `μ_x {p : E4 | YM.Mink.m p < M_gap ^ 2} = 0` (`∀ᵐ p ∂μ_x, M_gap ^ 2 ≤ YM.Mink.m p`)!
2. **`phase_exists_excited_spectral_weight_in_mass_shell`**:
   Sharpness of the lightest glueball threshold `M_gap`: for EVERY `ε > 0`, there EXISTS a
   nonzero excited state `x ⊥ Ω_i` whose spectral measure puts **strictly positive weight**
   inside BOTH the energy band `[M_gap, M_gap + ε)` AND the relativistic mass shell
   `[M_gap², (M_gap + ε)²)`!
3. **`phase_relativistic_mass_spectrum_dichotomy`**:
   Combines both into the complete Wightman spectral dichotomy for every nontrivial gapped
   phase `i`: every vector `x` splits orthogonally as `⟨Ω_i, x⟩ • Ω_i + x_⊥`, the excited
   spectral measure `μ_{x_⊥}` is supported a.e. on the massive hyperboloid
   `{p ∈ cone | M_gap² ≤ YM.Mink.m p}`, AND every shell `[M_gap², (M_gap + ε)²)` has strictly
   positive excited spectral weight!

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsSpectralSupport

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink YM.Boundary MeasureTheory Measure Filter Set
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
open UnifiedTheory.Clay.YangMills.ThreeReadingsMultiPhaseStability
open UnifiedTheory.Clay.YangMills.ThreeReadingsEffectiveMassLimit
open UnifiedTheory.Clay.YangMills.ThreeReadingsSpectralClusteringRate
open scoped Topology NNReal InnerProductSpace ComplexOrder

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-- **Excited-State Relativistic Spectral-Measure Support Above `phaseMassGap`**:
On any nontrivial gapped phase `i` (`0 < m₀`, `P_i(subMassShell m₀) = 0`), let
`M_gap := phaseMassGap F L i`. Then for EVERY excited state `x ⊥ Ω_i`, the spectral measure
`μ_x := (L.actors i).momentum.diagonal x` satisfies:
1. `μ_x {p : E4 | p timeAxis < M_gap} = 0` (`∀ᵐ p ∂μ_x, M_gap ≤ p timeAxis`);
2. `μ_x {p : E4 | YM.Mink.m p < M_gap ^ 2} = 0` (`∀ᵐ p ∂μ_x, M_gap ^ 2 ≤ YM.Mink.m p`)! -/
theorem phase_excited_spectral_support_above_phaseMassGap
    (i : F.α.space.X) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hgap₀ : (L.actors i).momentum.region (subMassShell m₀) = 0)
    (hnontriv : ∃ x : (L.actors i).operators.H,
      x ≠ 0 ∧ inner ℂ (L.actors i).operators.vacuum x = 0)
    {x : (L.actors i).operators.H} (hvac : inner ℂ (L.actors i).operators.vacuum x = 0) :
    let P := (L.actors i).momentum
    let μ := P.diagonal x
    let M_gap := phaseMassGap F L i
    μ {p : E4 | p timeAxis < M_gap} = 0 ∧
    (∀ᵐ p ∂μ, M_gap ≤ p timeAxis) ∧
    μ {p : E4 | YM.Mink.m p < M_gap ^ 2} = 0 ∧
    (∀ᵐ p ∂μ, M_gap ^ 2 ≤ YM.Mink.m p) := by
  dsimp only
  let P := (L.actors i).momentum
  let μ := P.diagonal x
  let M_gap := phaseMassGap F L i
  have hatt := phase_exact_lightest_glueball_mass_attained F L i hm₀ hgap₀ hnontriv
  have hM_pos : 0 < M_gap := hatt.2.1
  have hsub_M : P.region (subMassShell M_gap) = 0 := hatt.2.2.1
  have hopen_M : P.region (openGap M_gap) = 0 :=
    (phase_open_gap_iff_sub_mass_shell_zero F L i hM_pos).mpr hsub_M
  have hopen0 : μ (openGap M_gap) = 0 :=
    (P.null_pair (measurable_openGap M_gap) x).mpr (by rw [hopen_M, _root_.zero_apply])
  have hsub0 : μ (subMassShell M_gap) = 0 :=
    (P.null_pair (measurable_subMassShell M_gap) x).mpr (by rw [hsub_M, _root_.zero_apply])
  have hzeroE0 : μ zeroE = 0 :=
    (P.null_pair zeroE_m x).mpr (by rw [EveryPhase.all_plant L i x, hvac, zero_smul])
  have hcone0 : μ coneᶜ = 0 := by
    have := cave (L.cores i) x
    rwa [ae_iff] at this
  -- 1. Energy slab `{p | p timeAxis < M_gap} ⊆ openGap M_gap ∪ zeroE ∪ coneᶜ`
  have hinc_E : {p : E4 | p timeAxis < M_gap} ⊆ openGap M_gap ∪ zeroE ∪ coneᶜ := by
    intro p hp
    by_cases hc : p ∈ cone
    · have hnn : 0 ≤ p timeAxis := ((cone_self p).mp hc).1
      rcases hnn.eq_or_lt with h0 | hpos
      · exact Or.inl (Or.inr h0.symm)
      · exact Or.inl (Or.inl ⟨hpos, hp⟩)
    · exact Or.inr hc
  have hnull_E : μ {p : E4 | p timeAxis < M_gap} = 0 :=
    measure_mono_null hinc_E (measure_union_null (measure_union_null hopen0 hzeroE0) hcone0)
  have hae_E : ∀ᵐ p ∂μ, M_gap ≤ p timeAxis := by
    rw [ae_iff]
    simpa [not_le] using hnull_E
  -- 2. Relativistic squared-mass slab `{p | YM.Mink.m p < M_gap²} ⊆ subMassShell M_gap ∪ zeroE ∪ coneᶜ`
  have hinc_m : {p : E4 | YM.Mink.m p < M_gap ^ 2} ⊆ subMassShell M_gap ∪ zeroE ∪ coneᶜ := by
    intro p hp
    by_cases hc : p ∈ cone
    · by_cases h0 : p = 0
      · exact Or.inl (Or.inr (by simp [zeroE, h0]))
      · exact Or.inl (Or.inl ⟨hc, h0, hp⟩)
    · exact Or.inr hc
  have hnull_m : μ {p : E4 | YM.Mink.m p < M_gap ^ 2} = 0 :=
    measure_mono_null hinc_m (measure_union_null (measure_union_null hsub0 hzeroE0) hcone0)
  have hae_m : ∀ᵐ p ∂μ, M_gap ^ 2 ≤ YM.Mink.m p := by
    rw [ae_iff]
    simpa [not_le] using hnull_m
  exact ⟨hnull_E, hae_E, hnull_m, hae_m⟩

/-- **Sharp Excited Spectral Weight in Every Mass Shell `[M_gap², (M_gap + ε)²)`**:
For EVERY `ε > 0` on a nontrivial gapped phase `i`, there EXISTS a nonzero excited state
`x ⊥ Ω_i` whose diagonal spectral measure `μ_x` puts strictly positive weight inside BOTH
the energy window `[M_gap, M_gap + ε)` AND the relativistic mass shell `[M_gap², (M_gap + ε)²)`! -/
theorem phase_exists_excited_spectral_weight_in_mass_shell
    (i : F.α.space.X) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hgap₀ : (L.actors i).momentum.region (subMassShell m₀) = 0)
    (hnontriv : ∃ x : (L.actors i).operators.H,
      x ≠ 0 ∧ inner ℂ (L.actors i).operators.vacuum x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    let M_gap := phaseMassGap F L i
    ∃ x : (L.actors i).operators.H, x ≠ 0 ∧
      inner ℂ (L.actors i).operators.vacuum x = 0 ∧
      0 < (L.actors i).momentum.diagonal x {p : E4 | M_gap ≤ p timeAxis ∧ p timeAxis < M_gap + ε} ∧
      0 < (L.actors i).momentum.diagonal x
        {p : E4 | p ∈ cone ∧ M_gap ^ 2 ≤ YM.Mink.m p ∧ YM.Mink.m p < (M_gap + ε) ^ 2} := by
  dsimp only
  let P := (L.actors i).momentum
  let M_gap := phaseMassGap F L i
  have hatt := phase_exact_lightest_glueball_mass_attained F L i hm₀ hgap₀ hnontriv
  have hM_pos : 0 < M_gap := hatt.2.1
  -- Extract nonzero excited state `x ⊥ Ω_i` with `effMass(x, 0) < M_gap + ε`!
  obtain ⟨x, hx, hvac, htrap⟩ :=
    (phaseMassGap_exact_effective_mass_extraction F L i hm₀ hgap₀ hnontriv).2.2.2 ε hε
  let μ := P.diagonal x
  have hsupp := phase_excited_spectral_support_above_phaseMassGap F L i hm₀ hgap₀ hnontriv hvac
  -- Prove `0 < μ {p | p timeAxis < M_gap + ε}` by contradiction against `effMass(x, 0) < M_gap + ε`!
  have hpos_lt : 0 < μ {p : E4 | p timeAxis < M_gap + ε} := by
    by_contra hle
    have hnull : μ {p : E4 | p timeAxis < M_gap + ε} = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hae : ∀ᵐ p ∂μ, M_gap + ε ≤ p timeAxis := by
      rw [ae_iff]
      simpa [not_le] using hnull
    have hcone_nn : ∀ᵐ p ∂μ, 0 ≤ p timeAxis :=
      (cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1
    have hi1 := boltz_int μ hcone_nn 1
    have hi0 := boltz_int μ hcone_nn 0
    have hcorr1_le : euclidCorr F L i x 1 ≤ Real.exp (-(M_gap + ε)) * euclidCorr F L i x 0 := by
      unfold euclidCorr
      rw [bHeat_pair (L.links i) (L.cores i), bHeat_pair (L.links i) (L.cores i),
          Complex.ofReal_re, Complex.ofReal_re]
      simp only [Nat.cast_one, Nat.cast_zero]
      change ∫ p, boltz 1 p ∂μ ≤ Real.exp (-(M_gap + ε)) * ∫ p, boltz 0 p ∂μ
      have hconst : Real.exp (-(M_gap + ε)) * ∫ p, boltz 0 p ∂μ =
          ∫ p, Real.exp (-(M_gap + ε)) * boltz 0 p ∂μ := (integral_const_mul _ _).symm
      rw [hconst]
      refine integral_mono_ae hi1 (hi0.const_mul _) (hae.mono fun p hp => ?_)
      unfold boltz
      simp only [NNReal.coe_one, NNReal.coe_zero, neg_zero, zero_mul, Real.exp_zero, mul_one]
      exact Real.exp_le_exp.mpr (by linarith)
    have h0_pos : 0 < euclidCorr F L i x 0 := euclidCorr_pos_of_ne_zero F L i hx 0
    have h1_pos : 0 < euclidCorr F L i x 1 := euclidCorr_pos_of_ne_zero F L i hx 1
    have hrat_le : euclidCorr F L i x 1 / euclidCorr F L i x 0 ≤ Real.exp (-(M_gap + ε)) :=
      (div_le_iff₀ h0_pos).mpr hcorr1_le
    have hlog := Real.log_le_log (div_pos h1_pos h0_pos) hrat_le
    rw [Real.log_exp] at hlog
    have hlt := (htrap 0).2.2
    unfold effMass at hlt
    linarith
  -- Transfer positivity to the energy band `[M_gap, M_gap + ε)` using `μ {p | p timeAxis < M_gap} = 0`!
  have hpos_E : 0 < μ {p : E4 | M_gap ≤ p timeAxis ∧ p timeAxis < M_gap + ε} := by
    by_contra hle
    have hnull_band : μ {p : E4 | M_gap ≤ p timeAxis ∧ p timeAxis < M_gap + ε} = 0 :=
      le_antisymm (not_lt.mp hle) bot_le
    have hcov : {p : E4 | p timeAxis < M_gap + ε} ⊆
        {p : E4 | p timeAxis < M_gap} ∪ {p : E4 | M_gap ≤ p timeAxis ∧ p timeAxis < M_gap + ε} := by
      intro p hp
      by_cases h : p timeAxis < M_gap
      · exact Or.inl h
      · exact Or.inr ⟨not_lt.mp h, hp⟩
    exact hpos_lt.ne' (measure_mono_null hcov (measure_union_null hsupp.1 hnull_band))
  -- Transfer positivity to the relativistic mass shell `[M_gap², (M_gap + ε)²)`!
  -- Every `p ∈ cone` has `YM.Mink.m p ≤ (p timeAxis)²`!
  have hcone0 : μ coneᶜ = 0 := by
    have := cave (L.cores i) x
    rwa [ae_iff] at this
  have hpos_m : 0 < μ {p : E4 | p ∈ cone ∧ M_gap ^ 2 ≤ YM.Mink.m p ∧ YM.Mink.m p < (M_gap + ε) ^ 2} := by
    by_contra hle
    have hnull_shell : μ {p : E4 | p ∈ cone ∧ M_gap ^ 2 ≤ YM.Mink.m p ∧
        YM.Mink.m p < (M_gap + ε) ^ 2} = 0 := le_antisymm (not_lt.mp hle) bot_le
    have hcov : {p : E4 | M_gap ≤ p timeAxis ∧ p timeAxis < M_gap + ε} ⊆
        {p : E4 | p ∈ cone ∧ M_gap ^ 2 ≤ YM.Mink.m p ∧ YM.Mink.m p < (M_gap + ε) ^ 2} ∪
        {p : E4 | YM.Mink.m p < M_gap ^ 2} ∪ coneᶜ := by
      intro p ⟨hge, hlt⟩
      by_cases hc : p ∈ cone
      · by_cases hm_lt : YM.Mink.m p < M_gap ^ 2
        · exact Or.inl (Or.inr hm_lt)
        · have hm_le_sq : YM.Mink.m p ≤ (p timeAxis) ^ 2 := by
            unfold YM.Mink.m
            change (p timeAxis) ^ 2 - ‖spatial p‖ ^ 2 ≤ (p timeAxis) ^ 2
            nlinarith [sq_nonneg ‖spatial p‖]
          have hsq_lt : (p timeAxis) ^ 2 < (M_gap + ε) ^ 2 := by
            have h0 : 0 ≤ p timeAxis := by linarith
            nlinarith
          exact Or.inl (Or.inl ⟨hc, not_lt.mp hm_lt, lt_of_le_of_lt hm_le_sq hsq_lt⟩)
      · exact Or.inr hc
    exact hpos_E.ne' (measure_mono_null hcov
      (measure_union_null (measure_union_null hnull_shell hsupp.2.2.1) hcone0))
  exact ⟨x, hx, hvac, hpos_E, hpos_m⟩

/-- **Complete Relativistic Wightman Mass-Spectrum Dichotomy on `YM.Spec.Final`**:
For every nontrivial gapped phase `i` of `YM.Spec.Final`, `M_gap := phaseMassGap F L i > 0`
induces the exact relativistic mass-spectrum split:
1. Every state `x` splits orthogonally as `x = ⟨Ω_i, x⟩ • Ω_i + x_⊥` with `x_⊥ ⊥ Ω_i`;
2. Every excited state `x_⊥ ⊥ Ω_i` is supported a.e. on the massive hyperboloid
   `{p ∈ cone | M_gap² ≤ YM.Mink.m p}`;
3. Every relativistic mass shell `[M_gap², (M_gap + ε)²)` carries strictly positive excited
   spectral weight! -/
theorem phase_relativistic_mass_spectrum_dichotomy
    (i : F.α.space.X) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hgap₀ : (L.actors i).momentum.region (subMassShell m₀) = 0)
    (hnontriv : ∃ x : (L.actors i).operators.H,
      x ≠ 0 ∧ inner ℂ (L.actors i).operators.vacuum x = 0) :
    let M_gap := phaseMassGap F L i
    0 < M_gap ∧
    (∀ x : (L.actors i).operators.H,
      let x_perp := x - inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum
      x = inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum + x_perp ∧
      inner ℂ (L.actors i).operators.vacuum x_perp = 0 ∧
      (∀ᵐ p ∂((L.actors i).momentum.diagonal x_perp), p ∈ cone ∧ M_gap ^ 2 ≤ YM.Mink.m p)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ x : (L.actors i).operators.H, x ≠ 0 ∧
        inner ℂ (L.actors i).operators.vacuum x = 0 ∧
        0 < (L.actors i).momentum.diagonal x
          {p : E4 | p ∈ cone ∧ M_gap ^ 2 ≤ YM.Mink.m p ∧ YM.Mink.m p < (M_gap + ε) ^ 2}) := by
  dsimp only
  have hatt := phase_exact_lightest_glueball_mass_attained F L i hm₀ hgap₀ hnontriv
  refine ⟨hatt.2.1, fun x => ?_, fun ε hε => ?_⟩
  · let Ω := (L.actors i).operators.vacuum
    let x_perp := x - inner ℂ Ω x • Ω
    have hΩnorm : inner ℂ Ω Ω = 1 := by
      have h1 : ‖Ω‖ = 1 := (L.cores i).total.norm
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), h1]; simp
    have hvac_p : inner ℂ Ω x_perp = 0 := by
      dsimp only [x_perp]
      rw [inner_sub_right, inner_smul_right, hΩnorm, mul_one, sub_self]
    have hsupp := phase_excited_spectral_support_above_phaseMassGap F L i hm₀ hgap₀ hnontriv hvac_p
    have hae_both : ∀ᵐ p ∂((L.actors i).momentum.diagonal x_perp),
        p ∈ cone ∧ phaseMassGap F L i ^ 2 ≤ YM.Mink.m p :=
      (cave (L.cores i) x_perp).and hsupp.2.2.2
    exact ⟨by abel, hvac_p, hae_both⟩
  · obtain ⟨x, hx, hvac, _, hpos_m⟩ :=
      phase_exists_excited_spectral_weight_in_mass_shell F L i hm₀ hgap₀ hnontriv hε
    exact ⟨x, hx, hvac, hpos_m⟩

end UnifiedTheory.Clay.YangMills.ThreeReadingsSpectralSupport
