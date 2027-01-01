import ThreeReadingsEffectiveMassLimit

/-!
# Exact Connected Clustering Rate & Correlation-Length = Inverse Glueball-Mass Identity on `YM.Spec.Final`

Proves the sharp equivalence between the physical correlation length `ξ_i = 1 / phaseClusteringRate F L i`
and the exact attained lightest glueball mass `M_gap = phaseMassGap F L i` on EVERY nontrivial
reconstructed gapped Wightman phase `i : F.α.space.X` of `F : YM.Spec.Final C o S`
(`L : EveryPhase.Almanac F`):

1. **`phase_sharp_connected_clustering_at_phaseMassGap`**:
   For every nontrivial gapped phase `i`, connected Euclidean two-point functions decay at the
   **exact attained lightest glueball mass `M_gap = phaseMassGap F L i`**:
   `‖⟨x, bHeat(J_i, t) y⟩ - ⟨x, Ω_i⟩ ⟨Ω_i, y⟩‖ ≤ Real.exp (-(t : ℝ) * M_gap) * ‖x_⊥‖ * ‖y_⊥‖`.
2. **`phase_clustering_rate_exact_sharpness`**:
   No strictly faster uniform clustering rate `m > M_gap` can hold on phase `i`: for EVERY
   `m > M_gap`, there EXISTS a nonzero excited state `x ⊥ Ω_i` such that for EVERY integer
   Euclidean time `n ≥ 1`,
   `Real.exp (-(n : ℝ) * m) * ‖x‖² < ‖⟨x, bHeat(J_i, n) x⟩ - ⟨x, Ω_i⟩ ⟨Ω_i, x⟩‖`!
3. **`phase_clusteringRate_eq_phaseMassGap`**:
   Defines the exact connected clustering decay rate supremum `phaseClusteringRate F L i` and
   proves unconditionally on every nontrivial gapped Wightman phase `i`:
   `phaseClusteringRate F L i = phaseMassGap F L i`!

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsSpectralClusteringRate

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink YM.Boundary MeasureTheory Filter Set BigOperators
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
open scoped Topology NNReal InnerProductSpace ComplexOrder

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-- Exact inverse correlation length (supremum of valid connected Euclidean exponential
clustering decay rates) on reconstructed Wightman phase `i`. -/
def phaseClusteringRate (i : F.α.space.X) : ℝ :=
  sSup {m : ℝ | 0 < m ∧
    ∀ (x y : (L.actors i).operators.H) (t : ℝ≥0),
      ‖inner ℂ x (bHeat (L.J i) t y) -
          inner ℂ x (L.actors i).operators.vacuum * inner ℂ (L.actors i).operators.vacuum y‖ ≤
        Real.exp (-(t : ℝ) * m) *
          ‖x - inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum‖ *
          ‖y - inner ℂ (L.actors i).operators.vacuum y • (L.actors i).operators.vacuum‖}

/-- **Sharp Connected Clustering at the Exact Attained Lightest Glueball Mass `phaseMassGap`**:
On any nontrivial gapped phase `i` (`0 < m₀`, `P_i(subMassShell m₀) = 0`), connected Euclidean
correlators decay exponentially at the exact attained lightest glueball mass `M_gap := phaseMassGap F L i`! -/
theorem phase_sharp_connected_clustering_at_phaseMassGap
    (i : F.α.space.X) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hgap₀ : (L.actors i).momentum.region (subMassShell m₀) = 0)
    (hnontriv : ∃ x : (L.actors i).operators.H,
      x ≠ 0 ∧ inner ℂ (L.actors i).operators.vacuum x = 0)
    (x y : (L.actors i).operators.H) (t : ℝ≥0) :
    ‖inner ℂ x (bHeat (L.J i) t y) -
        inner ℂ x (L.actors i).operators.vacuum * inner ℂ (L.actors i).operators.vacuum y‖ ≤
      Real.exp (-(t : ℝ) * phaseMassGap F L i) *
        ‖x - inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum‖ *
        ‖y - inner ℂ (L.actors i).operators.vacuum y • (L.actors i).operators.vacuum‖ := by
  let M_gap := phaseMassGap F L i
  have hatt := phase_exact_lightest_glueball_mass_attained F L i hm₀ hgap₀ hnontriv
  have hM_pos : 0 < M_gap := hatt.2.1
  have hsub_M : (L.actors i).momentum.region (subMassShell M_gap) = 0 := hatt.2.2.1
  let qM := Real.exp (-M_gap)
  have hqM0 : 0 < qM := Real.exp_pos _
  have hqM1 : qM < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlogM : -Real.log qM = M_gap := by dsimp only [qM]; rw [Real.log_exp]; ring
  have heq := phase_five_way_mass_gap_equivalence F L i hqM0 hqM1
  rw [hlogM] at heq
  have hclust := heq.2.2.1.mp hsub_M x y t
  have hrpow : qM ^ (t : ℝ) = Real.exp (-(t : ℝ) * M_gap) := by
    dsimp only [qM]
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1; ring
  rwa [hrpow] at hclust

/-- **Exact Converse — No Clustering Rate Faster Than `phaseMassGap`**:
On any nontrivial gapped phase `i`, for EVERY `m > phaseMassGap F L i`, there EXISTS a nonzero
excited state `x ⊥ Ω_i` such that for EVERY integer Euclidean time `n ≥ 1`, the connected
two-point correlator STRICTLY EXCEEDS `Real.exp (-(n : ℝ) * m) * ‖x‖²`! -/
theorem phase_clustering_rate_exact_sharpness
    (i : F.α.space.X) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hgap₀ : (L.actors i).momentum.region (subMassShell m₀) = 0)
    (hnontriv : ∃ x : (L.actors i).operators.H,
      x ≠ 0 ∧ inner ℂ (L.actors i).operators.vacuum x = 0)
    {m : ℝ} (hm : phaseMassGap F L i < m) :
    ∃ x : (L.actors i).operators.H, x ≠ 0 ∧
      inner ℂ (L.actors i).operators.vacuum x = 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        Real.exp (-(n : ℝ) * m) * ‖x‖ ^ 2 <
          ‖inner ℂ x (bHeat (L.J i) (n : ℝ≥0) x) -
            inner ℂ x (L.actors i).operators.vacuum * inner ℂ (L.actors i).operators.vacuum x‖ := by
  let M_gap := phaseMassGap F L i
  have hε : 0 < m - M_gap := sub_pos.mpr hm
  obtain ⟨x, hx, hvac, htrap⟩ :=
    (phaseMassGap_exact_effective_mass_extraction F L i hm₀ hgap₀ hnontriv).2.2.2 (m - M_gap) hε
  refine ⟨x, hx, hvac, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  -- Sum of effective masses over `k < n` is strictly `< n * m`
  have hsum_lt : ∑ k ∈ Finset.range n, effMass F L i x k < (n : ℝ) * m := by
    have hlt_each : ∀ k ∈ Finset.range n, effMass F L i x k < m := fun k _ => by
      have hk := (htrap k).2.2
      linarith
    have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    calc ∑ k ∈ Finset.range n, effMass F L i x k
        < ∑ _k ∈ Finset.range n, m := Finset.sum_lt_sum_of_nonempty hne hlt_each
      _ = (n : ℝ) * m := by simp
  -- Convert via telescoping `neg_log_corr_ratio_eq_sum_effMass`:
  have htel := neg_log_corr_ratio_eq_sum_effMass F L i hx n
  have hlog_gt : -(n : ℝ) * m < Real.log (euclidCorr F L i x n / euclidCorr F L i x 0) := by
    linarith
  have h0_pos : 0 < euclidCorr F L i x 0 := euclidCorr_pos_of_ne_zero F L i hx 0
  have hn_corr_pos : 0 < euclidCorr F L i x n := euclidCorr_pos_of_ne_zero F L i hx n
  have hexp_lt : Real.exp (-(n : ℝ) * m) < euclidCorr F L i x n / euclidCorr F L i x 0 := by
    have h1 := Real.exp_lt_exp.mpr hlog_gt
    rwa [Real.exp_log (div_pos hn_corr_pos h0_pos)] at h1
  have hcorr_gt : Real.exp (-(n : ℝ) * m) * ‖x‖ ^ 2 < euclidCorr F L i x n := by
    have hmul := (lt_div_iff₀ h0_pos).mp hexp_lt
    rwa [euclidCorr_zero F L i x] at hmul
  -- Relate `euclidCorr F L i x n` to `‖inner ℂ x (bHeat (L.J i) n x) - ⟨x, Ω⟩⟨Ω, x⟩‖`!
  have hvac_zero : inner ℂ x (L.actors i).operators.vacuum *
      inner ℂ (L.actors i).operators.vacuum x = 0 := by
    rw [hvac, mul_zero]
  rw [hvac_zero, sub_zero]
  have hre_le : euclidCorr F L i x n ≤ ‖inner ℂ x (bHeat (L.J i) (n : ℝ≥0) x)‖ := by
    unfold euclidCorr
    exact Complex.re_le_norm _
  exact lt_of_lt_of_le hcorr_gt hre_le

/-- **Exact Correlation-Length = Inverse Glueball-Mass Theorem on `YM.Spec.Final`**:
On EVERY nontrivial gapped reconstructed Wightman phase `i` of `YM.Spec.Final`, the exact
connected exponential clustering decay rate `phaseClusteringRate F L i` equals the exact
attained relativistic lightest glueball mass `phaseMassGap F L i`! -/
theorem phase_clusteringRate_eq_phaseMassGap
    (i : F.α.space.X) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hgap₀ : (L.actors i).momentum.region (subMassShell m₀) = 0)
    (hnontriv : ∃ x : (L.actors i).operators.H,
      x ≠ 0 ∧ inner ℂ (L.actors i).operators.vacuum x = 0) :
    phaseClusteringRate F L i = phaseMassGap F L i := by
  let M_gap := phaseMassGap F L i
  let S_rate := {m : ℝ | 0 < m ∧
    ∀ (x y : (L.actors i).operators.H) (t : ℝ≥0),
      ‖inner ℂ x (bHeat (L.J i) t y) -
          inner ℂ x (L.actors i).operators.vacuum * inner ℂ (L.actors i).operators.vacuum y‖ ≤
        Real.exp (-(t : ℝ) * m) *
          ‖x - inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum‖ *
          ‖y - inner ℂ (L.actors i).operators.vacuum y • (L.actors i).operators.vacuum‖}
  have hatt := phase_exact_lightest_glueball_mass_attained F L i hm₀ hgap₀ hnontriv
  have hM_pos : 0 < M_gap := hatt.2.1
  have hM_mem : M_gap ∈ S_rate :=
    ⟨hM_pos, fun x y t => phase_sharp_connected_clustering_at_phaseMassGap F L i hm₀ hgap₀ hnontriv x y t⟩
  have hM_upper : ∀ m ∈ S_rate, m ≤ M_gap := by
    intro m ⟨_, hm_clust⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨x, _, hvac, hviol⟩ :=
      phase_clustering_rate_exact_sharpness F L i hm₀ hgap₀ hnontriv hgt
    have h1 := hviol 1 le_rfl
    have hc1 := hm_clust x x 1
    have hxperp : x - inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum = x := by
      rw [hvac, zero_smul, sub_zero]
    rw [hxperp] at hc1
    have hsq : Real.exp (-((1 : ℝ≥0) : ℝ) * m) * ‖x‖ * ‖x‖ =
        Real.exp (-(1 : ℕ) * m) * ‖x‖ ^ 2 := by
      simp [sq, mul_assoc]
    rw [hsq] at hc1
    have hcast : ((1 : ℕ) : ℝ≥0) = (1 : ℝ≥0) := by simp
    rw [hcast] at h1
    linarith
  have hbdd : BddAbove S_rate := ⟨M_gap, hM_upper⟩
  exact le_antisymm (csSup_le ⟨M_gap, hM_mem⟩ hM_upper) (le_csSup hbdd hM_mem)

end UnifiedTheory.Clay.YangMills.ThreeReadingsSpectralClusteringRate
