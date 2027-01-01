import ThreeReadingsFiniteVolumeGlueballGap

/-!
# Lightest Glueball Mass Attainment, Variational Mass Characterization & Closedness of Gaps on `YM.Spec.Final`

Proves three structural spectral theorems on every reconstructed Wightman phase
`i : F.α.space.X` of `F : YM.Spec.Final C o S` (`L : EveryPhase.Almanac F`):

1. **`phase_mass_gap_closed_under_limits`**:
   If `(L.actors i).momentum.region (subMassShell m_n) = 0` for a sequence `m_n → m` (`m > 0`),
   then `(L.actors i).momentum.region (subMassShell m) = 0`! Thus the set of valid relativistic
   mass gaps is closed from below.
2. **`phase_exact_lightest_glueball_mass_attained`**:
   Suppose a reconstructed Wightman phase `i` has a positive mass gap `m₀ > 0` AND is
   nontrivial (contains at least one excited state `x ⊥ Ω_i` with `x ≠ 0`). Let
   `M_gap := sSup {m : ℝ | 0 < m ∧ (L.actors i).momentum.region (subMassShell m) = 0}`.
   Proves unconditionally:
   - `m₀ ≤ M_gap` (`0 < M_gap`, strictly positive!);
   - `M_gap` is finite (`BddAbove`);
   - **Attainment (no spectrum strictly below `M_gap`)**:
     `(L.actors i).momentum.region (subMassShell M_gap) = 0`;
   - **Existence of the lightest massive excitation at `M_gap`**:
     for EVERY `ε > 0`, `(L.actors i).momentum.region (subMassShell (M_gap + ε)) ≠ 0`!
3. **`phase_variational_effective_mass_iff_gap`**:
   Proves that `m₀ > 0` is a valid relativistic mass gap (`P_i(subMassShell m₀) = 0`)
   **IF AND ONLY IF** for every excited state `x ⊥ Ω_i` and every `t : ℝ≥0`:
   `(inner ℂ x (bHeat (L.J i) t x)).re ≤ Real.exp (-(t : ℝ) * m₀) * ‖x‖²`!

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsSpectralGapStability

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink YM.Boundary MeasureTheory Measure Filter Set
open UnifiedTheory.Clay.YangMills.ThreeReadingsBridge
open UnifiedTheory.Clay.YangMills.ThreeReadingsEveryPhaseGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsRelativisticMassGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsPublicClayGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsCorrelationLength
open UnifiedTheory.Clay.YangMills.ThreeReadingsFiveWayEquivalence
open UnifiedTheory.Clay.YangMills.ThreeReadingsTransferMatrixGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsFiniteVolumeGlueballGap
open scoped Topology NNReal InnerProductSpace ComplexOrder

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-! ## Part 1: Monotonicity & Closedness of Valid Relativistic Mass Gaps -/

/-- If `m₁ ≤ m₂` (`0 < m₁`) and `subMassShell m₂` vanishes, then `subMassShell m₁` vanishes. -/
lemma phase_sub_mass_shell_mono (i : F.α.space.X) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (h12 : m₁ ≤ m₂)
    (h2 : (L.actors i).momentum.region (subMassShell m₂) = 0) :
    (L.actors i).momentum.region (subMassShell m₁) = 0 := by
  let P := (L.actors i).momentum
  refine ContinuousLinearMap.ext fun x => ?_
  apply (P.null_pair (measurable_subMassShell m₁) x).mp
  have hsub : subMassShell m₁ ⊆ subMassShell m₂ := by
    intro p ⟨hc, hne, hlt⟩
    refine ⟨hc, hne, ?_⟩
    have hsq : m₁ ^ 2 ≤ m₂ ^ 2 := by nlinarith
    linarith
  have hnull2 : P.diagonal x (subMassShell m₂) = 0 :=
    (P.null_pair (measurable_subMassShell m₂) x).mpr (by rw [h2, _root_.zero_apply])
  exact measure_mono_null hsub hnull2

/-- **Closedness of Valid Relativistic Mass Gaps**:
If `P_i(subMassShell (m_seq n)) = 0` along a sequence `m_seq n → m` with `m > 0`,
then `P_i(subMassShell m) = 0`! -/
theorem phase_mass_gap_closed_under_limits
    (i : F.α.space.X) {m : ℝ} (_hm : 0 < m)
    {m_seq : ℕ → ℝ} (hlim : Tendsto m_seq atTop (𝓝 m))
    (hzero : ∀ n : ℕ, (L.actors i).momentum.region (subMassShell (m_seq n)) = 0) :
    (L.actors i).momentum.region (subMassShell m) = 0 := by
  let P := (L.actors i).momentum
  refine ContinuousLinearMap.ext fun x => ?_
  let μ := P.diagonal x
  apply (P.null_pair (measurable_subMassShell m) x).mp
  have hcov : subMassShell m ⊆ ⋃ n : ℕ, subMassShell (m_seq n) := by
    intro p ⟨hc, hne, hlt⟩
    have hsq_lim : Tendsto (fun n => (m_seq n) ^ 2) atTop (𝓝 (m ^ 2)) := hlim.pow 2
    have hev : ∀ᶠ n in atTop, YM.Mink.m p < (m_seq n) ^ 2 :=
      hsq_lim.eventually (Ioi_mem_nhds hlt)
    obtain ⟨n, hn⟩ := hev.exists
    exact Set.mem_iUnion.mpr ⟨n, hc, hne, hn⟩
  have hnull_n : ∀ n : ℕ, μ (subMassShell (m_seq n)) = 0 := fun n =>
    (P.null_pair (measurable_subMassShell (m_seq n)) x).mpr (by rw [hzero n, _root_.zero_apply])
  exact measure_mono_null hcov (measure_iUnion_null hnull_n)

/-! ## Part 2: Attainment & Existence of the Lightest Glueball Mass `M_gap` -/

/-- On any nontrivial phase `i` (possessing at least one nonzero excited state `x ⊥ Ω_i`),
the set of valid relativistic mass gaps is bounded above! -/
lemma phase_valid_gaps_bddAbove
    (i : F.α.space.X)
    (hnontriv : ∃ x : (L.actors i).operators.H,
      x ≠ 0 ∧ inner ℂ (L.actors i).operators.vacuum x = 0) :
    BddAbove {m : ℝ | 0 < m ∧ (L.actors i).momentum.region (subMassShell m) = 0} := by
  obtain ⟨x, hxne, hxvac⟩ := hnontriv
  let P := (L.actors i).momentum
  let μ := P.diagonal x
  have htot : μ.real univ = ‖x‖ ^ 2 := by
    rw [P.same MeasurableSet.univ, P.all]; rfl
  have htot_pos : 0 < μ univ := by
    by_contra hle
    have h0 : μ univ = 0 := le_antisymm (not_lt.mp hle) (bot_le)
    have hreal0 : μ.real univ = 0 := by simp [Measure.real, h0]
    rw [htot] at hreal0
    exact hxne (norm_eq_zero.mp (sq_eq_zero_iff.mp hreal0))
  -- Since `⋃ n : ℕ, {p | p timeAxis < n} = univ`, some `N : ℕ` has `μ {p | p timeAxis < N} > 0`!
  have hunion : (univ : Set E4) ⊆ ⋃ n : ℕ, {p : E4 | p timeAxis < (n : ℝ)} := by
    intro p _
    obtain ⟨n, hn⟩ := exists_nat_gt (p timeAxis)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hexN : ∃ N : ℕ, 0 < μ {p : E4 | p timeAxis < (N : ℝ)} := by
    by_contra hall
    push Not at hall
    have hnull : μ (⋃ n : ℕ, {p : E4 | p timeAxis < (n : ℝ)}) = 0 :=
      measure_iUnion_null fun n => le_antisymm (hall n) bot_le
    exact htot_pos.ne' (measure_mono_null hunion hnull)
  obtain ⟨N, hNpos⟩ := hexN
  refine ⟨(N : ℝ), ?_⟩
  intro m ⟨hm0, hmzero⟩
  by_contra hgt
  push Not at hgt
  -- If `m > N`, then `openGap m` contains `{p | 0 < p timeAxis < N}`, contradicting `hNpos`!
  have hopen : P.region (openGap m) = 0 :=
    (phase_open_gap_iff_sub_mass_shell_zero F L i hm0).mpr hmzero
  have hopen0 : μ (openGap m) = 0 :=
    (P.null_pair (measurable_openGap m) x).mpr (by rw [hopen, _root_.zero_apply])
  have hzeroE0 : μ zeroE = 0 :=
    (P.null_pair zeroE_m x).mpr (by rw [EveryPhase.all_plant L i x, hxvac, zero_smul])
  have hcone0 : μ coneᶜ = 0 := by
    have := cave (L.cores i) x
    rwa [ae_iff] at this
  have hinc : {p : E4 | p timeAxis < (N : ℝ)} ⊆ openGap m ∪ zeroE ∪ coneᶜ := by
    intro p hp
    by_cases hc : p ∈ cone
    · have hnn : 0 ≤ p timeAxis := ((cone_self p).mp hc).1
      rcases hnn.eq_or_lt with h0 | hpos
      · exact Or.inl (Or.inr h0.symm)
      · exact Or.inl (Or.inl ⟨hpos, lt_trans hp hgt⟩)
    · exact Or.inr hc
  have hzero_N : μ {p : E4 | p timeAxis < (N : ℝ)} = 0 :=
    measure_mono_null hinc (measure_union_null (measure_union_null hopen0 hzeroE0) hcone0)
  exact hNpos.ne' hzero_N

/-- **Existence & Attainment of the Exact Lightest Glueball Mass `M_gap` on Every Nontrivial Gapped Phase**:
For any nontrivial reconstructed Wightman phase `i` with any positive mass gap `m₀ > 0`,
define the exact physical mass gap
`M_gap := sSup {m : ℝ | 0 < m ∧ (L.actors i).momentum.region (subMassShell m) = 0}`.
Then:
1. `m₀ ≤ M_gap` (hence `0 < M_gap`);
2. **Exact Gap Attainment**: `(L.actors i).momentum.region (subMassShell M_gap) = 0`
   (the ENTIRE open relativistic region `0 ≠ p ∈ cone, p² < M_gap²` is empty!);
3. **Existence of Lightest Massive Excitation**: for EVERY `ε > 0`,
   `(L.actors i).momentum.region (subMassShell (M_gap + ε)) ≠ 0`! -/
theorem phase_exact_lightest_glueball_mass_attained
    (i : F.α.space.X) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hgap₀ : (L.actors i).momentum.region (subMassShell m₀) = 0)
    (hnontriv : ∃ x : (L.actors i).operators.H,
      x ≠ 0 ∧ inner ℂ (L.actors i).operators.vacuum x = 0) :
    let S_gap := {m : ℝ | 0 < m ∧ (L.actors i).momentum.region (subMassShell m) = 0}
    let M_gap := sSup S_gap
    m₀ ≤ M_gap ∧
    0 < M_gap ∧
    (L.actors i).momentum.region (subMassShell M_gap) = 0 ∧
    (∀ ε : ℝ, 0 < ε → (L.actors i).momentum.region (subMassShell (M_gap + ε)) ≠ 0) := by
  dsimp only
  let S_gap := {m : ℝ | 0 < m ∧ (L.actors i).momentum.region (subMassShell m) = 0}
  let M_gap := sSup S_gap
  have hne : S_gap.Nonempty := ⟨m₀, hm₀, hgap₀⟩
  have hbdd : BddAbove S_gap := phase_valid_gaps_bddAbove F L i hnontriv
  have hm0_le : m₀ ≤ M_gap := le_csSup hbdd ⟨hm₀, hgap₀⟩
  have hM_pos : 0 < M_gap := lt_of_lt_of_le hm₀ hm0_le
  -- Choose sequence `m_seq n ∈ S_gap` with `M_gap - 1 / (n + 1) < m_seq n ≤ M_gap`
  have hex_seq : ∀ n : ℕ, ∃ m ∈ S_gap, M_gap - 1 / ((n : ℝ) + 1) < m := fun n =>
    exists_lt_of_lt_csSup hne (by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  choose m_seq hm_mem hm_gt using hex_seq
  have hm_le : ∀ n : ℕ, m_seq n ≤ M_gap := fun n => le_csSup hbdd (hm_mem n)
  have hlim : Tendsto m_seq atTop (𝓝 M_gap) := by
    have hlow : Tendsto (fun n : ℕ => M_gap - 1 / ((n : ℝ) + 1)) atTop (𝓝 (M_gap - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => (hm_gt n).le) hm_le
  have hattained : (L.actors i).momentum.region (subMassShell M_gap) = 0 :=
    phase_mass_gap_closed_under_limits F L i hM_pos hlim (fun n => (hm_mem n).2)
  have hsharp : ∀ ε : ℝ, 0 < ε → (L.actors i).momentum.region (subMassShell (M_gap + ε)) ≠ 0 := by
    intro ε hε hzero
    have hmem : M_gap + ε ∈ S_gap := ⟨by linarith, hzero⟩
    have hle : M_gap + ε ≤ M_gap := le_csSup hbdd hmem
    linarith
  exact ⟨hm0_le, hM_pos, hattained, hsharp⟩

/-! ## Part 3: Variational All-Time Effective-Mass Characterization of Relativistic Gap -/

/-- **Variational Effective-Mass Characterization**:
For every phase `i` and every `m₀ > 0`, the relativistic mass-hyperboloid gap
`(L.actors i).momentum.region (subMassShell m₀) = 0` holds **if and only if** every excited
state `x ⊥ Ω_i` and every Euclidean time `t : ℝ≥0` satisfies
`(inner ℂ x (bHeat (L.J i) t x)).re ≤ Real.exp (-(t : ℝ) * m₀) * ‖x‖²`. -/
theorem phase_variational_effective_mass_iff_gap
    (i : F.α.space.X) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    (L.actors i).momentum.region (subMassShell m₀) = 0 ↔
    ∀ (x : (L.actors i).operators.H), inner ℂ (L.actors i).operators.vacuum x = 0 →
      ∀ t : ℝ≥0, (inner ℂ x (bHeat (L.J i) t x)).re ≤ Real.exp (-(t : ℝ) * m₀) * ‖x‖ ^ 2 := by
  let q := Real.exp (-m₀)
  have hq0 : 0 < q := Real.exp_pos (-m₀)
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlog : -Real.log q = m₀ := by dsimp only [q]; rw [Real.log_exp]; ring
  have heq := phase_five_way_mass_gap_equivalence F L i hq0 hq1
  rw [hlog] at heq
  constructor
  · intro hsub x hx t
    have hopen : (L.actors i).momentum.region (openGap m₀) = 0 := heq.2.1.mpr hsub
    have hfl := phase_gap_effective_mass_floor F L i hq0 hq1 (by rwa [hlog]) x hx 0 t
    have hb0 : (inner ℂ x (bHeat (L.J i) 0 x)).re = ‖x‖ ^ 2 := by
      have h1 : bHeat (L.J i) 0 x = x := by
        unfold bHeat
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            (L.chambers i).flow.eZero]
        have hJ : (L.J i).adjoint.comp (L.J i) = ContinuousLinearMap.id ℂ _ :=
          (L.J i).norm_map_iff_adjoint_comp_self.mp (L.links i).acts.scale
        exact DFunLike.congr_fun hJ x
      rw [h1]
      have hself : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
      rw [hself, Complex.ofReal_re]
    have hpow : q ^ (t : ℝ) = Real.exp (-(t : ℝ) * m₀) := by
      dsimp only [q]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1; ring
    simpa [zero_add, hb0, hpow] using hfl
  · intro hvar
    have h5 : ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
        (inner ℂ x (bHeat (L.J i) 1 x)).re ≤ q * ‖x‖ ^ 2 := by
      intro x hx
      have h1 := hvar x hx 1
      simpa [q] using h1
    exact heq.2.1.mp (heq.1.mp (heq.2.2.2.2.mp h5))

end UnifiedTheory.Clay.YangMills.ThreeReadingsSpectralGapStability
