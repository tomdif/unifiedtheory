import ThreeReadingsMultiPhaseStability

/-!
# Exact Asymptotic Effective-Mass Limit & Variational Glueball-Mass Extraction on `YM.Spec.Final`

Completes the exact quantitative spectroscopy bridge between Euclidean lattice correlators
and the relativistic Wightman mass gap on EVERY reconstructed phase `i : F.α.space.X` of
`F : YM.Spec.Final C o S` (`L : EveryPhase.Almanac F`):

1. **`effMass_antitone_and_converges`**:
   Defines the Euclidean effective mass `effMass F L i x n := -Real.log (G(n+1) / G(n))`
   and proves for every phase `i` and every nonzero state `x ≠ 0`:
   - `0 ≤ effMass F L i x n` for all `n : ℕ`;
   - `Antitone (effMass F L i x)` (monotonically non-increasing in Euclidean time `n`);
   - Exact monotone convergence as `n → ∞`:
     `Tendsto (effMass F L i x) atTop (𝓝 (effMassLimit F L i x))`,
     where `effMassLimit F L i x := ⨅ n : ℕ, effMass F L i x n`.
2. **`corr_log_decay_rate_tendsto_effMassLimit`**:
   Proves that the exponential correlator decay rate `-(1 / n) * Real.log (G(n) / G(0))`
   equals the exact Cesàro average `(1 / n) * ∑ k ∈ Finset.range n, effMass F L i x k` and
   converges as `n → ∞` to the **exact same limit** `effMassLimit F L i x`!
3. **`phaseMassGap_exact_effective_mass_extraction`**:
   On EVERY nontrivial gapped Wightman phase `i` (`0 < m₀`, `P_i(subMassShell m₀) = 0`),
   proves that the exact attained lightest glueball mass `M_gap := phaseMassGap F L i > 0`
   satisfies BOTH:
   - **Universal floor**: for EVERY nonzero excited state `x ⊥ Ω_i` and EVERY `n : ℕ`,
     `M_gap ≤ effMassLimit F L i x ≤ effMass F L i x n`;
   - **Exact sharp realizability**: for EVERY `ε > 0`, there EXISTS a nonzero excited state
     `x ⊥ Ω_i` whose effective mass stays trapped inside `[M_gap, M_gap + ε)` at EVERY
     Euclidean time `n : ℕ` (`M_gap ≤ effMassLimit F L i x ≤ effMass F L i x n < M_gap + ε`)!
   Hence `phaseMassGap F L i` is **EXACTLY** the infimum of the asymptotic Euclidean effective
   masses (and exponential correlator decay rates) over all excited states `x ⊥ Ω_i`!

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsEffectiveMassLimit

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
open scoped Topology NNReal InnerProductSpace ComplexOrder

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-- Euclidean effective mass `m_eff(x, n) = -log(G(n+1) / G(n))` on phase `i`. -/
def effMass (i : F.α.space.X) (x : (L.actors i).operators.H) (n : ℕ) : ℝ :=
  -Real.log (euclidCorr F L i x (n + 1) / euclidCorr F L i x n)

/-- Exact asymptotic effective-mass plateau `M_x = ⨅ n, m_eff(x, n)` of state `x` on phase `i`. -/
def effMassLimit (i : F.α.space.X) (x : (L.actors i).operators.H) : ℝ :=
  ⨅ n : ℕ, effMass F L i x n

/-- Euclidean correlators are monotonically non-increasing: `G(n+1) ≤ G(n)`. -/
lemma euclidCorr_succ_le_self (i : F.α.space.X) (x : (L.actors i).operators.H) (n : ℕ) :
    euclidCorr F L i x (n + 1) ≤ euclidCorr F L i x n := by
  unfold euclidCorr
  let μ := (L.actors i).momentum.diagonal x
  rw [bHeat_pair (L.links i) (L.cores i), bHeat_pair (L.links i) (L.cores i),
      Complex.ofReal_re, Complex.ofReal_re]
  have hcone_nn : ∀ᵐ p ∂μ, 0 ≤ p timeAxis :=
    (cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1
  have hin := boltz_int μ hcone_nn (n : ℝ≥0)
  have hin1 := boltz_int μ hcone_nn ((n + 1 : ℕ) : ℝ≥0)
  refine integral_mono_ae hin1 hin ?_
  refine hcone_nn.mono fun p hp => ?_
  unfold boltz
  apply Real.exp_le_exp.mpr
  have hc : (((n + 1 : ℕ) : ℝ≥0) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  have hc0 : ((n : ℝ≥0) : ℝ) = (n : ℝ) := by simp
  rw [hc, hc0]
  nlinarith

/-- Nonnegativity of the Euclidean effective mass for every nonzero state `x`. -/
lemma effMass_nonneg (i : F.α.space.X) {x : (L.actors i).operators.H} (hx : x ≠ 0) (n : ℕ) :
    0 ≤ effMass F L i x n := by
  unfold effMass
  have hn : 0 < euclidCorr F L i x n := euclidCorr_pos_of_ne_zero F L i hx n
  have hrat_le : euclidCorr F L i x (n + 1) / euclidCorr F L i x n ≤ 1 :=
    (div_le_one hn).mpr (euclidCorr_succ_le_self F L i x n)
  have hrat_pos : 0 < euclidCorr F L i x (n + 1) / euclidCorr F L i x n :=
    div_pos (euclidCorr_pos_of_ne_zero F L i hx (n + 1)) hn
  have hlog : Real.log (euclidCorr F L i x (n + 1) / euclidCorr F L i x n) ≤ 0 :=
    Real.log_nonpos hrat_pos.le hrat_le
  linarith

/-- **Monotonicity & Exact Convergence of Euclidean Effective Masses**:
For EVERY reconstructed phase `i` and EVERY nonzero state `x ≠ 0`:
1. `Antitone (effMass F L i x)` (effective mass decreases monotonically in Euclidean time `n`);
2. `0 ≤ effMassLimit F L i x` and `∀ n, effMassLimit F L i x ≤ effMass F L i x n`;
3. `Tendsto (effMass F L i x) atTop (𝓝 (effMassLimit F L i x))`! -/
theorem effMass_antitone_and_converges
    (i : F.α.space.X) {x : (L.actors i).operators.H} (hx : x ≠ 0) :
    Antitone (effMass F L i x) ∧
    0 ≤ effMassLimit F L i x ∧
    (∀ n : ℕ, effMassLimit F L i x ≤ effMass F L i x n) ∧
    Tendsto (effMass F L i x) atTop (𝓝 (effMassLimit F L i x)) := by
  have hanti : Antitone (effMass F L i x) := antitone_nat_of_succ_le fun n => by
    unfold effMass
    have hrat := bHeat_effective_mass_ratio_monotone F L i hx n
    have hpos : 0 < euclidCorr F L i x (n + 1) / euclidCorr F L i x n :=
      div_pos (euclidCorr_pos_of_ne_zero F L i hx (n + 1))
        (euclidCorr_pos_of_ne_zero F L i hx n)
    have hlog := Real.log_le_log hpos hrat
    linarith
  have hbdd : BddBelow (Set.range (effMass F L i x)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact effMass_nonneg F L i hx n
  have hlim_nn : 0 ≤ effMassLimit F L i x :=
    le_ciInf fun n => effMass_nonneg F L i hx n
  have hlim_le : ∀ n : ℕ, effMassLimit F L i x ≤ effMass F L i x n := fun n =>
    ciInf_le hbdd n
  have htend : Tendsto (effMass F L i x) atTop (𝓝 (effMassLimit F L i x)) :=
    tendsto_atTop_ciInf hanti hbdd
  exact ⟨hanti, hlim_nn, hlim_le, htend⟩

/-- Exact telescoping identity: `-(Real.log (G(n) / G(0))) = ∑ k ∈ Finset.range n, effMass(x, k)`. -/
lemma neg_log_corr_ratio_eq_sum_effMass
    (i : F.α.space.X) {x : (L.actors i).operators.H} (hx : x ≠ 0) (n : ℕ) :
    -Real.log (euclidCorr F L i x n / euclidCorr F L i x 0) =
      ∑ k ∈ Finset.range n, effMass F L i x k := by
  induction n with
  | zero =>
    have h0 : euclidCorr F L i x 0 ≠ 0 := (euclidCorr_pos_of_ne_zero F L i hx 0).ne'
    simp [div_self h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold effMass
    have h0 : 0 < euclidCorr F L i x 0 := euclidCorr_pos_of_ne_zero F L i hx 0
    have hk : 0 < euclidCorr F L i x k := euclidCorr_pos_of_ne_zero F L i hx k
    have hk1 : 0 < euclidCorr F L i x (k + 1) := euclidCorr_pos_of_ne_zero F L i hx (k + 1)
    have hprod : euclidCorr F L i x (k + 1) / euclidCorr F L i x 0 =
        (euclidCorr F L i x k / euclidCorr F L i x 0) *
        (euclidCorr F L i x (k + 1) / euclidCorr F L i x k) := by
      field_simp [h0.ne', hk.ne']
    rw [hprod, Real.log_mul (div_pos hk h0).ne' (div_pos hk1 hk).ne']
    ring

/-- **Exact Asymptotic Correlator Decay-Rate Convergence**:
The exponential correlator decay rate `-(1 / n) * Real.log (G(n) / G(0))` converges as
`n → ∞` to the exact same effective-mass plateau `effMassLimit F L i x`! -/
theorem corr_log_decay_rate_tendsto_effMassLimit
    (i : F.α.space.X) {x : (L.actors i).operators.H} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => -(Real.log (euclidCorr F L i x n / euclidCorr F L i x 0)) / (n : ℝ))
      atTop (𝓝 (effMassLimit F L i x)) := by
  obtain ⟨hanti, _, hle, htend⟩ := effMass_antitone_and_converges F L i hx
  let M := effMassLimit F L i x
  let f := effMass F L i x
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ k in atTop, f k < M + ε / 2 :=
    htend.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  -- Pick `N₁ ≥ max (N₀ + 1) ...` so that `N₀ * (f 0 - M) / N₁ < ε / 2`
  have hdiff_nn : 0 ≤ f 0 - M := sub_nonneg.mpr (hle 0)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (N₀ : ℝ) * (f 0 - M) / ε)
  refine ⟨max (N₀ + 1) (max K 1), fun n hn => ?_⟩
  have hn_N0 : N₀ + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_K : K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_pos_nat : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn_pos_nat)
  rw [neg_log_corr_ratio_eq_sum_effMass F L i hx n, Real.dist_eq]
  -- Lower bound: `(∑ k < n, f k) / n ≥ M`
  have hsum_low : (n : ℝ) * M ≤ ∑ k ∈ Finset.range n, f k := by
    calc (n : ℝ) * M
        = ∑ _k ∈ Finset.range n, M := by simp
      _ ≤ ∑ k ∈ Finset.range n, f k := Finset.sum_le_sum fun k _ => hle k
  have hlow : M ≤ (∑ k ∈ Finset.range n, f k) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
  -- Upper bound: split sum at `N₀`
  have hN0_le : N₀ ≤ n := by omega
  have hsplit : ∑ k ∈ Finset.range n, f k =
      (∑ k ∈ Finset.range N₀, f k) + ∑ k ∈ Finset.Ico N₀ n, f k := by
    rw [← Finset.sum_range_add_sum_Ico _ hN0_le]
  have hhead : ∑ k ∈ Finset.range N₀, f k ≤ (N₀ : ℝ) * f 0 := by
    calc ∑ k ∈ Finset.range N₀, f k
        ≤ ∑ _k ∈ Finset.range N₀, f 0 := Finset.sum_le_sum fun k _ => hanti (Nat.zero_le k)
      _ = (N₀ : ℝ) * f 0 := by simp
  have htail : ∑ k ∈ Finset.Ico N₀ n, f k ≤ ((n - N₀ : ℕ) : ℝ) * (M + ε / 2) := by
    calc ∑ k ∈ Finset.Ico N₀ n, f k
        ≤ ∑ _k ∈ Finset.Ico N₀ n, (M + ε / 2) :=
          Finset.sum_le_sum fun k hk => (hN₀ k (Finset.mem_Ico.mp hk).1).le
      _ = ((n - N₀ : ℕ) : ℝ) * (M + ε / 2) := by simp [Nat.card_Ico]; ring
  have hcast_sub : ((n - N₀ : ℕ) : ℝ) = (n : ℝ) - (N₀ : ℝ) := Nat.cast_sub hN0_le
  have hK_lt : 2 * (N₀ : ℝ) * (f 0 - M) / ε < (n : ℝ) :=
    lt_of_lt_of_le hK (by exact_mod_cast hn_K)
  have herr_small : (N₀ : ℝ) * (f 0 - M) < (n : ℝ) * (ε / 2) := by
    have := (div_lt_iff₀ hε).mp hK_lt
    linarith
  have hsum_hi : ∑ k ∈ Finset.range n, f k < (n : ℝ) * (M + ε) := by
    rw [hcast_sub] at htail
    rw [hsplit]
    have hN0_nn : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
    nlinarith
  have hhi : (∑ k ∈ Finset.range n, f k) / (n : ℝ) < M + ε :=
    (div_lt_iff₀ hn_pos).mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- **Exact Variational Glueball-Mass Extraction Theorem on `YM.Spec.Final`**:
On EVERY nontrivial reconstructed Wightman phase `i` possessing a positive mass gap `m₀ > 0`
(`(L.actors i).momentum.region (subMassShell m₀) = 0`), let `M_gap := phaseMassGap F L i`.
Then:
1. `0 < M_gap` and `m₀ ≤ M_gap`;
2. **Universal Lower Floor**: for EVERY nonzero excited state `x ⊥ Ω_i` and EVERY `n : ℕ`,
   `M_gap ≤ effMassLimit F L i x ≤ effMass F L i x n`;
3. **Exact Sharp Realizability**: for EVERY `ε > 0`, there EXISTS a nonzero excited state
   `x ⊥ Ω_i` whose effective mass at EVERY Euclidean time `n : ℕ` (and its asymptotic plateau
   `effMassLimit F L i x`) satisfies
   `M_gap ≤ effMassLimit F L i x ≤ effMass F L i x n < M_gap + ε`! -/
theorem phaseMassGap_exact_effective_mass_extraction
    (i : F.α.space.X) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hgap₀ : (L.actors i).momentum.region (subMassShell m₀) = 0)
    (hnontriv : ∃ x : (L.actors i).operators.H,
      x ≠ 0 ∧ inner ℂ (L.actors i).operators.vacuum x = 0) :
    let M_gap := phaseMassGap F L i
    m₀ ≤ M_gap ∧
    0 < M_gap ∧
    (∀ (x : (L.actors i).operators.H), x ≠ 0 →
      inner ℂ (L.actors i).operators.vacuum x = 0 →
      ∀ n : ℕ, M_gap ≤ effMassLimit F L i x ∧ effMassLimit F L i x ≤ effMass F L i x n) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ x : (L.actors i).operators.H, x ≠ 0 ∧
        inner ℂ (L.actors i).operators.vacuum x = 0 ∧
        ∀ n : ℕ, M_gap ≤ effMassLimit F L i x ∧
          effMassLimit F L i x ≤ effMass F L i x n ∧
          effMass F L i x n < M_gap + ε) := by
  dsimp only
  let M_gap := phaseMassGap F L i
  have hatt := phase_exact_lightest_glueball_mass_attained F L i hm₀ hgap₀ hnontriv
  have hm0_le : m₀ ≤ M_gap := hatt.1
  have hM_pos : 0 < M_gap := hatt.2.1
  have hsub_M : (L.actors i).momentum.region (subMassShell M_gap) = 0 := hatt.2.2.1
  have hsharp : ∀ ε : ℝ, 0 < ε →
      (L.actors i).momentum.region (subMassShell (M_gap + ε)) ≠ 0 := hatt.2.2.2
  -- Universal floor for every nonzero excited state `x ⊥ Ω_i`
  have hfloor : ∀ (x : (L.actors i).operators.H), x ≠ 0 →
      inner ℂ (L.actors i).operators.vacuum x = 0 →
      ∀ n : ℕ, M_gap ≤ effMassLimit F L i x ∧ effMassLimit F L i x ≤ effMass F L i x n := by
    intro x hx hvac
    let qM := Real.exp (-M_gap)
    have hqM0 : 0 < qM := Real.exp_pos _
    have hqM1 : qM < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlogM : -Real.log qM = M_gap := by dsimp only [qM]; rw [Real.log_exp]; ring
    have hopenM : (L.actors i).momentum.region (openGap (-Real.log qM)) = 0 := by
      rw [hlogM]
      exact (phase_open_gap_iff_sub_mass_shell_zero F L i hM_pos).mpr hsub_M
    have hM_le_eff : ∀ k : ℕ, M_gap ≤ effMass F L i x k := fun k => by
      have hstep := (bHeat_correlator_two_sided_sandwich F L i hqM0 hqM1 hopenM hx hvac k).2.2
      have hk_pos : 0 < euclidCorr F L i x k := euclidCorr_pos_of_ne_zero F L i hx k
      have hk1_pos : 0 < euclidCorr F L i x (k + 1) := euclidCorr_pos_of_ne_zero F L i hx (k + 1)
      have hrat_le : euclidCorr F L i x (k + 1) / euclidCorr F L i x k ≤ qM :=
        (div_le_iff₀ hk_pos).mpr hstep
      have hlog := Real.log_le_log (div_pos hk1_pos hk_pos) hrat_le
      unfold effMass
      rw [← hlogM]
      linarith
    have hM_le_lim : M_gap ≤ effMassLimit F L i x := le_ciInf hM_le_eff
    have hlim_le := (effMass_antitone_and_converges F L i hx).2.2.1
    exact fun n => ⟨hM_le_lim, hlim_le n⟩
  -- Sharp realizability within any `ε > 0`
  have hrealize : ∀ ε : ℝ, 0 < ε →
      ∃ x : (L.actors i).operators.H, x ≠ 0 ∧
        inner ℂ (L.actors i).operators.vacuum x = 0 ∧
        ∀ n : ℕ, M_gap ≤ effMassLimit F L i x ∧
          effMassLimit F L i x ≤ effMass F L i x n ∧
          effMass F L i x n < M_gap + ε := by
    intro ε hε
    have hMeps_pos : 0 < M_gap + ε := by linarith
    let qE := Real.exp (-(M_gap + ε))
    have hqE0 : 0 < qE := Real.exp_pos _
    have hqE1 : qE < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlogE : -Real.log qE = M_gap + ε := by dsimp only [qE]; rw [Real.log_exp]; ring
    have heq := phase_five_way_mass_gap_equivalence F L i hqE0 hqE1
    rw [hlogE] at heq
    have hnot5 : ¬ (∀ x : (L.actors i).operators.H,
        inner ℂ (L.actors i).operators.vacuum x = 0 →
          (inner ℂ x (bHeat (L.J i) 1 x)).re ≤ qE * ‖x‖ ^ 2) := by
      intro h5
      exact hsharp ε hε (heq.2.1.mp (heq.1.mp (heq.2.2.2.2.mp h5)))
    push Not at hnot5
    obtain ⟨x, hvac, hgt⟩ := hnot5
    have hx : x ≠ 0 := by
      intro h0
      subst h0
      simp only [map_zero, inner_zero_left, Complex.zero_re, norm_zero, sq, mul_zero] at hgt
      exact lt_irrefl 0 hgt
    have h0_eq : euclidCorr F L i x 0 = ‖x‖ ^ 2 := euclidCorr_zero F L i x
    have h1_eq : euclidCorr F L i x 1 = (inner ℂ x (bHeat (L.J i) 1 x)).re := by
      unfold euclidCorr; simp
    have h0_pos : 0 < euclidCorr F L i x 0 := euclidCorr_pos_of_ne_zero F L i hx 0
    have hrat_gt : qE < euclidCorr F L i x 1 / euclidCorr F L i x 0 := by
      rw [lt_div_iff₀ h0_pos, h0_eq, h1_eq]
      exact hgt
    have heff0_lt : effMass F L i x 0 < M_gap + ε := by
      unfold effMass
      have hlog := Real.log_lt_log hqE0 hrat_gt
      rw [← hlogE]
      linarith
    have hanti := (effMass_antitone_and_converges F L i hx).1
    refine ⟨x, hx, hvac, fun n => ?_⟩
    obtain ⟨h1, h2⟩ := hfloor x hx hvac n
    exact ⟨h1, h2, lt_of_le_of_lt (hanti (Nat.zero_le n)) heff0_lt⟩
  exact ⟨hm0_le, hM_pos, hfloor, hrealize⟩

end UnifiedTheory.Clay.YangMills.ThreeReadingsEffectiveMassLimit
