import ThreeReadingsCorrelationLength

/-!
# Five-Way Mass-Gap Equivalence & Constructive Regulator Bridge on `YM.Spec.Final`

Completes the exact logical structure of the Clay Yang–Mills mass gap on every
reconstructed Wightman phase `i : F.α.space.X` of `F : YM.Spec.Final C o S` (`L : EveryPhase.Almanac F`):

1. **`phase_open_gap_iff_sub_mass_shell_zero`**:
   Rest-frame open energy gap `(L.actors i).momentum.region (openGap m₀) = 0` (`m₀ > 0`)
   is **equivalent** to the full Lorentz-invariant relativistic mass-hyperboloid gap
   `(L.actors i).momentum.region (subMassShell m₀) = 0`.
2. **`phase_five_way_mass_gap_equivalence`**:
   For EVERY reconstructed phase `i : F.α.space.X` and EVERY `q ∈ (0, 1)` (with `m₀ = -Real.log q > 0`),
   proves the exact **five-way equivalence** between:
   - `(1)` **Three-reading loss contraction**: `∀ z : (L.chambers i).H.space, loss T' (T' z) ≤ q * loss T' z`,
   - `(2)` **Rest-frame spectral gap**: `(L.actors i).momentum.region (openGap (-Real.log q)) = 0`,
   - `(3)` **Relativistic mass-hyperboloid gap**: `(L.actors i).momentum.region (subMassShell (-Real.log q)) = 0`,
   - `(4)` **Connected Euclidean exponential clustering**:
     `∀ x y t, ‖inner ℂ x (bHeat (L.J i) t y) - inner ℂ x Ω_i * inner ℂ Ω_i y‖ ≤ q ^ (t : ℝ) * ‖x_⊥‖ * ‖y_⊥‖`,
   - `(5)` **Single unit-time excited contraction**:
     `∀ x, inner ℂ Ω_i x = 0 → (inner ℂ x (bHeat (L.J i) 1 x)).re ≤ q * ‖x‖ ^ 2`.
3. **`phase_gap_vacuum_uniqueness`**:
   Any of the five equivalent gap conditions implies exact vacuum uniqueness: every state
   fixed by Euclidean time evolution (`bHeat (L.J i) 1 x = x`) lies in `ℂ · Ω_i`.
4. **`regulator_test_of_eventually_geometric_diffs`**:
   Constructive bottom-up bridge: along any non-degenerate limit filter `l` (`[NeBot l]`),
   any regulated correlator family `C_reg v j n` whose discrete changes `changeAt (C_reg v j) n`
   eventually obey the uniform geometric ratio `≤ q` produces `RegulatorTest l C_reg q`,
   feeding directly into `three_readings_complete_wightman_clay_certificate`.

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsFiveWayEquivalence

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink YM.Boundary MeasureTheory Measure Filter Set
open UnifiedTheory.Clay.YangMills.ThreeReadingsBridge
open UnifiedTheory.Clay.YangMills.ThreeReadingsEveryPhaseGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsRelativisticMassGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsPublicClayGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsCorrelationLength
open scoped Topology NNReal InnerProductSpace ComplexOrder

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-! ## Helper Spectral Lemmas on a Fixed Reconstructed Phase `i` -/

/-- Exact integral formula for `loss T' (L.J i x)` and `loss T' (T' (L.J i x))` in terms of
the PVM spectral measure `μ = (L.actors i).momentum.diagonal x`. -/
private lemma loss_spectral_integrals (i : F.α.space.X) (x : (L.actors i).operators.H) :
    let T' := (L.chambers i).flow.E (1 / 2 : ℝ≥0)
    let μ := (L.actors i).momentum.diagonal x
    loss T' (L.J i x) = ∫ p, (1 - Real.exp (-p timeAxis)) ∂μ ∧
    loss T' (T' (L.J i x)) = ∫ p, (Real.exp (-p timeAxis) * (1 - Real.exp (-p timeAxis))) ∂μ := by
  dsimp only
  let T' := (L.chambers i).flow.E (1 / 2 : ℝ≥0)
  let μ := (L.actors i).momentum.diagonal x
  have hnorm_sq : ∀ k : ℕ, ‖(T' ^ k) (L.J i x)‖ ^ 2 =
      (inner ℂ x (bHeat (L.J i) (k : ℝ≥0) x)).re := by
    intro k
    have hpow : T' ^ k = (L.chambers i).flow.E ((k : ℝ≥0) * (1 / 2 : ℝ≥0)) := by
      induction k with
      | zero =>
        rw [pow_zero, Nat.cast_zero, zero_mul, (L.chambers i).flow.eZero]
        rfl
      | succ k ih =>
        rw [pow_succ, ih]
        change ((L.chambers i).flow.E ((k : ℝ≥0) * (1 / 2 : ℝ≥0))).comp
            ((L.chambers i).flow.E (1 / 2 : ℝ≥0)) =
          (L.chambers i).flow.E (((k + 1 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0))
        rw [← (L.chambers i).flow.time]
        congr 1
        push_cast
        ring
    have hsq_inner : ((‖(T' ^ k) (L.J i x)‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ (L.J i x) ((L.chambers i).flow.E (k : ℝ≥0) (L.J i x)) := by
      have hself : ((‖(T' ^ k) (L.J i x)‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ ((T' ^ k) (L.J i x)) ((T' ^ k) (L.J i x)) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
      rw [hself, hpow, (L.chambers i).flow.swing ((k : ℝ≥0) * (1 / 2 : ℝ≥0)) (L.J i x)]
      have hcomp : (L.chambers i).flow.E ((k : ℝ≥0) * (1 / 2 : ℝ≥0))
            ((L.chambers i).flow.E ((k : ℝ≥0) * (1 / 2 : ℝ≥0)) (L.J i x)) =
          (L.chambers i).flow.E (k : ℝ≥0) (L.J i x) := by
        change (((L.chambers i).flow.E ((k : ℝ≥0) * (1 / 2 : ℝ≥0))).comp
            ((L.chambers i).flow.E ((k : ℝ≥0) * (1 / 2 : ℝ≥0)))) (L.J i x) = _
        rw [← (L.chambers i).flow.time]
        have h2 : (k : ℝ≥0) * (1 / 2 : ℝ≥0) + (k : ℝ≥0) * (1 / 2 : ℝ≥0) = (k : ℝ≥0) := by
          rw [← mul_add]
          have : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by norm_num
          rw [this, mul_one]
        rw [h2]
      rw [hcomp]
    have hb : inner ℂ x (bHeat (L.J i) (k : ℝ≥0) x) =
        inner ℂ (L.J i x) ((L.chambers i).flow.E (k : ℝ≥0) (L.J i x)) := by
      unfold bHeat
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [hb, ← hsq_inner, Complex.ofReal_re]
  have h0 : ‖L.J i x‖ ^ 2 = ∫ p, boltz 0 p ∂μ := by
    have h := hnorm_sq 0
    have h0' : ‖L.J i x‖ ^ 2 = (inner ℂ x (bHeat (L.J i) 0 x)).re := by simpa using h
    rw [h0', bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re]
  have h1 : ‖T' (L.J i x)‖ ^ 2 = ∫ p, boltz 1 p ∂μ := by
    have h := hnorm_sq 1
    have h1' : ‖T' (L.J i x)‖ ^ 2 = (inner ℂ x (bHeat (L.J i) 1 x)).re := by simpa using h
    rw [h1', bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re]
  have h2 : ‖T' (T' (L.J i x))‖ ^ 2 = ∫ p, boltz 2 p ∂μ := by
    have h := hnorm_sq 2
    have h2' : ‖T' (T' (L.J i x))‖ ^ 2 = (inner ℂ x (bHeat (L.J i) 2 x)).re := by
      simpa [pow_two] using h
    rw [h2', bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re]
  have hcone_nn : ∀ᵐ p ∂μ, 0 ≤ p timeAxis :=
    (cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1
  have hi0 := boltz_int μ hcone_nn 0
  have hi1 := boltz_int μ hcone_nn 1
  have hi2 := boltz_int μ hcone_nn 2
  constructor
  · unfold loss
    rw [h0, h1, ← integral_sub hi0 hi1]
    apply integral_congr_ae
    filter_upwards with p
    simp [boltz]
  · unfold loss
    rw [h1, h2, ← integral_sub hi1 hi2]
    apply integral_congr_ae
    filter_upwards with p
    simp only [boltz, NNReal.coe_one, NNReal.coe_ofNat, neg_mul, one_mul]
    have h2e : Real.exp (-(2 * p timeAxis)) = Real.exp (-p timeAxis) * Real.exp (-p timeAxis) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2e]; ring

/-- Rest-frame open energy gap is equivalent to the full Lorentz-invariant mass-hyperboloid gap
on any reconstructed Wightman phase `i`. -/
theorem phase_open_gap_iff_sub_mass_shell_zero
    (i : F.α.space.X) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    (L.actors i).momentum.region (openGap m₀) = 0 ↔
    (L.actors i).momentum.region (subMassShell m₀) = 0 := by
  let P := (L.actors i).momentum
  constructor
  · intro hopen
    refine ContinuousLinearMap.ext fun x => ?_
    let μ := P.diagonal x
    apply (P.null_pair (measurable_subMassShell m₀) x).mp
    have hsub : subMassShell m₀ ⊆ μ.supportᶜ := by
      intro p hp hsupp
      obtain ⟨r, hr⟩ := exists_boost_into_openGap hm₀ hp
      let y := (L.actors i).action.V (Poincare.motion r) x
      have hy0 : P.diagonal y (openGap m₀) = 0 := by
        apply (P.null_pair (measurable_openGap m₀) y).mpr
        rw [hopen, _root_.zero_apply]
      have hmap := momentum_lorentz_push F L i r x
      have hpre0 : μ (Lorentz.act (Lorentz.dual r) ⁻¹' openGap m₀) = 0 := by
        have h1 : (μ.map (Lorentz.act (Lorentz.dual r))) (openGap m₀) = 0 := by
          rw [← hmap]; exact hy0
        rwa [Measure.map_apply (ContinuousLinearMap.continuous _).measurable
          (measurable_openGap m₀)] at h1
      have hopen_pre : IsOpen (Lorentz.act (Lorentz.dual r) ⁻¹' openGap m₀) :=
        (isOpen_openGap m₀).preimage (ContinuousLinearMap.continuous _)
      have hpos_pre : 0 < μ (Lorentz.act (Lorentz.dual r) ⁻¹' openGap m₀) :=
        ((Measure.mem_support_iff_forall _).1 hsupp) _ (hopen_pre.mem_nhds hr)
      exact hpos_pre.ne' hpre0
    exact measure_mono_null hsub measure_compl_support
  · intro hsub
    refine ContinuousLinearMap.ext fun x => ?_
    let μ := P.diagonal x
    apply (P.null_pair (measurable_openGap m₀) x).mp
    have hsub0 : μ (subMassShell m₀) = 0 :=
      (P.null_pair (measurable_subMassShell m₀) x).mpr (by rw [hsub, _root_.zero_apply])
    have hcone_ae : μ coneᶜ = 0 := by
      have := cave (L.cores i) x
      rwa [ae_iff] at this
    have hinc : openGap m₀ ⊆ subMassShell m₀ ∪ coneᶜ := by
      intro p hp
      change 0 < p timeAxis ∧ p timeAxis < m₀ at hp
      by_cases hc : p ∈ cone
      · left
        refine ⟨hc, ?_, ?_⟩
        · intro hp0
          have h0 : p timeAxis = 0 := by simp [hp0]
          linarith [hp.1]
        · unfold YM.Mink.m
          have hsp_nn : 0 ≤ ‖spatial p‖ ^ 2 := sq_nonneg _
          have ht_sq : (time p) ^ 2 < m₀ ^ 2 := by
            have hp1 : 0 < time p := hp.1
            have hp2 : time p < m₀ := hp.2
            nlinarith
          linarith
      · exact Or.inr hc
    exact measure_mono_null hinc (measure_union_null hsub0 hcone_ae)

/-- Helper: given an open gap `openGap (-log q) = 0`, every `x ⊥ Ω_i` obeys all-time decay
`(inner ℂ x (bHeat (L.J i) t x)).re ≤ q ^ (t : ℝ) * ‖x‖²`. -/
private lemma open_gap_implies_all_time_decay
    (i : F.α.space.X) {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    (hopen : (L.actors i).momentum.region (openGap (-Real.log q)) = 0)
    (x : (L.actors i).operators.H) (hvac : inner ℂ (L.actors i).operators.vacuum x = 0)
    (t : ℝ≥0) :
    (inner ℂ x (bHeat (L.J i) t x)).re ≤ q ^ (t : ℝ) * ‖x‖ ^ 2 := by
  let P := (L.actors i).momentum
  let μ := P.diagonal x
  have hzero : P.region zeroE x = 0 := by
    rw [EveryPhase.all_plant L i x, hvac, zero_smul]
  have hz : ∀ᵐ p ∂μ, p ∉ zeroE := by
    apply (ae_iff).mpr
    simp only [not_not]
    exact (P.null_pair zeroE_m x).mpr hzero
  have hg : ∀ᵐ p ∂μ, p ∉ openGap (-Real.log q) := by
    apply (ae_iff).mpr
    simp only [not_not]
    exact (P.null_pair (measurable_openGap (-Real.log q)) x).mpr (by rw [hopen, _root_.zero_apply])
  have hge : ∀ᵐ p ∂μ, -Real.log q ≤ time p := by
    filter_upwards [cave (L.cores i) x, hz, hg] with p hp hzp hgp
    have hn : 0 ≤ p timeAxis := ((cone_self _).mp hp).1
    change p timeAxis ≠ 0 at hzp
    change ¬ (0 < p timeAxis ∧ p timeAxis < -Real.log q) at hgp
    exact le_of_not_gt fun hlt => hgp ⟨lt_of_le_of_ne hn hzp.symm, hlt⟩
  have hi := boltz_int μ ((cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1) t
  have hexp_eq : Real.exp (-(t : ℝ) * (-Real.log q)) = q ^ (t : ℝ) := by
    rw [Real.rpow_def_of_pos hq0]
    congr 1
    ring
  have hh := integral_mono_ae hi (integrable_const (q ^ (t : ℝ)))
    (hge.mono fun p hp => by
      rw [← hexp_eq]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr t.property)))
  have hm : μ.real univ = ‖x‖ ^ 2 := by
    rw [P.same MeasurableSet.univ, P.all]
    rfl
  rw [bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re]
  simpa only [integral_const, smul_eq_mul, hm, mul_comm] using hh

/-- Helper: given an open gap `openGap (-log q) = 0`, prove connected exponential clustering
for all `x, y, t`. -/
private lemma open_gap_implies_connected_clustering
    (i : F.α.space.X) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hopen : (L.actors i).momentum.region (openGap (-Real.log q)) = 0)
    (x y : (L.actors i).operators.H) (t : ℝ≥0) :
    let Ω := (L.actors i).operators.vacuum
    ‖inner ℂ x (bHeat (L.J i) t y) - inner ℂ x Ω * inner ℂ Ω y‖ ≤
      q ^ (t : ℝ) * ‖x - inner ℂ Ω x • Ω‖ * ‖y - inner ℂ Ω y • Ω‖ := by
  dsimp only
  let Ω := (L.actors i).operators.vacuum
  let x_perp := x - inner ℂ Ω x • Ω
  let y_perp := y - inner ℂ Ω y • Ω
  have hΩnorm : ‖Ω‖ = 1 := (L.cores i).total.norm
  have hΩinner : inner ℂ Ω Ω = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩnorm]; simp
  have hx_orth : inner ℂ Ω x_perp = 0 := by
    dsimp only [x_perp]
    rw [inner_sub_right, inner_smul_right, hΩinner, mul_one, sub_self]
  have hy_orth : inner ℂ Ω y_perp = 0 := by
    dsimp only [y_perp]
    rw [inner_sub_right, inner_smul_right, hΩinner, mul_one, sub_self]
  have hconn : inner ℂ x (bHeat (L.J i) t y) - inner ℂ x Ω * inner ℂ Ω y =
      inner ℂ x_perp (bHeat (L.J i) t y_perp) := by
    have hvac := bHeat_vacuum F L i t
    have hB_y : bHeat (L.J i) t y_perp = bHeat (L.J i) t y - inner ℂ Ω y • Ω := by
      dsimp only [y_perp]
      rw [map_sub, map_smul, hvac]
    have hΩ_By : inner ℂ Ω (bHeat (L.J i) t y_perp) = 0 := by
      rw [← bHeat_symm F L i t Ω y_perp, hvac, hy_orth]
    dsimp only [x_perp]
    rw [inner_sub_left, inner_smul_left, hΩ_By, mul_zero, sub_zero, hB_y,
      inner_sub_right, inner_smul_right, mul_comm]
  rw [hconn]
  have hdx := open_gap_implies_all_time_decay F L i hq0 hq1 hopen x_perp hx_orth t
  have hdy := open_gap_implies_all_time_decay F L i hq0 hq1 hopen y_perp hy_orth t
  have hcs := bHeat_cauchy_schwarz F L i t x_perp y_perp
  have hqt_pos : 0 < q ^ (t : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hsq : ‖inner ℂ x_perp (bHeat (L.J i) t y_perp)‖ ^ 2 ≤
      (q ^ (t : ℝ) * ‖x_perp‖ * ‖y_perp‖) ^ 2 := by
    have hnn_y : 0 ≤ (inner ℂ y_perp (bHeat (L.J i) t y_perp)).re := bHeat_nonneg F L i t y_perp
    have hprod :
        (inner ℂ x_perp (bHeat (L.J i) t x_perp)).re *
          (inner ℂ y_perp (bHeat (L.J i) t y_perp)).re ≤
        (q ^ (t : ℝ) * ‖x_perp‖ ^ 2) * (q ^ (t : ℝ) * ‖y_perp‖ ^ 2) :=
      mul_le_mul hdx hdy hnn_y (by positivity)
    calc
      ‖inner ℂ x_perp (bHeat (L.J i) t y_perp)‖ ^ 2
        ≤ (inner ℂ x_perp (bHeat (L.J i) t x_perp)).re *
            (inner ℂ y_perp (bHeat (L.J i) t y_perp)).re := hcs
      _ ≤ (q ^ (t : ℝ) * ‖x_perp‖ ^ 2) * (q ^ (t : ℝ) * ‖y_perp‖ ^ 2) := hprod
      _ = (q ^ (t : ℝ) * ‖x_perp‖ * ‖y_perp‖) ^ 2 := by ring
  have hnn_rhs : 0 ≤ q ^ (t : ℝ) * ‖x_perp‖ * ‖y_perp‖ := by positivity
  nlinarith [norm_nonneg (inner ℂ x_perp (bHeat (L.J i) t y_perp))]

/-- Helper: single unit-time contraction on excited states implies rest-frame open gap
`openGap (-log q) = 0`. -/
private lemma unit_time_contraction_implies_open_gap
    (i : F.α.space.X) {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    (h1 : ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
      (inner ℂ x (bHeat (L.J i) 1 x)).re ≤ q * ‖x‖ ^ 2) :
    (L.actors i).momentum.region (openGap (-Real.log q)) = 0 := by
  let P := (L.actors i).momentum
  have hlow : ∀ ε : ℝ, ε < -Real.log q → P.region (lowE ε) = 0 := by
    intro ε hε
    by_contra hn
    obtain ⟨x, hx, ho, hlo⟩ := low_band_heat_lower F L i ε hn
    have hup := h1 x ho
    have hl1 := hlo 1
    simp only [NNReal.coe_one, neg_mul, one_mul] at hl1
    have hqlt : q < Real.exp (-ε) := by
      rw [← Real.exp_log hq0]
      exact Real.exp_lt_exp.mpr (by linarith)
    have hnpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    nlinarith
  refine ContinuousLinearMap.ext fun x => ?_
  let μ := P.diagonal x
  apply (P.null_pair (measurable_openGap (-Real.log q)) x).mp
  have hcov : openGap (-Real.log q) ⊆ ⋃ n : ℕ, lowE (-Real.log q - 1 / ((n : ℝ) + 1)) := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hp.2)
    refine mem_iUnion.mpr ⟨n, hp.1, ?_⟩
    linarith
  have hzero_n : ∀ n : ℕ, μ (lowE (-Real.log q - 1 / ((n : ℝ) + 1))) = 0 := by
    intro n
    apply (P.null_pair (measurable_low _) x).mpr
    have hlt : -Real.log q - 1 / ((n : ℝ) + 1) < -Real.log q := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [hlow _ hlt, _root_.zero_apply]
  exact measure_mono_null hcov (measure_iUnion_null hzero_n)

/-- Helper: three-reading loss contraction on chamber `i` implies rest-frame open gap
`openGap (-log q) = 0`. -/
private lemma three_reading_loss_implies_open_gap
    (i : F.α.space.X) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hloss : let T' := (L.chambers i).flow.E (1 / 2 : ℝ≥0)
             ∀ z : (L.chambers i).H.space, loss T' (T' z) ≤ q * loss T' z) :
    (L.actors i).momentum.region (openGap (-Real.log q)) = 0 := by
  dsimp only at hloss
  let P := (L.actors i).momentum
  have hmpos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hband : ∀ a b : ℝ, 0 < a → a ≤ b → b < -Real.log q →
      P.region {p : E4 | a ≤ p timeAxis ∧ p timeAxis ≤ b} = 0 := by
    intro a b ha _hab hblt
    let S_ab : Set E4 := {p : E4 | a ≤ p timeAxis ∧ p timeAxis ≤ b}
    have hS_m : MeasurableSet S_ab :=
      (isClosed_le continuous_const clock_cont).measurableSet.inter
        (isClosed_le clock_cont continuous_const).measurableSet
    refine ContinuousLinearMap.ext fun x => ?_
    let y := P.region S_ab x
    let μ := P.diagonal y
    have hsupp_ab : ∀ᵐ p ∂μ, p ∈ S_ab := by
      apply (ae_iff).mpr
      apply (P.null_pair hS_m.compl y).mpr
      change P.region S_abᶜ (P.region S_ab x) = 0
      rw [← ContinuousLinearMap.comp_apply, P.joins hS_m.compl hS_m,
        compl_inter_self, P.none, _root_.zero_apply]
    obtain ⟨hl1, hl2⟩ := loss_spectral_integrals F L i y
    have hle_loss := hloss (L.J i y)
    rw [hl1, hl2] at hle_loss
    have hcone_nn : ∀ᵐ p ∂μ, 0 ≤ p timeAxis :=
      (cave (L.cores i) y).mono fun p hp => ((cone_self _).mp hp).1
    have hint1 : Integrable (fun p : E4 => 1 - Real.exp (-p timeAxis)) μ := by
      have hi0 := boltz_int μ hcone_nn 0
      have hi1 := boltz_int μ hcone_nn 1
      refine (hi0.sub hi1).congr ?_
      filter_upwards with p
      simp [boltz]
    have hint2 : Integrable (fun p : E4 => Real.exp (-p timeAxis) * (1 - Real.exp (-p timeAxis))) μ := by
      have hi1 := boltz_int μ hcone_nn 1
      have hi2 := boltz_int μ hcone_nn 2
      refine (hi1.sub hi2).congr ?_
      filter_upwards with p
      simp only [Pi.sub_apply, boltz, NNReal.coe_one, NNReal.coe_ofNat, neg_mul, one_mul]
      have h2e : Real.exp (-(2 * p timeAxis)) = Real.exp (-p timeAxis) * Real.exp (-p timeAxis) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2e]; ring
    let c_pos := (Real.exp (-b) - q) * (1 - Real.exp (-a))
    have hq_lt_eb : q < Real.exp (-b) := by
      calc q = Real.exp (Real.log q) := (Real.exp_log hq0).symm
        _ < Real.exp (-b) := Real.exp_lt_exp.mpr (by linarith)
    have hea_lt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hc_pos : 0 < c_pos := mul_pos (sub_pos.mpr hq_lt_eb) (sub_pos.mpr hea_lt1)
    have hdiff_ge : ∫ _, c_pos ∂μ ≤
        ∫ p, (Real.exp (-p timeAxis) * (1 - Real.exp (-p timeAxis)) -
          q * (1 - Real.exp (-p timeAxis))) ∂μ := by
      apply integral_mono_ae (integrable_const _) (hint2.sub (hint1.const_mul q))
      filter_upwards [hsupp_ab] with p ⟨hpa, hpb⟩
      have h1 : Real.exp (-b) ≤ Real.exp (-p timeAxis) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-p timeAxis) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
      have hsub1 : Real.exp (-b) - q ≤ Real.exp (-p timeAxis) - q := by linarith
      have hsub2 : 1 - Real.exp (-a) ≤ 1 - Real.exp (-p timeAxis) := by linarith
      have hnn2 : 0 ≤ 1 - Real.exp (-a) := (sub_pos.mpr hea_lt1).le
      have hprod := mul_le_mul hsub1 hsub2 hnn2 (by linarith)
      simp only [Pi.sub_apply]
      dsimp only [c_pos]
      linarith
    have hdiff_le : ∫ p, (Real.exp (-p timeAxis) * (1 - Real.exp (-p timeAxis)) -
        q * (1 - Real.exp (-p timeAxis))) ∂μ ≤ 0 := by
      rw [integral_sub hint2 (hint1.const_mul q), integral_const_mul]
      linarith
    have hm : μ.real univ = ‖y‖ ^ 2 := by
      rw [P.same MeasurableSet.univ, P.all]
      rfl
    have hconst_int : ∫ _, c_pos ∂μ = c_pos * ‖y‖ ^ 2 := by
      rw [integral_const, smul_eq_mul, hm, mul_comm]
    by_contra hyne
    have hypos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyne)
    have hpos_prod : 0 < c_pos * ‖y‖ ^ 2 := mul_pos hc_pos hypos
    linarith
  refine ContinuousLinearMap.ext fun x => ?_
  let μ := P.diagonal x
  apply (P.null_pair (measurable_openGap (-Real.log q)) x).mp
  let a_seq : ℕ → ℝ := fun n => (-Real.log q) / ((n : ℝ) + 3)
  let b_seq : ℕ → ℝ := fun n => (-Real.log q) * ((n : ℝ) + 2) / ((n : ℝ) + 3)
  have hcover : openGap (-Real.log q) ⊆
      ⋃ n : ℕ, {p : E4 | a_seq n ≤ p timeAxis ∧ p timeAxis ≤ b_seq n} := by
    intro p hp
    change 0 < p timeAxis ∧ p timeAxis < -Real.log q at hp
    obtain ⟨n1, hn1⟩ := exists_nat_gt ((-Real.log q) / p timeAxis)
    obtain ⟨n2, hn2⟩ := exists_nat_gt ((-Real.log q) / ((-Real.log q) - p timeAxis))
    let n := max n1 n2
    refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · dsimp only [a_seq]
      have hd : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      rw [div_le_iff₀ hd]
      have h1 : (-Real.log q) < (n1 : ℝ) * p timeAxis := (div_lt_iff₀ hp.1).mp hn1
      have hle : (n1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      nlinarith
    · dsimp only [b_seq]
      have hd : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      rw [le_div_iff₀ hd]
      have hdiff : 0 < (-Real.log q) - p timeAxis := sub_pos.mpr hp.2
      have h2 : (-Real.log q) < (n2 : ℝ) * ((-Real.log q) - p timeAxis) :=
        (div_lt_iff₀ hdiff).mp hn2
      have hle : (n2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      nlinarith
  have hnull : μ (⋃ n : ℕ, {p : E4 | a_seq n ≤ p timeAxis ∧ p timeAxis ≤ b_seq n}) = 0 := by
    apply measure_iUnion_null
    intro n
    have hd : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have ha : 0 < a_seq n := div_pos hmpos hd
    have hab : a_seq n ≤ b_seq n := by
      dsimp only [a_seq, b_seq]
      rw [div_le_div_iff_of_pos_right hd]
      nlinarith
    have hblt : b_seq n < -Real.log q := by
      dsimp only [b_seq]
      rw [div_lt_iff₀ hd]
      nlinarith
    have hSm : MeasurableSet {p : E4 | a_seq n ≤ p timeAxis ∧ p timeAxis ≤ b_seq n} :=
      (isClosed_le continuous_const clock_cont).measurableSet.inter
        (isClosed_le clock_cont continuous_const).measurableSet
    exact (P.null_pair hSm x).mpr (by rw [hband _ _ ha hab hblt, _root_.zero_apply])
  exact measure_mono_null hcover hnull

/-! ## Main Theorem 1: Five-Way Equivalence on Every Reconstructed Phase -/

/-- **Exact Five-Way Clay Mass-Gap Equivalence on Every Reconstructed Wightman Phase**:
On ANY reconstructed phase `i : F.α.space.X` of `F : YM.Spec.Final C o S`, for ANY
`q ∈ (0, 1)` (with mass gap `m₀ = -Real.log q > 0`), all five formulations of the
spectral mass gap are logically equivalent:
1. Three-reading loss contraction `∀ z, loss T' (T' z) ≤ q * loss T' z`;
2. Rest-frame open gap `(L.actors i).momentum.region (openGap (-Real.log q)) = 0`;
3. Relativistic mass-hyperboloid gap `(L.actors i).momentum.region (subMassShell (-Real.log q)) = 0`;
4. Connected Euclidean exponential clustering `∀ x y t, ‖⟨x, bHeat(t) y⟩ - ⟨x, Ω⟩⟨Ω, y⟩‖ ≤ q^t ‖x_⊥‖ ‖y_⊥‖`;
5. Single unit-time excited contraction `∀ x ⊥ Ω, (⟨x, bHeat(1) x⟩).re ≤ q ‖x‖²`. -/
theorem phase_five_way_mass_gap_equivalence
    (i : F.α.space.X) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let T' := (L.chambers i).flow.E (1 / 2 : ℝ≥0)
    let Ω := (L.actors i).operators.vacuum
    let m₀ := -Real.log q
    let P1 := ∀ z : (L.chambers i).H.space, loss T' (T' z) ≤ q * loss T' z
    let P2 := (L.actors i).momentum.region (openGap m₀) = 0
    let P3 := (L.actors i).momentum.region (subMassShell m₀) = 0
    let P4 := ∀ (x y : (L.actors i).operators.H) (t : ℝ≥0),
      ‖inner ℂ x (bHeat (L.J i) t y) - inner ℂ x Ω * inner ℂ Ω y‖ ≤
        q ^ (t : ℝ) * ‖x - inner ℂ Ω x • Ω‖ * ‖y - inner ℂ Ω y • Ω‖
    let P5 := ∀ x : (L.actors i).operators.H, inner ℂ Ω x = 0 →
      (inner ℂ x (bHeat (L.J i) 1 x)).re ≤ q * ‖x‖ ^ 2
    (P1 ↔ P2) ∧ (P2 ↔ P3) ∧ (P3 ↔ P4) ∧ (P4 ↔ P5) ∧ (P5 ↔ P1) := by
  dsimp only
  have hmpos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have h12 : (∀ z : (L.chambers i).H.space,
      loss ((L.chambers i).flow.E (1 / 2 : ℝ≥0)) (((L.chambers i).flow.E (1 / 2 : ℝ≥0)) z) ≤
        q * loss ((L.chambers i).flow.E (1 / 2 : ℝ≥0)) z) →
      (L.actors i).momentum.region (openGap (-Real.log q)) = 0 :=
    three_reading_loss_implies_open_gap F L i hq0 hq1
  have h21 : (L.actors i).momentum.region (openGap (-Real.log q)) = 0 →
      ∀ z : (L.chambers i).H.space,
        loss ((L.chambers i).flow.E (1 / 2 : ℝ≥0)) (((L.chambers i).flow.E (1 / 2 : ℝ≥0)) z) ≤
          q * loss ((L.chambers i).flow.E (1 / 2 : ℝ≥0)) z := by
    intro hopen z
    have h := phase_gap_implies_three_reading_loss F L i hmpos hopen z
    have hexp : Real.exp (-(-Real.log q)) = q := by rw [neg_neg, Real.exp_log hq0]
    rwa [hexp] at h
  have h23 := phase_open_gap_iff_sub_mass_shell_zero F L i hmpos
  have h24 : (L.actors i).momentum.region (openGap (-Real.log q)) = 0 →
      ∀ (x y : (L.actors i).operators.H) (t : ℝ≥0),
        ‖inner ℂ x (bHeat (L.J i) t y) -
            inner ℂ x (L.actors i).operators.vacuum * inner ℂ (L.actors i).operators.vacuum y‖ ≤
          q ^ (t : ℝ) * ‖x - inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum‖ *
            ‖y - inner ℂ (L.actors i).operators.vacuum y • (L.actors i).operators.vacuum‖ :=
    open_gap_implies_connected_clustering F L i hq0 hq1
  have h45 : (∀ (x y : (L.actors i).operators.H) (t : ℝ≥0),
        ‖inner ℂ x (bHeat (L.J i) t y) -
            inner ℂ x (L.actors i).operators.vacuum * inner ℂ (L.actors i).operators.vacuum y‖ ≤
          q ^ (t : ℝ) * ‖x - inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum‖ *
            ‖y - inner ℂ (L.actors i).operators.vacuum y • (L.actors i).operators.vacuum‖) →
      ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
        (inner ℂ x (bHeat (L.J i) 1 x)).re ≤ q * ‖x‖ ^ 2 := by
    intro hclust x hvac
    have hc := hclust x x 1
    simp only [hvac, zero_smul, sub_zero, mul_zero, NNReal.coe_one, Real.rpow_one] at hc
    have hre_le : (inner ℂ x (bHeat (L.J i) 1 x)).re ≤ ‖inner ℂ x (bHeat (L.J i) 1 x)‖ :=
      Complex.re_le_norm _
    have hsq : q * ‖x‖ * ‖x‖ = q * ‖x‖ ^ 2 := by ring
    linarith
  have h52 := unit_time_contraction_implies_open_gap F L i hq0 hq1
  exact ⟨⟨h12, h21⟩, h23, ⟨fun h3 => h24 (h23.mpr h3), fun h4 => h23.mp (h52 (h45 h4))⟩,
    ⟨h45, fun h5 => h24 (h52 h5)⟩, ⟨fun h5 => h21 (h52 h5), fun h1 => h45 (h24 (h12 h1))⟩⟩

/-! ## Main Theorem 2: Vacuum Uniqueness from Any Mass-Gap Condition -/

/-- **Vacuum Uniqueness (`Ker(H) = ℂ · Ω_i`)**:
If a reconstructed phase `i` has a single-step excited contraction `q < 1` (equivalently any
of the five gap conditions above), then every state `x` invariant under Euclidean time
evolution `bHeat (L.J i) 1 x = x` is a scalar multiple of the vacuum `Ω_i`. -/
theorem phase_gap_vacuum_uniqueness
    (i : F.α.space.X) {q : ℝ} (hq1 : q < 1)
    (h5 : ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
      (inner ℂ x (bHeat (L.J i) 1 x)).re ≤ q * ‖x‖ ^ 2)
    (x : (L.actors i).operators.H) (hfix : bHeat (L.J i) 1 x = x) :
    x = inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum := by
  let Ω := (L.actors i).operators.vacuum
  let x_perp := x - inner ℂ Ω x • Ω
  have hΩnorm : ‖Ω‖ = 1 := (L.cores i).total.norm
  have hΩinner : inner ℂ Ω Ω = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩnorm]; simp
  have hx_orth : inner ℂ Ω x_perp = 0 := by
    dsimp only [x_perp]
    rw [inner_sub_right, inner_smul_right, hΩinner, mul_one, sub_self]
  have hfix_perp : bHeat (L.J i) 1 x_perp = x_perp := by
    dsimp only [x_perp]
    rw [map_sub, map_smul, hfix, bHeat_vacuum F L i 1]
  have hle := h5 x_perp hx_orth
  rw [hfix_perp] at hle
  have hself : (inner ℂ x_perp x_perp).re = ‖x_perp‖ ^ 2 := by
    have h1 : inner ℂ x_perp x_perp = ((‖x_perp‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
    rw [h1, Complex.ofReal_re]
  rw [hself] at hle
  have h0 : x_perp = 0 := by
    by_contra hne
    have hpos : 0 < ‖x_perp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    nlinarith
  exact sub_eq_zero.mp h0

/-! ## Main Theorem 3: Constructive Bottom-Up Regulator Bridge -/

/-- **Constructive Sufficient Condition for `RegulatorTest l C_reg q`**:
Along any non-degenerate limit filter `l` (`[NeBot l]`), any regulated correlator family
`C_reg v j n` whose discrete time increments `changeAt (C_reg v j) n` eventually satisfy
the geometric decay bound `changeAt (C_reg v j) (n + 1) ≤ q * changeAt (C_reg v j) n`
automatically satisfies `RegulatorTest l C_reg q` — triggering the entire
`three_readings_complete_wightman_clay_certificate` and `phase_five_way_mass_gap_equivalence`
chain across every reconstructed Wightman phase `i`. -/
theorem regulator_test_of_eventually_geometric_diffs
    {κ : Type*} {l : Filter κ} [NeBot l]
    {C_reg : Future C.book timeAxis → κ → ℕ → ℝ} {q : ℝ}
    (hgeo : ∀ (v : Future C.book timeAxis) (n : ℕ),
      ∀ᶠ j in l, changeAt (C_reg v j) (n + 1) ≤ q * changeAt (C_reg v j) n) :
    RegulatorTest l C_reg q := by
  intro v N
  refine ⟨N, le_rfl, fun ε hε => ?_⟩
  exact ((hgeo v N).mono fun j hj => by linarith).frequently

end UnifiedTheory.Clay.YangMills.ThreeReadingsFiveWayEquivalence
