import ThreeReadingsTransferMatrixGap

/-!
# Asymptotic Finite-Volume Gap Stability, Log-Convexity & Effective-Mass Monotonicity on `YM.Spec.Final`

Extends `ThreeReadingsTransferMatrixGap` with two fundamental analytical properties of the
reconstructed continuum theory on `YM.Spec.Final`:

1. **Asymptotic Finite-Volume / Lattice-Artifact Gap Stability (`asymptotic_transfer_gap_implies_complete_clay_certificate`)**:
   In real lattice gauge theory (Lüscher finite-volume mass shifts `m(L_j) = m_∞ + O(e^{-m_∞ L_j})`,
   `O(a_j)` discretization shifts), the regulated contraction factor `q_j` approaches `q ∈ (0, 1)`
   only asymptotically (`Tendsto q_j l (𝓝 q)`, or even `∀ᶠ j in l, q_j ≤ q + δ` for every `δ > 0`)
   and may exceed `q` at every finite `j`. We prove unconditionally that ANY family of regulated
   transfer chambers `M j : RegulatedTransferChamber (q_j)` with `Tendsto q_j l (𝓝 q)` (`0 < q < 1`)
   STILL satisfies the exact sharp `RegulatorTest l C_reg q`, transferring the FULL sharp continuum
   mass gap `m₀ = -Real.log q`, Wightman W0–W3, connected clustering, and vacuum uniqueness to
   **every** reconstructed phase `i : F.α.space.X`!
2. **Exact Euclidean Log-Convexity (`bHeat_log_convex`)**:
   For EVERY reconstructed phase `i`, EVERY state `x`, and EVERY `s, t : ℝ≥0`:
   `(inner ℂ x (bHeat (L.J i) ((s + t) / 2) x)).re ^ 2 ≤ (inner ℂ x (bHeat (L.J i) s x)).re * (inner ℂ x (bHeat (L.J i) t x)).re`.
3. **Exact Multi-Step Ratio Contraction / Effective-Mass Floor (`phase_gap_effective_mass_floor`)**:
   Whenever a phase `i` has mass gap `m₀ = -Real.log q > 0`, EVERY excited state `x ⊥ Ω_i`
   and EVERY pair of Euclidean times `t, s : ℝ≥0` satisfy the exact ratio contraction
   `(inner ℂ x (bHeat (L.J i) (t + s) x)).re ≤ q ^ (s : ℝ) * (inner ℂ x (bHeat (L.J i) t x)).re`
   (equivalently, the effective mass at every time slice `t` stays bounded below by `m₀`)!

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsFiniteVolumeGlueballGap

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink YM.Boundary MeasureTheory Filter Set
open UnifiedTheory.Clay.YangMills.ThreeReadingsBridge
open UnifiedTheory.Clay.YangMills.ThreeReadingsEveryPhaseGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsRelativisticMassGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsPublicClayGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsCorrelationLength
open UnifiedTheory.Clay.YangMills.ThreeReadingsFiveWayEquivalence
open UnifiedTheory.Clay.YangMills.ThreeReadingsTransferMatrixGap
open scoped Topology NNReal InnerProductSpace ComplexOrder

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}

/-! ## Part 1: Asymptotic Finite-Volume / Lattice-Artifact Gap Stability -/

/-- **Asymptotic `RegulatorTest` Stability Under `q_j → q < 1`**:
Even when each regulated transfer chamber `M j` only satisfies a regulator-dependent gap
`q_j` with `Tendsto q_j l (𝓝 q)` (`q < 1`, so `q_j` may strictly exceed `q` at every finite `j`!),
as long as the correlators converge along `l`, the sharp continuum `RegulatorTest l C_reg q`
holds unconditionally! -/
theorem asymptotic_transfer_matrix_gives_regulator_test
    (F : Spec.Final C o S)
    {κ : Type*} {l : Filter κ} [NeBot l]
    {q : ℝ} (hq1 : q < 1) {q_seq : κ → ℝ} (hq_lim : Tendsto q_seq l (𝓝 q))
    (M : (j : κ) → RegulatedTransferChamber (q_seq j))
    (embed : Future C.book timeAxis → (j : κ) → (M j).H)
    (hc : ∀ v n, Tendsto (fun j => ‖((M j).S ^ n) (embed v j)‖ ^ 2) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n))) :
    RegulatorTest l (fun v j n => ‖((M j).S ^ n) (embed v j)‖ ^ 2) q := by
  intro v N
  refine ⟨N, le_rfl, fun ε hε => ?_⟩
  let C_reg : κ → ℕ → ℝ := fun j n => ‖((M j).S ^ n) (embed v j)‖ ^ 2
  let rN := raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) N
  let rN1 := raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) (N + 1)
  have hdiff_lim : Tendsto (fun j => changeAt (C_reg j) N) l (𝓝 (rN - rN1)) := by
    unfold changeAt
    exact (hc v N).sub (hc v (N + 1))
  -- Eventually `q_seq j < 1` and `(q_seq j - q) * changeAt (C_reg j) N < ε`!
  have hprod_lim : Tendsto (fun j => (q_seq j - q) * changeAt (C_reg j) N) l (𝓝 0) := by
    have hqsub : Tendsto (fun j => q_seq j - q) l (𝓝 (q - q)) := hq_lim.sub tendsto_const_nhds
    have hmul := hqsub.mul hdiff_lim
    simpa [sub_self, zero_mul] using hmul
  have hev_lt1 : ∀ᶠ j in l, q_seq j < 1 :=
    hq_lim.eventually (Iio_mem_nhds hq1)
  have hev_eps : ∀ᶠ j in l, (q_seq j - q) * changeAt (C_reg j) N < ε :=
    hprod_lim.eventually (Iio_mem_nhds hε)
  refine (hev_lt1.and hev_eps).mono (fun j ⟨hqj1, hepsj⟩ => ?_) |>.frequently
  have hstep := (M j).three_reading_all_vectors hqj1 (embed v j) N
  have hrew : q_seq j * changeAt (C_reg j) N =
      q * changeAt (C_reg j) N + (q_seq j - q) * changeAt (C_reg j) N := by ring
  dsimp only [C_reg] at hrew hepsj ⊢
  linarith

/-- **Asymptotic Finite-Volume Gap Stability Master Theorem**:
If regulated reflection-positive transfer matrices `(M j)` have regulator-dependent gaps
`q_seq j → q ∈ (0, 1)` (allowing arbitrary finite-volume / discretization corrections
vanishing in the scaling limit!), then **every** reconstructed continuum Wightman phase `i`
of `YM.Spec.Final` inherits the **exact sharp** continuum mass gap `m₀ = -Real.log q`,
full Wightman (W0–W3), connected clustering, and vacuum uniqueness! -/
theorem asymptotic_transfer_gap_implies_complete_clay_certificate
    (F : Spec.Final C o S) (L : EveryPhase.Almanac F)
    {κ : Type*} {l : Filter κ} [NeBot l]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {q_seq : κ → ℝ} (hq_lim : Tendsto q_seq l (𝓝 q))
    (M : (j : κ) → RegulatedTransferChamber (q_seq j))
    (embed : Future C.book timeAxis → (j : κ) → (M j).H)
    (hc : ∀ v n, Tendsto (fun j => ‖((M j).S ^ n) (embed v j)‖ ^ 2) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n))) :
    ∀ i : F.α.space.X,
      PhaseClayMassGapCertificate F L i q ∧
      (∀ (x y : (L.actors i).operators.H) (t : ℝ≥0),
        ‖inner ℂ x (bHeat (L.J i) t y) -
            inner ℂ x (L.actors i).operators.vacuum * inner ℂ (L.actors i).operators.vacuum y‖ ≤
          q ^ (t : ℝ) * ‖x - inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum‖ *
            ‖y - inner ℂ (L.actors i).operators.vacuum y • (L.actors i).operators.vacuum‖) ∧
      (∀ x : (L.actors i).operators.H, bHeat (L.J i) 1 x = x →
        x = inner ℂ (L.actors i).operators.vacuum x • (L.actors i).operators.vacuum) := by
  have hreg := asymptotic_transfer_matrix_gives_regulator_test F hq1 hq_lim M embed hc
  intro i
  have hcert := three_readings_complete_wightman_clay_certificate F L hc hq0 hq1 hreg i
  have heq := phase_five_way_mass_gap_equivalence F L i hq0 hq1
  have hclust := heq.2.2.1.mp hcert.relativistic_sub_mass_shell_zero
  have h5 := heq.2.2.2.1.mp hclust
  have hvac_uniq := phase_gap_vacuum_uniqueness F L i hq1 h5
  exact ⟨hcert, hclust, hvac_uniq⟩

/-! ## Part 2: Exact Euclidean Log-Convexity & Effective-Mass Monotonicity -/

/-- **Exact Euclidean Log-Convexity of Two-Point Correlators**:
For EVERY reconstructed Wightman phase `i`, EVERY state `x`, and EVERY `s, t : ℝ≥0`:
`(inner ℂ x (bHeat (L.J i) ((s + t) / 2) x)).re ^ 2 ≤ (inner ℂ x (bHeat (L.J i) s x)).re * (inner ℂ x (bHeat (L.J i) t x)).re`.
Equivalently, the effective mass `m_eff(t) = -log(G(t+1) / G(t))` is monotonically non-increasing in `t`! -/
theorem bHeat_log_convex
    (F : Spec.Final C o S) (L : EveryPhase.Almanac F)
    (i : F.α.space.X) (x : (L.actors i).operators.H) (s t : ℝ≥0) :
    (inner ℂ x (bHeat (L.J i) ((s + t) / 2) x)).re ^ 2 ≤
      (inner ℂ x (bHeat (L.J i) s x)).re * (inner ℂ x (bHeat (L.J i) t x)).re := by
  -- Use `bHeat_pair` + Cauchy–Schwarz via quadratic positivity `∫ (r * e^{-s p/2} + e^{-t p/2})² dμ ≥ 0`!
  let μ := (L.actors i).momentum.diagonal x
  have hcone_nn : ∀ᵐ p ∂μ, 0 ≤ p timeAxis :=
    (cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1
  have his := boltz_int μ hcone_nn s
  have hit := boltz_int μ hcone_nn t
  have him := boltz_int μ hcone_nn ((s + t) / 2)
  let A := ∫ p, boltz s p ∂μ
  let B := ∫ p, boltz ((s + t) / 2) p ∂μ
  let C_val := ∫ p, boltz t p ∂μ
  rw [bHeat_pair (L.links i) (L.cores i), bHeat_pair (L.links i) (L.cores i),
      bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
  change B ^ 2 ≤ A * C_val
  have hA : 0 ≤ A := integral_nonneg fun p => (Real.exp_pos _).le
  have hC : 0 ≤ C_val := integral_nonneg fun p => (Real.exp_pos _).le
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A + 2 * r * B + C_val := by
    intro r
    have hcomb :
        r ^ 2 * A + 2 * r * B + C_val =
          ∫ p, (r ^ 2 * boltz s p + 2 * r * boltz ((s + t) / 2) p + boltz t p) ∂μ := by
      have hi1 := his.const_mul (r ^ 2)
      have hi2 := him.const_mul (2 * r)
      have hi12 : Integrable (fun p => r ^ 2 * boltz s p + 2 * r * boltz ((s + t) / 2) p) μ :=
        hi1.add hi2
      rw [integral_add hi12 hit, integral_add hi1 hi2,
          integral_const_mul, integral_const_mul]
    rw [hcomb]
    apply integral_nonneg
    intro p
    change 0 ≤ r ^ 2 * boltz s p + 2 * r * boltz ((s + t) / 2) p + boltz t p
    have hsq : r ^ 2 * boltz s p + 2 * r * boltz ((s + t) / 2) p + boltz t p =
        (r * Real.exp (-((s : ℝ) / 2) * p timeAxis) + Real.exp (-((t : ℝ) / 2) * p timeAxis)) ^ 2 := by
      unfold boltz
      have hs : Real.exp (-((s : ℝ) / 2) * p timeAxis) * Real.exp (-((s : ℝ) / 2) * p timeAxis) =
          Real.exp (-(s : ℝ) * p timeAxis) := by
        rw [← Real.exp_add]; congr 1; ring
      have ht : Real.exp (-((t : ℝ) / 2) * p timeAxis) * Real.exp (-((t : ℝ) / 2) * p timeAxis) =
          Real.exp (-(t : ℝ) * p timeAxis) := by
        rw [← Real.exp_add]; congr 1; ring
      have hm : Real.exp (-((s : ℝ) / 2) * p timeAxis) * Real.exp (-((t : ℝ) / 2) * p timeAxis) =
          Real.exp (-(((s + t) / 2 : ℝ≥0) : ℝ) * p timeAxis) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [← hs, ← ht, ← hm]
      ring
    rw [hsq]
    exact sq_nonneg _
  by_cases hA0 : A = 0
  · by_cases hB0 : B = 0
    · rw [hB0, hA0]; norm_num
    · exfalso
      have := hquad (-(C_val + 1) / (2 * B))
      rw [hA0, mul_zero, zero_add] at this
      have hne : 2 * B ≠ 0 := mul_ne_zero (by norm_num) hB0
      have hcancel : 2 * (-(C_val + 1) / (2 * B)) * B = -(C_val + 1) := by field_simp
      linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (-B / A)
    have hsimpl : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C_val = C_val - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hsimpl] at hmin
    have hle : B ^ 2 / A ≤ C_val := by linarith
    have := (div_le_iff₀ hApos).mp hle
    linarith

/-- **Exact Multi-Step Ratio Contraction / Effective-Mass Floor**:
On ANY reconstructed phase `i` with open gap `openGap (-Real.log q) = 0` (`q ∈ (0, 1)`),
for EVERY excited state `x ⊥ Ω_i` and EVERY Euclidean times `t, s : ℝ≥0`:
`(inner ℂ x (bHeat (L.J i) (t + s) x)).re ≤ q ^ (s : ℝ) * (inner ℂ x (bHeat (L.J i) t x)).re`. -/
theorem phase_gap_effective_mass_floor
    (F : Spec.Final C o S) (L : EveryPhase.Almanac F)
    (i : F.α.space.X) {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1)
    (hopen : (L.actors i).momentum.region (openGap (-Real.log q)) = 0)
    (x : (L.actors i).operators.H) (hvac : inner ℂ (L.actors i).operators.vacuum x = 0)
    (t s : ℝ≥0) :
    (inner ℂ x (bHeat (L.J i) (t + s) x)).re ≤
      q ^ (s : ℝ) * (inner ℂ x (bHeat (L.J i) t x)).re := by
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
  have hcone_nn : ∀ᵐ p ∂μ, 0 ≤ p timeAxis :=
    (cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1
  have hits := boltz_int μ hcone_nn (t + s)
  have hit := boltz_int μ hcone_nn t
  rw [bHeat_pair (L.links i) (L.cores i), bHeat_pair (L.links i) (L.cores i),
      Complex.ofReal_re, Complex.ofReal_re, ← integral_const_mul]
  apply integral_mono_ae hits (hit.const_mul _)
  filter_upwards [hge] with p hp
  unfold boltz
  have hsplit : Real.exp (-((t + s : ℝ≥0) : ℝ) * p timeAxis) =
      Real.exp (-(s : ℝ) * p timeAxis) * Real.exp (-(t : ℝ) * p timeAxis) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hsplit]
  have hs_le : Real.exp (-(s : ℝ) * p timeAxis) ≤ q ^ (s : ℝ) := by
    rw [Real.rpow_def_of_pos hq0]
    apply Real.exp_le_exp.mpr
    have hsnn : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
    change -Real.log q ≤ p timeAxis at hp
    nlinarith
  exact mul_le_mul_of_nonneg_right hs_le (Real.exp_pos _).le

end UnifiedTheory.Clay.YangMills.ThreeReadingsFiniteVolumeGlueballGap
