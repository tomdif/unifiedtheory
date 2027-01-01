import ThreeReadingsFiveWayEquivalence

/-!
# Constructive Lattice Transfer-Matrix Spectral Gap → Complete Clay Wightman Mass Gap

Proves the **complete bottom-up operator bridge** from any family of regulated (e.g., lattice)
self-adjoint transfer matrices with a uniform excited-state spectral gap to the full accepted
October 2026 Clay Wightman (W0–W3) + relativistic mass-hyperboloid gap + connected clustering
+ vacuum-uniqueness certificate on **every** reconstructed continuum phase `i` of `YM.Spec.Final`!

Key results (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **`selfAdjoint_transfer_three_reading_identity` (Elementary Hilbert-Space SOS Identity)**:
   Without invoking any spectral theorem or operator square roots, proves for ANY self-adjoint
   bounded operator `S` on ANY complex Hilbert space `H`, ANY vector `u : H`, and ANY `q : ℝ`:
   `q * (‖u‖² - ‖S u‖²) - (‖S u‖² - ‖S (S u)‖²) = ‖q • u - S (S u)‖² + (1 - q) * (q * ‖u‖² - ‖S u‖²)`.
   Therefore `q < 1` and `‖S u‖² ≤ q * ‖u‖²` IMMEDIATELY imply the exact three-reading
   contraction `‖S u‖² - ‖S (S u)‖² ≤ q * (‖u‖² - ‖S u‖²)`.
2. **`regulated_transfer_matrix_gives_regulator_test`**:
   For any family of regulated Hilbert spaces `(H_j, Ω_j, S_j)` (`j : κ`) where each half-step
   transfer operator `S_j` is self-adjoint, fixes the unit vacuum `S_j Ω_j = Ω_j`, and obeys
   the uniform excited-state gap `‖S_j u‖² ≤ q * ‖u‖²` (`u ⊥ Ω_j`, `0 < q < 1`), the raw
   regulated correlators `C_reg v j n := ‖(S_j ^ n) (embed v j)‖²` (for **arbitrary**
   observables `embed v j`, with NO vacuum-subtraction needed!) unconditionally satisfy
   `RegulatorTest l C_reg q` along any `[NeBot l]` continuum-limit filter `l`.
3. **`uniform_lattice_transfer_gap_implies_complete_clay_certificate`**:
   End-to-end master theorem: combining `regulated_transfer_matrix_gives_regulator_test` with
   `three_readings_complete_wightman_clay_certificate`, `phase_five_way_mass_gap_equivalence`,
   and `phase_gap_vacuum_uniqueness` proves that ANY continuum limit `F : YM.Spec.Final C o S`
   whose regulated Schwinger functions arise from transfer matrices with uniform gap `q ∈ (0, 1)`
   automatically exhibits on **every** reconstructed Wightman phase `i`:
   - Full Wightman realization (W0–W3 + faithfulness);
   - Exact relativistic mass-hyperboloid gap `p² ≥ (-log q)²`;
   - All-time connected exponential clustering at correlation length `ξ = 1 / (-log q)`;
   - Exact vacuum uniqueness `Ker(H_i) = ℂ · Ω_i`.

Epistemic honesty: Proving that the actual 4D non-Abelian lattice Yang–Mills transfer matrices
satisfy the uniform spectral gap `‖S_j u‖² ≤ q * ‖u‖²` along a scaling limit `a_j → 0` remains
the core open Clay analytic problem.
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsTransferMatrixGap

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink YM.Boundary MeasureTheory Filter Set
open UnifiedTheory.Clay.YangMills.ThreeReadingsBridge
open UnifiedTheory.Clay.YangMills.ThreeReadingsEveryPhaseGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsRelativisticMassGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsPublicClayGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsCorrelationLength
open UnifiedTheory.Clay.YangMills.ThreeReadingsFiveWayEquivalence
open scoped Topology NNReal InnerProductSpace ComplexOrder

/-! ## Part 1: Elementary Self-Adjoint Sum-of-Squares Three-Reading Identity -/

/-- **Elementary Hilbert-Space Three-Reading Identity (Zero Spectral Theorem Needed!)**:
For any self-adjoint bounded linear operator `S` on a complex Hilbert space `H`,
any vector `u : H`, and any real scalar `q : ℝ`:
`q * (‖u‖² - ‖S u‖²) - (‖S u‖² - ‖S (S u)‖²) = ‖(q : ℂ) • u - S (S u)‖² + (1 - q) * (q * ‖u‖² - ‖S u‖²)`. -/
theorem selfAdjoint_transfer_three_reading_identity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) (hS : ∀ x y : H, inner ℂ (S x) y = inner ℂ x (S y))
    (q : ℝ) (u : H) :
    q * (‖u‖ ^ 2 - ‖S u‖ ^ 2) - (‖S u‖ ^ 2 - ‖S (S u)‖ ^ 2) =
      ‖(q : ℂ) • u - S (S u)‖ ^ 2 + (1 - q) * (q * ‖u‖ ^ 2 - ‖S u‖ ^ 2) := by
  have hcross : inner ℂ u (S (S u)) = ((‖S u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hS u (S u), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp
  have hre : RCLike.re (inner ℂ ((q : ℂ) • u) (S (S u))) = q * ‖S u‖ ^ 2 := by
    rw [inner_smul_left, hcross]
    change (((starRingEnd ℂ) (q : ℂ)) * ((‖S u‖ ^ 2 : ℝ) : ℂ)).re = q * ‖S u‖ ^ 2
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnorm_qu : ‖(q : ℂ) • u‖ ^ 2 = q ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hexp : ‖(q : ℂ) • u - S (S u)‖ ^ 2 =
      q ^ 2 * ‖u‖ ^ 2 - 2 * q * ‖S u‖ ^ 2 + ‖S (S u)‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hnorm_qu, hre]
    ring
  rw [hexp]
  ring

/-- Immediate corollary: if `S` is self-adjoint, `q < 1`, and `‖S u‖² ≤ q * ‖u‖²`, then
`‖S u‖² - ‖S (S u)‖² ≤ q * (‖u‖² - ‖S u‖²)`. -/
theorem selfAdjoint_gap_implies_three_reading_step
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) (hS : ∀ x y : H, inner ℂ (S x) y = inner ℂ x (S y))
    {q : ℝ} (hq1 : q < 1) {u : H} (hgap : ‖S u‖ ^ 2 ≤ q * ‖u‖ ^ 2) :
    ‖S u‖ ^ 2 - ‖S (S u)‖ ^ 2 ≤ q * (‖u‖ ^ 2 - ‖S u‖ ^ 2) := by
  have hid := selfAdjoint_transfer_three_reading_identity S hS q u
  have h1 : 0 ≤ ‖(q : ℂ) • u - S (S u)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 - q) * (q * ‖u‖ ^ 2 - ‖S u‖ ^ 2) := by nlinarith
  linarith

/-! ## Part 2: Regulated Lattice Transfer-Matrix Structure & Unconditional `RegulatorTest` -/

/-- A regulated (e.g., finite-volume lattice) reflection-positive half-step transfer matrix
with unit vacuum `Ω` and uniform excited-state spectral gap `q`. -/
structure RegulatedTransferChamber (q : ℝ) where
  H : Type*
  [normed : NormedAddCommGroup H]
  [innerProd : InnerProductSpace ℂ H]
  Ω : H
  Ω_norm : ‖Ω‖ = 1
  S : H →L[ℂ] H
  S_symm : ∀ x y : H, inner ℂ (S x) y = inner ℂ x (S y)
  S_vac : S Ω = Ω
  S_gap : ∀ u : H, inner ℂ Ω u = 0 → ‖S u‖ ^ 2 ≤ q * ‖u‖ ^ 2

attribute [instance] RegulatedTransferChamber.normed RegulatedTransferChamber.innerProd

/-- Vacuum subtraction cancels identically in the three-reading difference `changeAt`,
so ANY observable `w : M.H` (without requiring `w ⊥ M.Ω`!) obeys exact geometric decay
of discrete increments `‖S^(n+1) w‖² - ‖S^(n+2) w‖² ≤ q * (‖S^n w‖² - ‖S^(n+1) w‖²)`. -/
theorem RegulatedTransferChamber.three_reading_all_vectors
    {q : ℝ} (hq1 : q < 1) (M : RegulatedTransferChamber q) (w : M.H) (n : ℕ) :
    changeAt (fun k => ‖(M.S ^ k) w‖ ^ 2) (n + 1) ≤
      q * changeAt (fun k => ‖(M.S ^ k) w‖ ^ 2) n := by
  let c := inner ℂ M.Ω w
  let w_perp := w - c • M.Ω
  have hΩinner : inner ℂ M.Ω M.Ω = 1 := by
    rw [inner_self_eq_norm_sq_to_K, M.Ω_norm]; simp
  have hw_orth : inner ℂ M.Ω w_perp = 0 := by
    dsimp only [w_perp, c]
    rw [inner_sub_right, inner_smul_right, hΩinner, mul_one, sub_self]
  have hS_pow_vac : ∀ k : ℕ, (M.S ^ k) M.Ω = M.Ω := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change M.S ((M.S ^ k) M.Ω) = M.Ω
      rw [ih, M.S_vac]
  have hS_pow_orth : ∀ k : ℕ, inner ℂ M.Ω ((M.S ^ k) w_perp) = 0 := by
    intro k
    induction k with
    | zero => exact hw_orth
    | succ k ih =>
      rw [pow_succ']
      change inner ℂ M.Ω (M.S ((M.S ^ k) w_perp)) = 0
      rw [← M.S_symm, M.S_vac, ih]
  -- Pythagorean decomposition `‖S^k w‖² = ‖c • Ω‖² + ‖S^k w_perp‖²`
  have hpyth : ∀ k : ℕ, ‖(M.S ^ k) w‖ ^ 2 = ‖c • M.Ω‖ ^ 2 + ‖(M.S ^ k) w_perp‖ ^ 2 := by
    intro k
    have hdec : (M.S ^ k) w = c • M.Ω + (M.S ^ k) w_perp := by
      have hw : w = c • M.Ω + w_perp := by dsimp only [w_perp]; abel
      conv_lhs => rw [hw]
      rw [map_add, map_smul, hS_pow_vac k]
    rw [hdec, norm_add_sq (𝕜 := ℂ)]
    have h0 : inner ℂ (c • M.Ω) ((M.S ^ k) w_perp) = 0 := by
      rw [inner_smul_left, hS_pow_orth k, mul_zero]
    rw [h0]
    simp
  -- Cancel `‖c • Ω‖²` in `changeAt`!
  unfold changeAt
  dsimp only
  rw [hpyth n, hpyth (n + 1), hpyth (n + 1 + 1)]
  have hsub1 : (‖c • M.Ω‖ ^ 2 + ‖(M.S ^ n) w_perp‖ ^ 2) -
      (‖c • M.Ω‖ ^ 2 + ‖(M.S ^ (n + 1)) w_perp‖ ^ 2) =
      ‖(M.S ^ n) w_perp‖ ^ 2 - ‖M.S ((M.S ^ n) w_perp)‖ ^ 2 := by
    have hsucc : (M.S ^ (n + 1)) w_perp = M.S ((M.S ^ n) w_perp) := by rw [pow_succ']; rfl
    rw [hsucc]; ring
  have hsub2 : (‖c • M.Ω‖ ^ 2 + ‖(M.S ^ (n + 1)) w_perp‖ ^ 2) -
      (‖c • M.Ω‖ ^ 2 + ‖(M.S ^ (n + 1 + 1)) w_perp‖ ^ 2) =
      ‖M.S ((M.S ^ n) w_perp)‖ ^ 2 - ‖M.S (M.S ((M.S ^ n) w_perp))‖ ^ 2 := by
    have h1 : (M.S ^ (n + 1)) w_perp = M.S ((M.S ^ n) w_perp) := by rw [pow_succ']; rfl
    have h2 : (M.S ^ (n + 1 + 1)) w_perp = M.S (M.S ((M.S ^ n) w_perp)) := by
      rw [pow_succ', pow_succ']; rfl
    rw [h1, h2]; ring
  rw [hsub1, hsub2]
  exact selfAdjoint_gap_implies_three_reading_step M.S M.S_symm hq1
    (M.S_gap ((M.S ^ n) w_perp) (hS_pow_orth n))

/-! ## Part 3: End-to-End Transfer-Matrix Family → Complete Clay Wightman Certificate -/

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}

/-- Any family of regulated transfer-matrix chambers `(M j)` with uniform gap `q < 1`
automatically satisfies `RegulatorTest l C_reg q` for the unsubtracted correlators
`C_reg v j n = ‖((M j).S ^ n) (embed v j)‖²`. -/
theorem regulated_transfer_matrix_gives_regulator_test
    {κ : Type*} {l : Filter κ} [NeBot l] {q : ℝ} (hq1 : q < 1)
    (M : κ → RegulatedTransferChamber q)
    (embed : Future C.book timeAxis → (j : κ) → (M j).H) :
    RegulatorTest l (fun v j n => ‖((M j).S ^ n) (embed v j)‖ ^ 2) q := by
  apply regulator_test_of_eventually_geometric_diffs
  intro v n
  exact Eventually.of_forall fun j => (M j).three_reading_all_vectors hq1 (embed v j) n

/-- **Master Lattice-Transfer-Matrix to Complete Clay Wightman Mass-Gap Theorem**:
If the continuum extraction `F : YM.Spec.Final C o S` (`L : EveryPhase.Almanac F`) is
approximated along a limit filter `l` (`[NeBot l]`) by regulated reflection-positive
transfer matrices `(M j)` with a uniform excited-state spectral gap `q ∈ (0, 1)`, then
**every** reconstructed Wightman phase `i : F.α.space.X` simultaneously enjoys:
1. Complete Wightman (W0–W3) + relativistic Clay mass-hyperboloid gap `PhaseClayMassGapCertificate F L i q`;
2. Exact connected exponential clustering for all pairs of states `x, y` and all `t : ℝ≥0`;
3. Exact vacuum uniqueness `Ker(H_i) = ℂ · Ω_i`. -/
theorem uniform_lattice_transfer_gap_implies_complete_clay_certificate
    (F : Spec.Final C o S) (L : EveryPhase.Almanac F)
    {κ : Type*} {l : Filter κ} [NeBot l]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (M : κ → RegulatedTransferChamber q)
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
  have hreg := regulated_transfer_matrix_gives_regulator_test (C := C) (l := l) hq1 M embed
  intro i
  have hcert := three_readings_complete_wightman_clay_certificate F L hc hq0 hq1 hreg i
  have heq := phase_five_way_mass_gap_equivalence F L i hq0 hq1
  have hclust := heq.2.2.1.mp hcert.relativistic_sub_mass_shell_zero
  have h5 := heq.2.2.2.1.mp hclust
  have hvac_uniq := phase_gap_vacuum_uniqueness F L i hq1 h5
  exact ⟨hcert, hclust, hvac_uniq⟩

end UnifiedTheory.Clay.YangMills.ThreeReadingsTransferMatrixGap
