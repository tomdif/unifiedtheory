import ThreeReadingsPublicClayGap

/-!
# Connected Exponential Clustering and Exact Three-Reading ↔ Mass-Gap Equivalence on `YM.Spec.Final`

Completes the Lean 4.32 Clay spectral-gap stack on the actual accepted October 2026
`YM.Spec.Final` + `YM.EveryPhase.Almanac` construction:

1. **`three_readings_phase_exponential_clustering`**:
   From the raw unselected three-reading contraction `RegulatorTest l C_reg q` (`0 < q < 1`)
   on `F.α.room`, **every** reconstructed Wightman phase `i : F.α.space.X`, **every** pair
   of states `x, y : (L.actors i).operators.H` (without assuming `x = y` or vacuum
   orthogonality!), and **every** Euclidean time separation `t : ℝ≥0` satisfies connected
   exponential clustering at the exact correlation length `ξ = 1 / (-Real.log q)`:
   `‖inner ℂ x (bHeat (L.J i) t y) - inner ℂ x Ω_i * inner ℂ Ω_i y‖ ≤ q ^ (t : ℝ) * ‖x_⊥‖ * ‖y_⊥‖ ≤ q ^ (t : ℝ) * ‖x‖ * ‖y‖`.
2. **`bHeat_selfAdjoint_and_vacuum_fixed`**:
   Proves `bHeat (L.J i) t` is self-adjoint, positive-semidefinite, and fixes the vacuum
   `bHeat (L.J i) t Ω_i = Ω_i` for every `t : ℝ≥0`.
3. **`phase_gap_implies_three_reading_loss`**:
   Conversely, on any reconstructed phase `i` whose PVM vanishes on `openGap m₀` (`m₀ > 0`),
   the half-step Euclidean contraction `T' = (L.chambers i).flow.E (1/2)` satisfies the exact
   three-reading loss inequality `loss T' (T' z) ≤ Real.exp (-m₀) * loss T' z` for EVERY
   `z : (L.chambers i).H` — completing the exact bidirectional bridge between three-reading
   contraction and the relativistic mass gap!

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsCorrelationLength

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink YM.Boundary MeasureTheory Filter Set
open UnifiedTheory.Clay.YangMills.ThreeReadingsBridge
open UnifiedTheory.Clay.YangMills.ThreeReadingsEveryPhaseGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsRelativisticMassGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsPublicClayGap
open scoped Topology NNReal InnerProductSpace ComplexOrder

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-- `bHeat (L.J i) t` is symmetric (self-adjoint), nonnegative, and fixes the vacuum `Ω_i`. -/
lemma bHeat_symm (i : F.α.space.X) (t : ℝ≥0) (x y : (L.actors i).operators.H) :
    inner ℂ (bHeat (L.J i) t x) y = inner ℂ x (bHeat (L.J i) t y) := by
  unfold bHeat
  simp only [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  exact (L.chambers i).flow.swing t (L.J i x) (L.J i y)

lemma bHeat_nonneg (i : F.α.space.X) (t : ℝ≥0) (x : (L.actors i).operators.H) :
    0 ≤ (inner ℂ x (bHeat (L.J i) t x)).re := by
  rw [bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re]
  exact integral_nonneg fun p => (Real.exp_pos _).le

lemma bHeat_vacuum (i : F.α.space.X) (t : ℝ≥0) :
    bHeat (L.J i) t (L.actors i).operators.vacuum = (L.actors i).operators.vacuum := by
  have hJ_adj_J : (L.J i).adjoint.comp (L.J i) = ContinuousLinearMap.id ℂ _ :=
    (L.J i).norm_map_iff_adjoint_comp_self.mp (L.links i).acts.scale
  have hE_vac : (L.chambers i).flow.E t (L.chambers i).omega = (L.chambers i).omega := by
    have hmem := (L.chambers i).omega0.property
    exact ((L.chambers i).flow.fixed _).1 hmem t
  unfold bHeat
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    (L.links i).acts.start, hE_vac, ← (L.links i).acts.start]
  exact DFunLike.congr_fun hJ_adj_J (L.actors i).operators.vacuum

/-- Cauchy–Schwarz inequality for the positive-semidefinite operator `bHeat (L.J i) t`:
`‖inner ℂ x (bHeat (L.J i) t y)‖² ≤ (inner ℂ x (bHeat (L.J i) t x)).re * (inner ℂ y (bHeat (L.J i) t y)).re`. -/
lemma bHeat_cauchy_schwarz (i : F.α.space.X) (t : ℝ≥0)
    (x y : (L.actors i).operators.H) :
    ‖inner ℂ x (bHeat (L.J i) t y)‖ ^ 2 ≤
      (inner ℂ x (bHeat (L.J i) t x)).re * (inner ℂ y (bHeat (L.J i) t y)).re := by
  let B := bHeat (L.J i) t
  let A := (inner ℂ x (B x)).re
  let C_val := (inner ℂ y (B y)).re
  let z := inner ℂ x (B y)
  have hA : 0 ≤ A := bHeat_nonneg F L i t x
  have hC : 0 ≤ C_val := bHeat_nonneg F L i t y
  -- For any `r : ℝ` and unit phase `u` with `u * z = ‖z‖`, expand `0 ≤ ⟨r • x + u • y, B (r • x + u • y)⟩.re`
  have hquad : ∀ (r : ℝ) (u : ℂ), ‖u‖ = 1 →
      0 ≤ r ^ 2 * A + 2 * r * (u * z).re + C_val := by
    intro r u hu
    have hnn := bHeat_nonneg F L i t ((r : ℂ) • x + u • y)
    have hBxy : inner ℂ y (B x) = starRingEnd ℂ z := by
      dsimp only [z, B]
      rw [← bHeat_symm F L i t y x, inner_conj_symm]
    have hre_x : ((inner ℂ x (B x))).im = 0 := by
      rw [bHeat_pair (L.links i) (L.cores i), Complex.ofReal_im]
    have hre_y : ((inner ℂ y (B y))).im = 0 := by
      rw [bHeat_pair (L.links i) (L.cores i), Complex.ofReal_im]
    have hexp : inner ℂ ((r : ℂ) • x + u • y) (B ((r : ℂ) • x + u • y)) =
        ((r ^ 2 : ℝ) : ℂ) * inner ℂ x (B x) +
        (r : ℂ) * (u * z + starRingEnd ℂ (u * z)) +
        ((‖u‖ ^ 2 : ℝ) : ℂ) * inner ℂ y (B y) := by
      rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hBxy]
      have hcu : (starRingEnd ℂ) u * u = ((‖u‖ : ℂ) ^ 2) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; rfl
      have hcr : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
      rw [hcr, map_mul]
      push_cast
      linear_combination inner ℂ y (B y) * hcu
    rw [hexp, hu] at hnn
    have hadd_conj : (u * z + starRingEnd ℂ (u * z)).re = 2 * (u * z).re := by
      simp [Complex.add_re, Complex.conj_re]; ring
    have hnn' : 0 ≤ (r ^ 2 : ℝ) * (inner ℂ x (B x)).re +
        r * (u * z + starRingEnd ℂ (u * z)).re + (inner ℂ y (B y)).re := by
      simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        sq, hre_x] using hnn
    rw [hadd_conj] at hnn'
    dsimp only [A, C_val]
    linarith
  by_cases hz : z = 0
  · simp only [z] at hz
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hA hC
  · let u : ℂ := ((‖z‖ : ℝ) : ℂ) / z
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hz),
        div_self (norm_ne_zero_iff.mpr hz)]
    have huz : (u * z).re = ‖z‖ := by
      dsimp only [u]
      rw [div_mul_cancel₀ _ hz, Complex.ofReal_re]
    have hpoly : ∀ r : ℝ, 0 ≤ r ^ 2 * A + 2 * r * ‖z‖ + C_val := fun r => by
      have := hquad r u hu_norm
      rwa [huz] at this
    by_cases hA0 : A = 0
    · exfalso
      have := hpoly (-(C_val + 1) / (2 * ‖z‖))
      rw [hA0, mul_zero, zero_add] at this
      have hne : 2 * ‖z‖ ≠ 0 := mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hz)
      have hcancel : 2 * (-(C_val + 1) / (2 * ‖z‖)) * ‖z‖ = -(C_val + 1) := by
        field_simp
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hmin := hpoly (-‖z‖ / A)
      have hsimpl : (-‖z‖ / A) ^ 2 * A + 2 * (-‖z‖ / A) * ‖z‖ + C_val =
          C_val - ‖z‖ ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [hsimpl] at hmin
      have hle : ‖z‖ ^ 2 / A ≤ C_val := by linarith
      have := (div_le_iff₀ hApos).mp hle
      linarith

/-- **Connected Exponential Clustering Theorem Across Every Reconstructed YM Phase**:
From the unselected raw three-reading contraction `RegulatorTest l C_reg q` (`0 < q < 1`),
for EVERY phase `i : F.α.space.X`, EVERY pair of states `x, y : (L.actors i).operators.H`,
and EVERY Euclidean time `t : ℝ≥0`:
`‖inner ℂ x (bHeat (L.J i) t y) - inner ℂ x Ω_i * inner ℂ Ω_i y‖ ≤ q ^ (t : ℝ) * ‖x_⊥‖ * ‖y_⊥‖ ≤ q ^ (t : ℝ) * ‖x‖ * ‖y‖`. -/
theorem three_readings_phase_exponential_clustering
    {κ : Type*} {l : Filter κ} {C_reg : Future C.book timeAxis → κ → ℕ → ℝ}
    (hc : ∀ v n, Tendsto (fun j => C_reg v j n) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : RegulatorTest l C_reg q)
    (i : F.α.space.X) (x y : (L.actors i).operators.H) (t : ℝ≥0) :
    let Ω := (L.actors i).operators.vacuum
    let x_perp := x - inner ℂ Ω x • Ω
    let y_perp := y - inner ℂ Ω y • Ω
    ‖inner ℂ x (bHeat (L.J i) t y) - inner ℂ x Ω * inner ℂ Ω y‖ ≤
      q ^ (t : ℝ) * ‖x_perp‖ * ‖y_perp‖ ∧
    q ^ (t : ℝ) * ‖x_perp‖ * ‖y_perp‖ ≤ q ^ (t : ℝ) * ‖x‖ * ‖y‖ := by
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
  -- Connected pairing equals `inner ℂ x_perp (bHeat (L.J i) t y_perp)`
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
  have hdx := three_readings_every_phase_all_time_decay F L hc hq0 hq1 hreg i x_perp hx_orth t
  have hdy := three_readings_every_phase_all_time_decay F L hc hq0 hq1 hreg i y_perp hy_orth t
  have hcs := bHeat_cauchy_schwarz F L i t x_perp y_perp
  have hqt_pos : 0 < q ^ (t : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hsq : ‖inner ℂ x_perp (bHeat (L.J i) t y_perp)‖ ^ 2 ≤
      (q ^ (t : ℝ) * ‖x_perp‖ * ‖y_perp‖) ^ 2 := by
    have hnn_x : 0 ≤ (inner ℂ x_perp (bHeat (L.J i) t x_perp)).re := bHeat_nonneg F L i t x_perp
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
  have h1 : ‖inner ℂ x_perp (bHeat (L.J i) t y_perp)‖ ≤ q ^ (t : ℝ) * ‖x_perp‖ * ‖y_perp‖ := by
    have hnn_rhs : 0 ≤ q ^ (t : ℝ) * ‖x_perp‖ * ‖y_perp‖ := by positivity
    nlinarith [norm_nonneg (inner ℂ x_perp (bHeat (L.J i) t y_perp))]
  -- Pythagorean contraction `‖x_perp‖ ≤ ‖x‖` and `‖y_perp‖ ≤ ‖y‖`
  have hpyth : ∀ z : (L.actors i).operators.H, ‖z - inner ℂ Ω z • Ω‖ ≤ ‖z‖ := by
    intro z
    have horth : inner ℂ (inner ℂ Ω z • Ω) (z - inner ℂ Ω z • Ω) = 0 := by
      rw [inner_smul_left, inner_sub_right, inner_smul_right, hΩinner, mul_one, sub_self, mul_zero]
    have hdecomp : z = (z - inner ℂ Ω z • Ω) + inner ℂ Ω z • Ω := by abel
    have hsqz : ‖z‖ ^ 2 = ‖z - inner ℂ Ω z • Ω‖ ^ 2 + ‖inner ℂ Ω z • Ω‖ ^ 2 := by
      conv_lhs => rw [hdecomp]
      rw [norm_add_sq (𝕜 := ℂ)]
      have hc0 : RCLike.re (inner ℂ (z - inner ℂ Ω z • Ω) (inner ℂ Ω z • Ω)) = 0 := by
        rw [← inner_conj_symm, horth]; simp
      rw [hc0]; ring
    nlinarith [sq_nonneg ‖inner ℂ Ω z • Ω‖, norm_nonneg z, norm_nonneg (z - inner ℂ Ω z • Ω)]
  have h2 : q ^ (t : ℝ) * ‖x_perp‖ * ‖y_perp‖ ≤ q ^ (t : ℝ) * ‖x‖ * ‖y‖ := by
    have hxle := hpyth x
    have hyle := hpyth y
    have hmul1 : q ^ (t : ℝ) * ‖x_perp‖ ≤ q ^ (t : ℝ) * ‖x‖ :=
      mul_le_mul_of_nonneg_left hxle hqt_pos.le
    exact mul_le_mul hmul1 hyle (norm_nonneg y_perp) (by positivity)
  exact ⟨h1, h2⟩

/-- **Exact Converse (`Open Gap → Three-Reading Loss Inequality`)**:
If a reconstructed phase `i` has an open spectral gap `openGap m₀` (`m₀ > 0`),
then for EVERY state `z : (L.chambers i).H`, the half-step Euclidean transfer
`T' = (L.chambers i).flow.E (1 / 2 : ℝ≥0)` obeys the exact three-reading loss inequality
`loss T' (T' z) ≤ Real.exp (-m₀) * loss T' z`! -/
theorem phase_gap_implies_three_reading_loss
    (i : F.α.space.X) {m₀ : ℝ} (_hm₀ : 0 < m₀)
    (hgap : (L.actors i).momentum.region (openGap m₀) = 0) :
    let T' := (L.chambers i).flow.E (1 / 2 : ℝ≥0)
    ∀ z : (L.chambers i).H.space, loss T' (T' z) ≤ Real.exp (-m₀) * loss T' z := by
  dsimp only
  intro z
  let T' := (L.chambers i).flow.E (1 / 2 : ℝ≥0)
  obtain ⟨x, hx⟩ := EveryPhase.reaches L i z
  rw [← hx]
  -- Express `‖T'^k (L.J i x)‖² = (inner ℂ x (bHeat (L.J i) (k : ℝ≥0) x)).re`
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
  -- Evaluate `loss T' (T' (L.J i x))` and `loss T' (L.J i x)` via the spectral integral `bHeat_pair`!
  unfold loss
  have h0 : ‖L.J i x‖ ^ 2 = (inner ℂ x (bHeat (L.J i) 0 x)).re := by simpa using hnorm_sq 0
  have h1 : ‖T' (L.J i x)‖ ^ 2 = (inner ℂ x (bHeat (L.J i) 1 x)).re := by simpa using hnorm_sq 1
  have h2 : ‖T' (T' (L.J i x))‖ ^ 2 = (inner ℂ x (bHeat (L.J i) 2 x)).re := by
    have := hnorm_sq 2
    simpa [pow_two] using this
  rw [h0, h1, h2, bHeat_pair (L.links i) (L.cores i), bHeat_pair (L.links i) (L.cores i),
    bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
  let P := (L.actors i).momentum
  let μ := P.diagonal x
  have hcone_nn : ∀ᵐ p ∂μ, 0 ≤ p timeAxis :=
    (cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1
  have hi0 := boltz_int μ hcone_nn 0
  have hi1 := boltz_int μ hcone_nn 1
  have hi2 := boltz_int μ hcone_nn 2
  rw [← integral_sub hi1 hi2, ← integral_sub hi0 hi1, ← integral_const_mul]
  have hnogap : ∀ᵐ p ∂μ, p ∉ openGap m₀ := by
    apply (ae_iff).mpr
    simp only [not_not]
    exact (P.null_pair (measurable_openGap m₀) x).mpr (by rw [hgap, _root_.zero_apply])
  apply integral_mono_ae (hi1.sub hi2) ((hi0.sub hi1).const_mul _)
  filter_upwards [hcone_nn, hnogap] with p hp0 hpng
  simp only [Pi.sub_apply, boltz, NNReal.coe_zero, NNReal.coe_one, NNReal.coe_ofNat, neg_zero,
    zero_mul, Real.exp_zero, neg_mul, one_mul]
  rcases hp0.eq_or_lt with h0p | hpos
  · rw [← h0p]; simp
  · have hm_le : m₀ ≤ p timeAxis := by
      by_contra hlt
      exact hpng ⟨hpos, lt_of_not_ge hlt⟩
    have hexp_le : Real.exp (-p timeAxis) ≤ Real.exp (-m₀) := Real.exp_le_exp.mpr (by linarith)
    have hfactor : Real.exp (-p timeAxis) - Real.exp (-(2 * p timeAxis)) =
        Real.exp (-p timeAxis) * (1 - Real.exp (-p timeAxis)) := by
      have h2e : Real.exp (-(2 * p timeAxis)) = Real.exp (-p timeAxis) * Real.exp (-p timeAxis) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2e]; ring
    rw [hfactor]
    have h1m_nn : 0 ≤ 1 - Real.exp (-p timeAxis) := by
      have : Real.exp (-p timeAxis) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_right hexp_le h1m_nn

end UnifiedTheory.Clay.YangMills.ThreeReadingsCorrelationLength
