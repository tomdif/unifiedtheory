import ThreeReadingsBridge
import YM.EveryPhase.Vacuum

/-!
# End-to-End Three-Reading Transfer to Sharp PVM Mass Gap Across Every Reconstructed YM Phase

Connects `ThreeReadingsBridge.selected_phase_heat_contraction` directly to the actual
accepted October 2026 `YM` continuum construction (`YM.Spec.Final` and `YM.EveryPhase.Almanac`),
proving unconditionally under Lean 4.32.0 (standard axioms only, zero `sorry`):

1. **`three_readings_every_phase_heat_contraction`**:
   If the unselected chamber `F.α.room` satisfies the raw three-reading inequality
   `RegulatorTest l C q` for a single common `q ∈ (0, 1)`, then **every** reconstructed
   Wightman phase `i : F.α.space.X` in `L : EveryPhase.Almanac F` satisfies the one-time
   vacuum-orthogonal heat contraction on `bHeat (L.J i) 1`:
   `(inner ℂ x (bHeat (L.J i) 1 x)).re ≤ q * ‖x‖²`.
2. **`three_readings_every_phase_lowE_zero`**:
   For **every** phase `i : F.α.space.X` and **every** `ε < -Real.log q`, the actual PVM
   spectral projection on the closed low-energy band `(0, ε]` vanishes identically:
   `(L.actors i).momentum.region (lowE ε) = 0`.
3. **`three_readings_every_phase_open_gap_zero`**:
   The ENTIRE sharp open spectral gap `(0, -Real.log q)` vanishes identically on **every**
   reconstructed phase `i : F.α.space.X`:
   `(L.actors i).momentum.region (openGap (-Real.log q)) = 0`.
4. **`three_readings_every_phase_all_time_decay`**:
   For **every** phase `i : F.α.space.X`, **every** vacuum-orthogonal vector `x ⊥ Ω_i`,
   and **every** Euclidean time `t : ℝ≥0`:
   `(inner ℂ x (bHeat (L.J i) t x)).re ≤ q ^ (t : ℝ) * ‖x‖²`.

Epistemic honesty: `RegulatorTest l C q` is an explicit unproved analytic input for 4D
Yang–Mills; this file certifies the complete end-to-end operator, phase-selection, and
Wightman PVM spectral-gap implication on the actual accepted `YM.Spec.Final` construction.
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsEveryPhaseGap

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink MeasureTheory Filter Set
open UnifiedTheory.Clay.YangMills.ThreeReadingsBridge
open scoped Topology NNReal InnerProductSpace ComplexOrder

/-- Open positive-energy spectral gap `(0, m)` in energy-momentum space `E4`. -/
def openGap (m : ℝ) : Set E4 := time ⁻¹' Ioo 0 m

lemma measurable_openGap (m : ℝ) : MeasurableSet (openGap m) :=
  measurableSet_Ioo.preimage clock_cont.measurable

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-- Exact heat-contraction transfer from the unselected chamber `F.α.room` to EVERY
reconstructed Wightman phase `i : F.α.space.X` of `F : Spec.Final C o S`. -/
theorem three_readings_every_phase_heat_contraction
    {κ : Type*} {l : Filter κ} {C_reg : Future C.book timeAxis → κ → ℕ → ℝ}
    (hc : ∀ v n, Tendsto (fun j => C_reg v j n) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : RegulatorTest l C_reg q)
    (i : F.α.space.X) (x : (L.actors i).operators.H)
    (hvac : inner ℂ (L.actors i).operators.vacuum x = 0) :
    (inner ℂ x (bHeat (L.J i) 1 x)).re ≤ q * ‖x‖ ^ 2 := by
  have hbridge :=
    (selected_phase_heat_contraction F.α.unselected F.room.kernel F.phase.phase.still
      (F.phase.phase.chosen i) (L.chambers i) hc hq0 hq1 hreg).2.2 (EveryPhase.every L i)
  let U : (L.actors i).operators.H →ₗᵢ[ℂ] (L.chambers i).H :=
    ⟨(L.J i).toLinearMap, (L.links i).acts.scale⟩
  have hJx_orth : inner ℂ (L.chambers i).omega (L.J i x) = 0 := by
    rw [← (L.links i).acts.start]
    change inner ℂ (U (L.actors i).operators.vacuum) (U x) = 0
    rw [U.inner_map_map]
    exact hvac
  have hbound := hbridge (L.J i x) hJx_orth
  have hnorm : ‖L.J i x‖ = ‖x‖ := (L.links i).acts.scale x
  have hinner : inner ℂ x (bHeat (L.J i) 1 x) =
      inner ℂ (L.J i x) ((L.chambers i).flow.E 1 (L.J i x)) := by
    unfold bHeat
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rfl
  rw [hinner, ← hnorm]
  exact hbound

/-- Every nonempty low-energy spectral band `lowE ε` yields a nonzero vacuum-orthogonal
packet whose heat expectation decays no faster than `exp(-t ε) ‖x‖²`. -/
lemma low_band_heat_lower (i : F.α.space.X) (ε : ℝ)
    (h : (L.actors i).momentum.region (lowE ε) ≠ 0) :
    ∃ x : (L.actors i).operators.H, x ≠ 0 ∧
      inner ℂ (L.actors i).operators.vacuum x = 0 ∧
      ∀ t : ℝ≥0, Real.exp (-(t : ℝ) * ε) * ‖x‖ ^ 2 ≤
        (inner ℂ x (bHeat (L.J i) t x)).re := by
  let P := (L.actors i).momentum
  have hex : ∃ z, P.region (lowE ε) z ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h (ContinuousLinearMap.ext hn)
  obtain ⟨z, hz⟩ := hex
  let x := P.region (lowE ε) z
  have hzero : P.region zeroE x = 0 := by
    change P.region zeroE (P.region (lowE ε) z) = 0
    rw [← ContinuousLinearMap.comp_apply, P.joins zeroE_m (measurable_low ε)]
    have he : zeroE ∩ lowE ε = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hzp, hp⟩
      change p timeAxis = 0 at hzp
      change 0 < p timeAxis ∧ p timeAxis ≤ ε at hp
      linarith [hp.1]
    rw [he, P.none, _root_.zero_apply]
  have ho : inner ℂ (L.actors i).operators.vacuum x = 0 := by
    have he := EveryPhase.all_plant L i x
    change P.region zeroE x = _ at he
    rw [hzero] at he
    have hv := congrArg norm he
    simp only [norm_zero, norm_smul, (L.cores i).total.norm, mul_one] at hv
    exact norm_eq_zero.mp hv.symm
  have hsupp : ∀ᵐ p ∂P.diagonal x, 0 < time p ∧ time p ≤ ε := by
    apply (ae_iff).mpr
    apply (P.null_pair (measurable_low ε).compl _).mpr
    change P.region (lowE ε)ᶜ (P.region (lowE ε) z) = 0
    rw [← ContinuousLinearMap.comp_apply, P.joins (measurable_low ε).compl (measurable_low ε),
      compl_inter_self, P.none, _root_.zero_apply]
  refine ⟨x, hz, ho, fun t => ?_⟩
  let μ := P.diagonal x
  have hi := boltz_int μ ((cave (L.cores i) x).mono fun p hp => ((cone_self _).mp hp).1) t
  have hlo := integral_mono_ae (integrable_const (Real.exp (-(t : ℝ) * ε))) hi
    (hsupp.mono fun p hp => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hp.2 (neg_nonpos.mpr t.property)))
  have hm : μ.real univ = ‖x‖ ^ 2 := by
    rw [P.same MeasurableSet.univ, P.all]
    rfl
  rw [bHeat_pair (L.links i) (L.cores i), Complex.ofReal_re]
  simp only [integral_const, smul_eq_mul, hm] at hlo
  simpa only [mul_comm] using hlo

/-- **Sharp Closed-Band PVM Mass Gap Across Every Phase**:
From the unselected `RegulatorTest l C_reg q` (`0 < q < 1`), for EVERY phase
`i : F.α.space.X` and EVERY `ε < -Real.log q`, the reconstructed PVM projection on
`lowE ε = {p | 0 < p₀ ≤ ε}` vanishes identically. -/
theorem three_readings_every_phase_lowE_zero
    {κ : Type*} {l : Filter κ} {C_reg : Future C.book timeAxis → κ → ℕ → ℝ}
    (hc : ∀ v n, Tendsto (fun j => C_reg v j n) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : RegulatorTest l C_reg q)
    (i : F.α.space.X) (ε : ℝ) (hε : ε < -Real.log q) :
    (L.actors i).momentum.region (lowE ε) = 0 := by
  by_contra hn
  obtain ⟨x, hx, ho, hlow⟩ := low_band_heat_lower F L i ε hn
  have hup := three_readings_every_phase_heat_contraction F L hc hq0 hq1 hreg i x ho
  have hl1 := hlow 1
  simp only [NNReal.coe_one, neg_mul, one_mul] at hl1
  have hqlt : q < Real.exp (-ε) := by
    rw [← Real.exp_log hq0]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hnpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  nlinarith

/-- **Sharp Open-Interval PVM Mass Gap `m = -log q > 0` Across Every Phase**:
The entire open spectral gap `{p : E4 | 0 < p₀ < -Real.log q}` has zero PVM projection
on EVERY reconstructed Wightman phase `i : F.α.space.X` of `F : Spec.Final C o S`. -/
theorem three_readings_every_phase_open_gap_zero
    {κ : Type*} {l : Filter κ} {C_reg : Future C.book timeAxis → κ → ℕ → ℝ}
    (hc : ∀ v n, Tendsto (fun j => C_reg v j n) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : RegulatorTest l C_reg q)
    (i : F.α.space.X) :
    0 < -Real.log q ∧
    (L.actors i).momentum.region (openGap (-Real.log q)) = 0 := by
  have hmpos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  refine ⟨hmpos, ContinuousLinearMap.ext fun x => ?_⟩
  let P := (L.actors i).momentum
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
    rw [three_readings_every_phase_lowE_zero F L hc hq0 hq1 hreg i _ hlt, _root_.zero_apply]
  exact measure_mono_null hcov (measure_iUnion_null hzero_n)

/-- **All-Time Exponential Heat Decay Across Every Phase**:
From the unselected `RegulatorTest l C_reg q` (`0 < q < 1`), EVERY reconstructed Wightman
phase `i : F.α.space.X`, EVERY vacuum-orthogonal vector `x ⊥ Ω_i`, and EVERY Euclidean
time `t : ℝ≥0` satisfies the sharp exponential decay
`(inner ℂ x (bHeat (L.J i) t x)).re ≤ q ^ (t : ℝ) * ‖x‖²`. -/
theorem three_readings_every_phase_all_time_decay
    {κ : Type*} {l : Filter κ} {C_reg : Future C.book timeAxis → κ → ℕ → ℝ}
    (hc : ∀ v n, Tendsto (fun j => C_reg v j n) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : RegulatorTest l C_reg q)
    (i : F.α.space.X) (x : (L.actors i).operators.H)
    (hvac : inner ℂ (L.actors i).operators.vacuum x = 0)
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
  have hgap := (three_readings_every_phase_open_gap_zero F L hc hq0 hq1 hreg i).2
  have hg : ∀ᵐ p ∂μ, p ∉ openGap (-Real.log q) := by
    apply (ae_iff).mpr
    simp only [not_not]
    exact (P.null_pair (measurable_openGap _) x).mpr (by rw [hgap, _root_.zero_apply])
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

end UnifiedTheory.Clay.YangMills.ThreeReadingsEveryPhaseGap
