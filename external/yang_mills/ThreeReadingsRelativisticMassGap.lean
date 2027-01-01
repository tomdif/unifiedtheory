import ThreeReadingsEveryPhaseGap
import YM.Mink.Boost
import YM.Fields.Spectrum

/-!
# Relativistic Lorentz-Invariant Mass-Hyperboloid Gap Across Every Accepted YM Wightman Phase

Upgrades `ThreeReadingsEveryPhaseGap.three_readings_every_phase_open_gap_zero` (which clears
the rest-frame energy strip `0 < p₀ < -log q`) using exact Poincaré/Lorentz covariance of
each reconstructed Wightman phase `(L.actors i)` (`YM.Fields.Spectrum`, `YM.Mink.Boost`)
to prove the **full relativistic Clay-style mass-hyperboloid gap** on **every** phase
`i : F.α.space.X` of `F : YM.Spec.Final C o S`:

1. **`exists_boost_into_openGap`**:
   Every nonzero forward-lightcone 4-momentum `p ∈ cone` (`p ≠ 0`) with invariant mass
   squared `YM.Mink.m p < m₀²` (`m₀ > 0`) — including BOTH **all massless momenta**
   (`m p = 0, p ≠ 0`) AND **all sub-threshold timelike momenta** (`0 < m p < m₀²`) —
   is carried by an explicit proper orthochronous Lorentz boost `r : Lorentz` strictly
   into `openGap m₀ = {q : E4 | 0 < q timeAxis < m₀}`.
2. **`momentum_lorentz_push`**:
   For every reconstructed phase `i`, Lorentz transformations push the PVM spectral
   measure covariantly:
   `(L.actors i).momentum.diagonal ((L.actors i).action.V (Poincare.motion r) x) =
     ((L.actors i).momentum.diagonal x).map (Lorentz.act (Lorentz.dual r))`.
3. **`three_readings_every_phase_sub_mass_shell_zero`**:
   From the unselected raw three-reading inequality `RegulatorTest l C_reg q` (`0 < q < 1`),
   for **every** reconstructed Wightman phase `i : F.α.space.X`:
   `(L.actors i).momentum.region (subMassShell (-Real.log q)) = 0`,
   ruling out all massless excitations (`p² = 0, p ≠ 0`) and all sub-threshold states
   (`0 < p² < (-log q)²`).
4. **`three_readings_every_phase_mass_hyperboloid_support`**:
   For **every** phase `i : F.α.space.X` and **every** vacuum-orthogonal excited state
   `x ⊥ Ω_i`, the spectral measure `(L.actors i).momentum.diagonal x` is supported
   a.e. strictly on the relativistic mass hyperboloid:
   `∀ᵐ p ∂(L.actors i).momentum.diagonal x, p ∈ cone ∧ (-Real.log q) ^ 2 ≤ YM.Mink.m p`.

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
`RegulatorTest l C_reg q` remains an explicit unproved analytic input for 4D Yang–Mills.
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsRelativisticMassGap

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink YM.Boundary MeasureTheory Measure Filter Set
open UnifiedTheory.Clay.YangMills.ThreeReadingsBridge
open UnifiedTheory.Clay.YangMills.ThreeReadingsEveryPhaseGap
open scoped Topology NNReal InnerProductSpace ComplexOrder

/-- The sub-threshold forward lightcone excluding the vacuum `0`:
all nonzero momenta in the forward lightcone with Minkowski invariant mass squared
`m p = (time p)² - ‖spatial p‖² < m₀²` (both massless `m p = 0` and timelike `0 < m p < m₀²`). -/
def subMassShell (m₀ : ℝ) : Set E4 :=
  {p : E4 | p ∈ cone ∧ p ≠ 0 ∧ YM.Mink.m p < m₀ ^ 2}

lemma measurable_subMassShell (m₀ : ℝ) : MeasurableSet (subMassShell m₀) := by
  have hc : MeasurableSet cone := closed_cone.measurableSet
  have hne : MeasurableSet ({(0 : E4)}ᶜ : Set E4) := (isClosed_singleton).isOpen_compl.measurableSet
  have hm : Continuous (fun p : E4 => YM.Mink.m p) := by
    unfold YM.Mink.m
    fun_prop
  have hlt : MeasurableSet {p : E4 | YM.Mink.m p < m₀ ^ 2} :=
    (isOpen_lt hm continuous_const).measurableSet
  exact hc.inter (hne.inter hlt)

lemma isOpen_openGap (m₀ : ℝ) : IsOpen (openGap m₀) :=
  isOpen_Ioo.preimage clock_cont

/-- Every nonzero forward-lightcone momentum `p` with `m p < m₀²` (`m₀ > 0`) can be
Lorentz-boosted strictly into the rest-frame energy strip `openGap m₀ = {q | 0 < q₀ < m₀}`. -/
theorem exists_boost_into_openGap {m₀ : ℝ} (hm₀ : 0 < m₀) {p : E4}
    (hp : p ∈ subMassShell m₀) :
    ∃ r : Lorentz, Lorentz.act (Lorentz.dual r) p ∈ openGap m₀ := by
  rcases hp with ⟨hcone, hpne, hmlt⟩
  have hcone_s := (cone_self p).mp hcone
  have ht_nonneg : 0 ≤ time p := hcone_s.1
  have hsp_le : ‖spatial p‖ ≤ time p := hcone
  have ht_pos : 0 < time p := by
    rcases ht_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      have hsp0 : spatial p = 0 := norm_eq_zero.mp (le_antisymm (hsp_le.trans_eq h0.symm) (norm_nonneg _))
      apply hpne
      exact ext_by (by simp [hsp0]) (by simp [← h0])
    · exact hpos
  by_cases hsp0 : spatial p = 0
  · refine ⟨1, ?_⟩
    have hdual1 : Lorentz.dual 1 = 1 := by
      ext x
      simp [Lorentz.dual, Lorentz.act]
    rw [hdual1, Lorentz.act_one]
    have hmp : YM.Mink.m p = (time p) ^ 2 := by
      unfold YM.Mink.m
      simp [hsp0]
    have htlt : time p < m₀ := by
      rw [hmp] at hmlt
      nlinarith
    exact ⟨ht_pos, htlt⟩
  · have hsp_pos : 0 < ‖spatial p‖ := norm_pos_iff.mpr hsp0
    let e : Ray := ⟨‖spatial p‖⁻¹ • spatial p, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsp_pos),
        inv_mul_cancel₀ hsp_pos.ne']⟩
    have halong : e.along p = ‖spatial p‖ := by
      unfold Ray.along
      dsimp only [e]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div]
      field_simp [hsp_pos.ne']
    -- For any rapidity `t`, choosing `r := (e.boost (-t)).dual` gives `r.dual = e.boost (-t)`.
    have hdual_dual : ∀ g : Lorentz, Lorentz.dual (Lorentz.dual g) = g := by
      intro g
      ext x
      simp [Lorentz.dual, Lorentz.act, Lorentz.reversing]
    have hboost_mem : ∀ t : ℝ,
        Real.cosh t * time p - Real.sinh t * ‖spatial p‖ < m₀ →
        ∃ r : Lorentz, Lorentz.act (Lorentz.dual r) p ∈ openGap m₀ := by
      intro t hlt
      refine ⟨Lorentz.dual (e.boost (-t)), ?_⟩
      rw [hdual_dual]
      have hact_eq : Lorentz.act (e.boost (-t)) p = e.shift (-t) p := rfl
      rw [hact_eq]
      have htime : time (e.shift (-t) p) = Real.cosh t * time p - Real.sinh t * ‖spatial p‖ := by
        rw [e.newClock (-t) p, Real.cosh_neg, Real.sinh_neg, halong]
        ring
      have hcone' : e.shift (-t) p ∈ cone := (Lorentz.keepsCone (e.boost (-t)) p).mpr hcone
      have hne' : e.shift (-t) p ≠ 0 := by
        intro hz
        have hback := Lorentz.starts (e.boost (-t)) p
        rw [show (e.boost (-t)).act p = e.shift (-t) p from rfl, hz, map_zero] at hback
        exact hpne hback.symm
      have ht'_pos : 0 < time (e.shift (-t) p) := by
        rcases ((cone_self _).mp hcone').1.eq_or_lt with h0 | hpos
        · exfalso
          have hs0 : spatial (e.shift (-t) p) = 0 :=
            norm_eq_zero.mp (le_antisymm (hcone'.trans_eq h0.symm) (norm_nonneg _))
          exact hne' (ext_by (by simp [hs0]) (by simp [← h0]))
        · exact hpos
      exact ⟨ht'_pos, htime ▸ hlt⟩
    rcases hsp_le.eq_or_lt with hnull | htimelike
    · -- Massless / null momentum: `time p = ‖spatial p‖ > 0`
      let t := Real.log (time p / m₀) + 1
      apply hboost_mem t
      have hcomb : Real.cosh t * time p - Real.sinh t * ‖spatial p‖ = Real.exp (-t) * time p := by
        rw [hnull, Real.cosh_eq, Real.sinh_eq]
        ring
      rw [hcomb]
      have hexp : Real.exp (-t) = Real.exp (-1) * (m₀ / time p) := by
        dsimp only [t]
        rw [show -(Real.log (time p / m₀) + 1) = -1 + -Real.log (time p / m₀) by ring,
          Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (div_pos ht_pos hm₀), inv_div]
      rw [hexp, mul_assoc, div_mul_cancel₀ _ ht_pos.ne']
      have he1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith
    · -- Timelike sub-threshold momentum: `‖spatial p‖ < time p` and `m p < m₀²`
      have hdiff_pos : 0 < time p - ‖spatial p‖ := sub_pos.mpr htimelike
      have hsum_pos : 0 < time p + ‖spatial p‖ := add_pos ht_pos hsp_pos
      have hmp_pos : 0 < YM.Mink.m p := by
        unfold YM.Mink.m
        nlinarith
      let ratio := (time p + ‖spatial p‖) / (time p - ‖spatial p‖)
      have hrat_pos : 0 < ratio := div_pos hsum_pos hdiff_pos
      let t := (1 / 2 : ℝ) * Real.log ratio
      apply hboost_mem t
      have het : Real.exp t = Real.sqrt ratio := by
        dsimp only [t]
        rw [mul_comm, Real.exp_mul, Real.exp_log hrat_pos, ← Real.sqrt_eq_rpow]
      have hemt : Real.exp (-t) = 1 / Real.sqrt ratio := by
        rw [Real.exp_neg, het, one_div]
      have hcomb : Real.cosh t * time p - Real.sinh t * ‖spatial p‖ =
          (1 / 2 : ℝ) * (Real.exp t * (time p - ‖spatial p‖) +
            Real.exp (-t) * (time p + ‖spatial p‖)) := by
        rw [Real.cosh_eq, Real.sinh_eq]
        ring
      rw [hcomb, het, hemt]
      have hsq_pos : 0 < Real.sqrt ratio := Real.sqrt_pos.mpr hrat_pos
      have hsq_sq : Real.sqrt ratio ^ 2 = ratio := Real.sq_sqrt hrat_pos.le
      have hval_sq :
          ((1 / 2 : ℝ) * (Real.sqrt ratio * (time p - ‖spatial p‖) +
            1 / Real.sqrt ratio * (time p + ‖spatial p‖))) ^ 2 = YM.Mink.m p := by
        have hne : Real.sqrt ratio ≠ 0 := hsq_pos.ne'
        have hdne : time p - ‖spatial p‖ ≠ 0 := hdiff_pos.ne'
        have hrew : (Real.sqrt ratio * (time p - ‖spatial p‖) +
            1 / Real.sqrt ratio * (time p + ‖spatial p‖)) ^ 2 =
            (Real.sqrt ratio ^ 2 * (time p - ‖spatial p‖) ^ 2 +
             2 * (time p - ‖spatial p‖) * (time p + ‖spatial p‖) +
             (time p + ‖spatial p‖) ^ 2 / Real.sqrt ratio ^ 2) := by
          field_simp
          ring
        calc
          ((1 / 2 : ℝ) * (Real.sqrt ratio * (time p - ‖spatial p‖) +
              1 / Real.sqrt ratio * (time p + ‖spatial p‖))) ^ 2
            = (1 / 4 : ℝ) * (Real.sqrt ratio * (time p - ‖spatial p‖) +
                1 / Real.sqrt ratio * (time p + ‖spatial p‖)) ^ 2 := by ring
          _ = (1 / 4 : ℝ) * (ratio * (time p - ‖spatial p‖) ^ 2 +
                2 * (time p - ‖spatial p‖) * (time p + ‖spatial p‖) +
                (time p + ‖spatial p‖) ^ 2 / ratio) := by rw [hrew, hsq_sq]
          _ = YM.Mink.m p := by
                dsimp only [ratio]
                unfold YM.Mink.m
                have hsne : time p + ‖spatial p‖ ≠ 0 := hsum_pos.ne'
                field_simp
                ring
      have hval_nonneg :
          0 ≤ (1 / 2 : ℝ) * (Real.sqrt ratio * (time p - ‖spatial p‖) +
            1 / Real.sqrt ratio * (time p + ‖spatial p‖)) := by positivity
      nlinarith

variable {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
variable (F : Spec.Final C o S) (L : EveryPhase.Almanac F)

/-- Exact Lorentz covariance of the reconstructed PVM spectral measure on every phase `i`. -/
theorem momentum_lorentz_push (i : F.α.space.X) (r : Lorentz)
    (x : (L.actors i).operators.H) :
    (L.actors i).momentum.diagonal ((L.actors i).action.V (Poincare.motion r) x) =
      ((L.actors i).momentum.diagonal x).map (Lorentz.act (Lorentz.dual r)) := by
  let A := (L.actors i).action
  let P := (L.actors i).momentum
  have hspec : A.orbit.Spectrum P := (EveryPhase.boundary_realizes L i).spectral
  have he (p : E4) :
      Poincare.translation (r.act p) * Poincare.motion r =
        Poincare.motion r * Poincare.translation p := by
    apply Poincare.by_placement; intro b; simp
  haveI : IsFiniteMeasure (P.diagonal x) := P.finite x
  haveI : IsFiniteMeasure (P.diagonal (A.V (Poincare.motion r) x)) := P.finite _
  haveI : IsFiniteMeasure ((P.diagonal x).map (Lorentz.act (Lorentz.dual r))) := by infer_instance
  apply Measure.ext_of_charFun; ext1 b
  obtain ⟨p, rfl⟩ := r.sends.surjective b
  have hx : charFun (P.diagonal (A.V (Poincare.motion r) x)) (r.act p) =
      charFun (P.diagonal x) p := by
    rw [hspec, hspec]
    change inner ℂ _ (A.V (Poincare.translation (r.act p)) (A.V (Poincare.motion r) x)) =
      inner ℂ _ (A.V (Poincare.translation p) x)
    rw [← ContinuousLinearMap.comp_apply, ← A.mult, he p, A.mult]
    exact A.flavor ..
  rw [Lorentz.sent, hx, charFun_apply, charFun_apply, integral_map _ _]; rotate_left
  · exact (ContinuousLinearMap.continuous _).measurable.aemeasurable
  · exact (show Continuous (fun y : E4 => Complex.exp ((↑(inner ℝ y (r.act p)) : ℂ) * Complex.I))
      from by fun_prop).aestronglyMeasurable
  congr! 3
  simpa using (Lorentz.dual_sent (Lorentz.dual r) p _).symm

/-- **Relativistic Mass-Hyperboloid Gap Theorem Across Every Reconstructed Phase**:
From the unselected raw three-reading contraction `RegulatorTest l C_reg q` (`0 < q < 1`),
for EVERY reconstructed Wightman phase `i : F.α.space.X` of `F : Spec.Final C o S`:
1. `0 < -Real.log q`;
2. `(L.actors i).momentum.region (subMassShell (-Real.log q)) = 0`
   (ruling out ALL massless excitations `p² = 0, p ≠ 0` and ALL sub-threshold excitations
   `0 < p² < (-log q)²`). -/
theorem three_readings_every_phase_sub_mass_shell_zero
    {κ : Type*} {l : Filter κ} {C_reg : Future C.book timeAxis → κ → ℕ → ℝ}
    (hc : ∀ v n, Tendsto (fun j => C_reg v j n) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : RegulatorTest l C_reg q)
    (i : F.α.space.X) :
    0 < -Real.log q ∧
    (L.actors i).momentum.region (subMassShell (-Real.log q)) = 0 := by
  have ⟨hmpos, hopen⟩ := three_readings_every_phase_open_gap_zero F L hc hq0 hq1 hreg i
  refine ⟨hmpos, ContinuousLinearMap.ext fun x => ?_⟩
  let P := (L.actors i).momentum
  let μ := P.diagonal x
  apply (P.null_pair (measurable_subMassShell (-Real.log q)) x).mp
  -- Show `subMassShell (-Real.log q) ⊆ μ.supportᶜ` using Lorentz covariance of `μ`.
  have hsub : subMassShell (-Real.log q) ⊆ μ.supportᶜ := by
    intro p hp hsupp
    obtain ⟨r, hr⟩ := exists_boost_into_openGap hmpos hp
    let y := (L.actors i).action.V (Poincare.motion r) x
    have hy0 : P.diagonal y (openGap (-Real.log q)) = 0 := by
      apply (P.null_pair (measurable_openGap (-Real.log q)) y).mpr
      rw [hopen, _root_.zero_apply]
    have hmap := momentum_lorentz_push F L i r x
    have hpre0 : μ (Lorentz.act (Lorentz.dual r) ⁻¹' openGap (-Real.log q)) = 0 := by
      have h1 : (μ.map (Lorentz.act (Lorentz.dual r))) (openGap (-Real.log q)) = 0 := by
        rw [← hmap]; exact hy0
      rwa [Measure.map_apply (ContinuousLinearMap.continuous _).measurable
        (measurable_openGap (-Real.log q))] at h1
    have hopen_pre : IsOpen (Lorentz.act (Lorentz.dual r) ⁻¹' openGap (-Real.log q)) :=
      (isOpen_openGap (-Real.log q)).preimage (ContinuousLinearMap.continuous _)
    have hpos_pre : 0 < μ (Lorentz.act (Lorentz.dual r) ⁻¹' openGap (-Real.log q)) :=
      ((Measure.mem_support_iff_forall _).1 hsupp) _ (hopen_pre.mem_nhds hr)
    exact hpos_pre.ne' hpre0
  exact measure_mono_null hsub measure_compl_support

/-- **Clay Relativistic Spectral Support on the Mass Hyperboloid `p² ≥ (-log q)²`**:
For EVERY reconstructed Wightman phase `i : F.α.space.X` and EVERY vacuum-orthogonal
excited state `x ⊥ Ω_i`, the diagonal spectral measure `(L.actors i).momentum.diagonal x`
is concentrated a.e. on the relativistic mass hyperboloid `{p ∈ cone | (-log q)² ≤ m p}`. -/
theorem three_readings_every_phase_mass_hyperboloid_support
    {κ : Type*} {l : Filter κ} {C_reg : Future C.book timeAxis → κ → ℕ → ℝ}
    (hc : ∀ v n, Tendsto (fun j => C_reg v j n) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : RegulatorTest l C_reg q)
    (i : F.α.space.X) (x : (L.actors i).operators.H)
    (hvac : inner ℂ (L.actors i).operators.vacuum x = 0) :
    ∀ᵐ p ∂(L.actors i).momentum.diagonal x,
      p ∈ cone ∧ (-Real.log q) ^ 2 ≤ YM.Mink.m p := by
  let P := (L.actors i).momentum
  let μ := P.diagonal x
  have hzero : P.region zeroE x = 0 := by
    rw [EveryPhase.all_plant L i x, hvac, zero_smul]
  have hz : ∀ᵐ p ∂μ, p ∉ zeroE := by
    apply (ae_iff).mpr
    simp only [not_not]
    exact (P.null_pair zeroE_m x).mpr hzero
  have hsub := (three_readings_every_phase_sub_mass_shell_zero F L hc hq0 hq1 hreg i).2
  have hs : ∀ᵐ p ∂μ, p ∉ subMassShell (-Real.log q) := by
    apply (ae_iff).mpr
    simp only [not_not]
    exact (P.null_pair (measurable_subMassShell (-Real.log q)) x).mpr
      (by rw [hsub, _root_.zero_apply])
  filter_upwards [cave (L.cores i) x, hz, hs] with p hcone hzp hsp
  refine ⟨hcone, le_of_not_gt fun hlt => hsp ⟨hcone, ?_, hlt⟩⟩
  intro hp0
  apply hzp
  change p timeAxis = 0
  simp [hp0]

end UnifiedTheory.Clay.YangMills.ThreeReadingsRelativisticMassGap
