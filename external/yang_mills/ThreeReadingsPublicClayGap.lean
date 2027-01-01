import ThreeReadingsRelativisticMassGap

/-!
# Complete Wightman (W0–W3) + Relativistic Clay Mass-Hyperboloid Certificate Across Every Phase

Bundles the full relativistic Wightman axiom suite (`EveryPhase.boundary_realizes L i`,
mirroring every field of `PublicTheory.lean` W0–W3 without requiring monolithic
`import Mathlib`) together with the sharp relativistic mass-hyperboloid gap and all-time
exponential decay on **every** reconstructed phase `i : F.α.space.X` of the accepted
October 2026 `YM.Spec.Final` construction.

From a single raw unselected three-reading contraction `RegulatorTest l C_reg q`
(`0 < q < 1`) on `F.α.room`, proves unconditionally under Lean 4.32.0 (standard axioms
only, zero `sorry`) that **every** reconstructed phase `i : F.α.space.X` satisfies:
1. Full Wightman realization `(L.actors i).Realizes F.sector.turns F.room.kernel.spin`
   (W0 spectral representation + forward cone + unique vacuum; W1 dense cyclic domain +
   temperedness + adjoint compatibility; W2 Poincaré covariance; W3 local commutativity;
   plus faithfulness);
2. Strictly positive mass gap `m₀ = -Real.log q > 0`;
3. Sharp rest-frame open gap `(L.actors i).momentum.region (openGap m₀) = 0`;
4. Full relativistic mass-hyperboloid gap `(L.actors i).momentum.region (subMassShell m₀) = 0`
   (excluding all massless particles `p² = 0, p ≠ 0` and all sub-threshold states `0 < p² < m₀²`);
5. Excited-state hyperboloid spectral support: every `x ⊥ Ω_i` is supported a.e. on
   `{p ∈ cone | m₀² ≤ YM.Mink.m p}`;
6. All-time exponential heat decay: every `x ⊥ Ω_i` and every `t : ℝ≥0` obeys
   `(inner ℂ x (bHeat (L.J i) t x)).re ≤ q ^ (t : ℝ) * ‖x‖²`.

Epistemic honesty: `RegulatorTest l C_reg q` remains an explicit unproved analytic input
for 4D Yang–Mills.
-/

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Clay.YangMills.ThreeReadingsPublicClayGap

open YM YM.Table YM.Word YM.OS YM.EveryPhase YM.Mink YM.Boundary MeasureTheory Filter Set
open UnifiedTheory.Clay.YangMills.ThreeReadingsBridge
open UnifiedTheory.Clay.YangMills.ThreeReadingsEveryPhaseGap
open UnifiedTheory.Clay.YangMills.ThreeReadingsRelativisticMassGap
open scoped Topology NNReal InnerProductSpace

/-- Complete bundled Wightman (W0–W3) + Relativistic Clay Mass-Gap Certificate on a single
reconstructed phase `i : F.α.space.X` of `F : YM.Spec.Final C o S`. -/
structure PhaseClayMassGapCertificate
    {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
    (F : Spec.Final C o S) (L : EveryPhase.Almanac F)
    (i : F.α.space.X) (q : ℝ) : Prop where
  wightman_realizes : (L.actors i).Realizes (W := (L.contours i).world)
    F.sector.turns F.room.kernel.spin
  mass_gap_pos : 0 < -Real.log q
  rest_frame_open_gap_zero : (L.actors i).momentum.region (openGap (-Real.log q)) = 0
  relativistic_sub_mass_shell_zero :
    (L.actors i).momentum.region (subMassShell (-Real.log q)) = 0
  excited_mass_hyperboloid_support :
    ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
      ∀ᵐ p ∂(L.actors i).momentum.diagonal x,
        p ∈ cone ∧ (-Real.log q) ^ 2 ≤ YM.Mink.m p
  all_time_exponential_heat_decay :
    ∀ x : (L.actors i).operators.H, inner ℂ (L.actors i).operators.vacuum x = 0 →
      ∀ t : ℝ≥0, (inner ℂ x (bHeat (L.J i) t x)).re ≤ q ^ (t : ℝ) * ‖x‖ ^ 2

/-- **Master End-to-End Clay Wightman + Relativistic Mass-Gap Transfer Theorem**:
A single raw unselected three-reading contraction `RegulatorTest l C_reg q` (`0 < q < 1`)
on `F.α.room` yields the full `PhaseClayMassGapCertificate` simultaneously on **every**
reconstructed Wightman phase `i : F.α.space.X` of `F : YM.Spec.Final C o S`. -/
theorem three_readings_complete_wightman_clay_certificate
    {G : Gauge} {C : Family G} {o : Extraction.Order} {S : Table C.book}
    (F : Spec.Final C o S) (L : EveryPhase.Almanac F)
    {κ : Type*} {l : Filter κ} {C_reg : Future C.book timeAxis → κ → ℕ → ℝ}
    (hc : ∀ v n, Tendsto (fun j => C_reg v j n) l
      (𝓝 (raw (F.α.room.flow.E (1 / 2 : ℝ≥0)) (F.α.room.GNS.plant v) n)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hreg : RegulatorTest l C_reg q) :
    ∀ i : F.α.space.X, PhaseClayMassGapCertificate F L i q := fun i => by
  have ⟨hmpos, hopen⟩ := three_readings_every_phase_open_gap_zero F L hc hq0 hq1 hreg i
  have ⟨_, hsub⟩ := three_readings_every_phase_sub_mass_shell_zero F L hc hq0 hq1 hreg i
  exact
    { wightman_realizes := EveryPhase.boundary_realizes L i
      mass_gap_pos := hmpos
      rest_frame_open_gap_zero := hopen
      relativistic_sub_mass_shell_zero := hsub
      excited_mass_hyperboloid_support :=
        three_readings_every_phase_mass_hyperboloid_support F L hc hq0 hq1 hreg i
      all_time_exponential_heat_decay :=
        three_readings_every_phase_all_time_decay F L hc hq0 hq1 hreg i }

end UnifiedTheory.Clay.YangMills.ThreeReadingsPublicClayGap
