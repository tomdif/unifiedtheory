import WilsonSignal
import YM.EveryPhase.Vacuum

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Extraction YM.Boundary MeasureTheory
open WilsonThreeReadings

variable {G : YM.Gauge} {C : Family G} {f : Extraction.Order} {S : YM.Table C.book}

/-- The stronger unselected comparison suffices at every character. -/
theorem every_actor (F : Spec.Final C f S) (L : EveryPhase.Almanac F)
    (i : F.α.space.X) {a : ℝ} (ha : 0 < a) (ht : Compare C f a) :
    Gapped (L.actors i) a :=
  gapped_field (L.chambers i) (L.actors i) (L.J i) (L.links i).acts
    (L.cores i).spectral (EveryPhase.boundary_zero_energy L i) ha
    (ordered_spectrum C f F.α.room F.α.unselected F.α.space i (L.chambers i)
      F.room.ordered F.room.kernel.smooth F.room.kernel.translations
      (F.phase.phase.chosen i) ha ht)

/-- Same calibration, phase and original physical field system. -/
theorem designated_gap (F : Spec.Final C f S)
    {a : ℝ} (ha : 0 < a) (ht : Compare C f a) :
    Gapped F.action a := by
  obtain ⟨L⟩ := EveryPhase.almanac F
  have h := every_actor F L F.α.atPoint ha ht
  rw [L.baseR] at h
  exact h

theorem five_partition_gap (F : Spec.Final C f S)
    {a : ℝ} (ha : 0 < a) (ht : WilsonClock.FiveTest C f a) :
    Gapped F.action a :=
  designated_gap F ha (WilsonClock.comparison_of_five C f ha ht)

theorem initial_five_gap (F : Spec.Final C f S)
    {a : ℝ} (ha : 0 < a) (ht : InitialFive C f a) :
    Gapped F.action a :=
  designated_gap F ha (initial_comparison C f F ha ht)

/-- The one-phase test can change which character is selected. The
family, extraction, unselected table and field algebra are preserved. -/
theorem one_phase_gap (F : Spec.Final C f S)
    {a : ℝ} (ha : 0 < a) (ht : OnePhase F a) :
    ∃ F' : Spec.Final C f S, F'.sector = F.sector ∧ Gapped F'.action a := by
  obtain ⟨L⟩ := EveryPhase.almanac F
  obtain ⟨i,h⟩ := (final_one_iff F L.chambers ha).mp ht
  exact ⟨reselect F i (L.chambers i) (L.spreads i) (L.contours i) (L.actors i)
    (L.pantries i).counter (EveryPhase.every L i) (L.cards i).fromPhase
      (EveryPhase.boundary_realizes L i), rfl,
    gapped_field (L.chambers i) (L.actors i) (L.J i) (L.links i).acts
      (L.cores i).spectral (EveryPhase.boundary_zero_energy L i)
      ha (energy_gap (L.chambers i) ha h)⟩

/-- Positive-energy support is a separate conclusion. It follows if one
unselected word has strictly positive heat loss. A support point need
not be a discrete eigenvalue. -/
def Excited (X : Wightman S) (a : ℝ) : Prop :=
  ∃ x : X.operators.H, ∃ p ∈ (X.momentum.diagonal x).support,
    a ≤ p timeAxis ∧ a^2 ≤ Mink.m p

theorem excited_phase (F : Spec.Final C f S)
    {a : ℝ} (ha : 0 < a) (ht : Compare C f a)
    (w : Future C.book timeAxis) (hd : 0 < loss (step F.α.room) (F.α.room.GNS.plant w)) :
    ∃ F' : Spec.Final C f S, F'.sector = F.sector ∧ Gapped F'.action a ∧ Excited F'.action a := by
  obtain ⟨L⟩ := EveryPhase.almanac F
  obtain ⟨i,hi⟩ := some_drop F L.chambers w hd
  obtain ⟨x,hx⟩ := EveryPhase.reaches L i ((L.chambers i).GNS.plant w)
  have hg := ordered_spectrum C f F.α.room F.α.unselected F.α.space i (L.chambers i)
    F.room.ordered F.room.kernel.smooth F.room.kernel.translations
    (F.phase.phase.chosen i) ha ht
  exact ⟨reselect F i (L.chambers i) (L.spreads i) (L.contours i) (L.actors i)
    (L.pantries i).counter (EveryPhase.every L i) (L.cards i).fromPhase
      (EveryPhase.boundary_realizes L i), rfl, every_actor F L i ha ht, x,
    excitation (L.chambers i) (L.actors i) (L.J i) (L.links i).acts (L.cores i).spectral
      ha hg x (by rw [hx]; exact hi)⟩

/-- Existence in the precise upstream interface, with the analytic input
exhibited separately. No proof of this input is claimed. -/
def GapStatement : Prop :=
  ∀ G : YM.Gauge, G.Simple → ∃ (C : Family G) (f : Extraction.Order)
    (S : YM.Table C.book) (F : Spec.Final C f S) (a : ℝ), 0 < a ∧ Gapped F.action a

theorem reduction
    (h : ∀ G : YM.Gauge, G.Simple → ∃ (C : Family G) (f : Extraction.Order)
      (S : YM.Table C.book) (F : Spec.Final C f S) (a : ℝ), 0 < a ∧ OnePhase F a) :
    GapStatement := by
  intro G hg
  obtain ⟨C,f,S,F,a,ha,ht⟩ := h G hg
  obtain ⟨F',-,hh⟩ := one_phase_gap F ha ht
  exact ⟨C,f,S,F',a,ha,hh⟩

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
