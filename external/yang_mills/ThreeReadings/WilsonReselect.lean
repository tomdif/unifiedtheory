import WilsonFive
import YM.OS.Dynamics

/-!
Changing the selected point while preserving the calibration, extraction,
unselected table, algebra, and all phase data away from the chosen point.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Extraction YM.Boundary MeasureTheory
open WilsonThreeReadings
variable {G : YM.Gauge} {C : Family G} {f : Extraction.Order} {S : YM.Table C.book}

theorem some_chamber (F : Spec.Final C f S) {a : ℝ} (ha : 0 < a) (ht : OnePhase F a) :
    ∃ i, ∃ Y : Chamber (F.α.ensemble i) timeAxis,
      Y.flow.ℚmeasure.region {p : E4 | 0 < p timeAxis ∧ p timeAxis < a} = 0 := by
  let Y := fun i => Classical.choice (OS.realization (F.phase.phase.states i) timeAxis)
  obtain ⟨i,h⟩ := (final_one_iff F Y ha).mp ht
  exact ⟨i,Y i,energy_gap (Y i) ha h⟩

def reselect (F : Spec.Final C f S) (i : F.α.space.X)
    (Y : Chamber (F.α.ensemble i) timeAxis) (A : Spread Y)
    (B : Contour S) (X : Wightman S)
    (hA : A.Laws F.sector.derivatives) (hY : Y.UniqueHeat)
    (hB : B.From (F.α.ensemble i))
    (hX : X.Realizes (W := B.world) F.sector.turns F.room.kernel.spin) :
    Spec.Final C f S :=
  let h := F.phase.phase
  ⟨F.calibration, F.room, F.sector,
    ⟨F.α.room, F.α.unselected, F.α.space, F.α.ensemble, i, Y, A⟩,
    ⟨F.phase.transport, ⟨h.lengths, h.still, h.decomposition, h.chosen, h.states, h.sym,
      h.retains, h.coordinates, h.calculus, h.flux, hA, hY⟩⟩,
    F.B, B, X, ⟨F.realization.allWorld, hB, hX⟩⟩

def Gapped (X : Wightman S) (a : ℝ) : Prop :=
  X.momentum.region (band a) = 0 ∧
  X.momentum.region {p : E4 | p ≠ 0 ∧ Mink.m p < a^2} = 0 ∧
  ∀ x : X.operators.H, X.momentum.region {p : E4 | p timeAxis = 0} x = x ↔
    ∃ z : ℂ, z • X.operators.vacuum = x

theorem gapped_field {T : YM.Table C.book} (Y : Chamber T timeAxis)
    (X : Wightman S) (J : X.operators.H →L[ℂ] Y.H)
    (hJ : X.action.Intervenes (C := Y) J X.operators.vacuum)
    (hX : X.action.orbit.Spectrum X.momentum)
    (h0 : ∀ x : X.operators.H, X.momentum.region {p : E4 | p timeAxis = 0} x = x ↔
      ∃ z : ℂ, z • X.operators.vacuum = x)
    {a : ℝ} (ha : 0 < a) (hg : Y.flow.ℚmeasure.region (band a) = 0) :
    Gapped X a := by
  refine ⟨?_,?_,h0⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply (X.momentum.null_pair (band_m a) x).mp
    rw [field_measure X hX, carried_measure Y X J hJ,
      Y.flow.ℚmeasure.null_pair (band_m a), hg]
    rfl
  have hb : MeasurableSet {p : E4 | p ≠ 0 ∧ Mink.m p < a^2} :=
    (measurableSet_singleton (0 : E4)).compl.inter (isOpen_lt Mink.cont_m continuous_const).measurableSet
  apply ContinuousLinearMap.ext
  intro x
  apply (X.momentum.null_pair hb x).mp
  apply measure_mono_null _ (Measure.measure_compl_support (μ := X.momentum.diagonal x))
  intro p hp h
  have he := (mass_support Y X J hJ hX ha hg x h).2
  exact hp.2.not_ge (he.resolve_left hp.1)

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
