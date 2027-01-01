import WilsonOnePhase
import YM.Spec.Closed

/-!
Specializations that require only the upstream Final interface.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Extraction YM.Boundary
open WilsonThreeReadings
variable {G : YM.Gauge} {C : Family G} {f : Extraction.Order} {S : YM.Table C.book}

/-- No independently supplied limits, Hilbert spaces or character
assumptions. The original action of the heat flow is used. -/
theorem final_chamber (F : Spec.Final C f S) {a : ℝ} (ha : 0 < a) (ht : Compare C f a) :
    F.α.leaps.flow.ℚmeasure.region {p : E4 | 0 < p timeAxis ∧ p timeAxis < a} = 0 :=
  ordered_spectrum C f F.α.room F.α.unselected F.α.space F.α.atPoint F.α.leaps
    F.room.ordered F.room.kernel.smooth F.room.kernel.translations
    (F.phase.phase.chosen _) ha ht

theorem final_bound (F : Spec.Final C f S) {a : ℝ} (ha : 0 < a) (ht : Compare C f a)
    (x : F.α.leaps.H) (hx : inner ℂ F.α.leaps.omega x = 0) :
    (inner ℂ x (F.α.leaps.flow.E 1 x)).re ≤ Real.exp (-a) * ‖x‖^2 :=
  phase_heat F.α.unselected F.α.space F.α.atPoint F.α.leaps
    F.room.kernel.translations (F.phase.phase.chosen _) F.phase.phase.heat
    F.α.room.GNS.plant F.α.room.GNS.dense
    (actual_limit C f F.α.room F.room.ordered F.room.kernel.smooth)
    (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)) ht x hx

def OnePhase (F : Spec.Final C f S) (a : ℝ) : Prop :=
  JointTest F.α.unselected (margin F.α.unselected (Real.exp (-a)))

theorem final_one_iff (F : Spec.Final C f S)
    (Y : ∀ i, Chamber (F.α.ensemble i) timeAxis) {a : ℝ} (ha : 0 < a) :
    OnePhase F a ↔ ∃ i, OffFixed (step (Y i)) (Real.exp (-a)) :=
  one_phase_iff F.α.unselected F.α.space F.α.ensemble Y F.phase.phase.decomposition
    F.phase.phase.chosen (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))

theorem all_implies_one (F : Spec.Final C f S) {a : ℝ} (ha : 0 < a) (ht : Compare C f a) :
    OnePhase F a := by
  have hg := (comparison_iff C f F.α.room F.room.ordered F.room.kernel.smooth ha).mp ht
  have hq := Real.exp_pos (-a)
  have hu := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  apply (joint_iff F.α.unselected F.α.space _ F.phase.phase.decomposition).mpr
  refine ⟨F.α.atPoint, fun w => ?_⟩
  rw [margin_value _ _ F.α.leaps _ (F.phase.phase.chosen _)]
  exact sub_nonneg.mpr (at_word F.α.unselected F.α.space F.α.atPoint F.α.leaps
    F.room.kernel.translations (F.phase.phase.chosen _)
    (step_of_offFixed _ (step_symm F.α.room) hq hu.le hg) w)

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
