import WilsonPaceHaar
import WilsonFlexibleFloor

/-! A widened criterion on the actual refining trajectory. The use of
the physical endpoint is explicit in every conclusion about its spectrum. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

variable (R : Side) (k : ℕ) {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

def PaceStarts : Prop :=
  ∃ᶠ v : ℕ in atTop, ∃ᶠ i : ℕ in atTop, ∃ m : Side,
    6400 ≤ m.val ∧ m.val * 2^k ≤ R.val * (C.S.denominator (f.mesh i)).val ∧
      rectLoss G (C.beta (f.mesh i) (f.per v)) 1 m < 0.052

theorem pace_starts (h : PaceStarts R k C f) : FlexibleStarts paceRow (104*R) k C f := by
  refine h.mono fun v hv => hv.mono fun i hi => ?_
  obtain ⟨m,hn,hu,he⟩ := hi
  obtain ⟨t,_,ht,hc⟩ := pace_small G _ m hn he
  refine ⟨t,?_,hc⟩
  change t.val * 2^k ≤ 104*R.val * (C.S.denominator (f.mesh i)).val
  calc
    _ ≤ 104*m.val * 2^k := Nat.mul_le_mul_right _ ht
    _ = 104*(m.val * 2^k) := mul_assoc _ _ _
    _ ≤ 104*(R.val * (C.S.denominator (f.mesh i)).val) := Nat.mul_le_mul_left _ hu
    _ = _ := (mul_assoc _ _ _).symm

theorem pace_mass : ceilingMass paceRow (104*R) k =
    (2:ℝ)^k * (-Real.log 0.0002184 / (208 * (R.val:ℝ))) := by
  rw [ceilingMass, mass, pace_rate, PNat.mul_coe, PNat.val_ofNat]
  push_cast
  ring

variable {S : YM.Table C.book} (F : Spec.Final C f S)

theorem pace_gap (hG : G.Simple) (h : PaceStarts R k C f) :
    0 < ceilingMass paceRow (104*R) k ∧ Gapped F.action (ceilingMass paceRow (104*R) k) ∧
      Excited F.action (ceilingMass paceRow (104*R) k) :=
  flexible_gap paceRow (104*R) k C f F hG (pace_starts R k C f h)

theorem pace_phases (L : EveryPhase.Almanac F) (h : PaceStarts R k C f)
    (i : F.α.space.X) : Gapped (L.actors i) (ceilingMass paceRow (104*R) k) :=
  flexible_phases paceRow (104*R) k C f F L (pace_starts R k C f h) i

def PaceFloor : Prop :=
  f.late fun N v => ∀ m : Side, 6400 ≤ m.val →
    m.val * 2^k ≤ R.val * (C.S.denominator N).val → 0.052 ≤ rectLoss G (C.beta N v) 1 m

theorem pace_neg : ¬ PaceStarts R k C f ↔ PaceFloor R k C f := by
  simp only [PaceFloor, PaceStarts, Order.late, Filter.Frequently, not_not,
    not_exists, not_and, not_lt]

theorem pace_gapless (h : ¬ ∃ a : ℝ, 0 < a ∧ Gapped F.action a) :
    PaceFloor R k C f := by
  apply (pace_neg R k C f).mp
  intro hx
  have hf := gapless_rectangles paceRow (104*R) k C f F h
  exact (no_flexible_iff paceRow (104*R) k C f).mpr hf (pace_starts R k C f hx)

theorem pace_support (x : F.action.operators.H) {p : E4}
    (hp : p ∈ (F.action.momentum.diagonal x).support) (hn : p ≠ 0)
    (hl : Mink.m p < (ceilingMass paceRow (104*R) k)^2) :
    PaceFloor R k C f := by
  apply (pace_neg R k C f).mp
  intro hx
  have hf := early_floor paceRow (104*R) k C f F x hp hn hl
  exact (no_flexible_iff paceRow (104*R) k C f).mpr hf (pace_starts R k C f hx)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
