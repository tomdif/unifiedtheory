import WilsonCylinderGap

/-!
Exponential size of the three-cylinder obstruction from below.
The late lower bound is simultaneous in every positive integer offset.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)
    {S : YM.Table C.book} (F : Spec.Final C f S)

def CylinderFloor (E : ℝ) : Prop :=
  ∀ᶠ v : ℕ in atTop, ∀ᶠ i : ℕ in atTop, ∀ d : ℕ, 0 < d →
    Real.exp (-(2*(halfPeriod C f v : ℝ))*E) < cylinderAt C f v i d

theorem starts_of_no_floor {E : ℝ} (h : ¬ CylinderFloor C f E) : CylinderStarts C f E := by
  have ht : ∃ᶠ v : ℕ in atTop, ∃ᶠ i : ℕ in atTop, ∃ d : ℕ, 0 < d ∧
      cylinderAt C f v i d ≤ Real.exp (-(2*(halfPeriod C f v : ℝ))*E) := by
    simpa only [CylinderFloor, Filter.Frequently, not_exists, not_and, not_le, not_not] using! h
  intro b hb _
  refine ht.mono fun v hv => hv.mono fun i hi => ?_
  obtain ⟨d,hd,h₀⟩ := hi
  refine ⟨d,hd,h₀.trans ?_⟩
  have hv' : Real.exp (-(2*(halfPeriod C f v : ℝ))*E) =
      (Real.exp (-E) ^ halfPeriod C f v)^2 := by
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hv']
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hb.le _) _

theorem cylinder_floor (x : F.action.operators.H) {p : E4}
    (hp : p ∈ (F.action.momentum.diagonal x).support) (hn : p ≠ 0)
    {E : ℝ} (he : Real.sqrt (Mink.m p) < E) : CylinderFloor C f E := by
  by_contra hh
  have ha := (Real.sqrt_nonneg _).trans_lt he
  have hg := designated_gap F ha (cylinder_compare C f F ha (starts_of_no_floor C f hh))
  have hm : Mink.m p < E^2 := by
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ he (Real.sqrt_nonneg _) (by decide : 2 ≠ 0))
    by_cases h : 0 ≤ Mink.m p
    · exact (Real.sq_sqrt h).symm.le
    · exact (le_of_not_ge h).trans (sq_nonneg _)
  have ho : IsOpen {y : E4 | y ≠ 0 ∧ Mink.m y < E^2} :=
    (isClosed_singleton.isOpen_compl).inter (isOpen_lt Mink.cont_m continuous_const)
  exact not_in_open_hole F.action x hp ho hg.2.1 ⟨hn,hm⟩

theorem cylinder_gapless (h : ¬ ∃ a : ℝ, 0 < a ∧ Gapped F.action a)
    {E : ℝ} (he : 0 < E) : CylinderFloor C f E := by
  by_contra hh
  exact h ⟨E,he,designated_gap F he (cylinder_compare C f F he (starts_of_no_floor C f hh))⟩

end UnifiedTheory.Clay.YangMills.WilsonBox
end
