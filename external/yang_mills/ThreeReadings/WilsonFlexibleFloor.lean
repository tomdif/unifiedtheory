import WilsonFlexibleGap

/-!
A simultaneous pressure obstruction at all even clocks below a physical
ceiling. A simple group and a final record prohibit crossing the threshold
at physical durations tending to zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

variable (B : Row) (R : Side) (k : ℕ)
    {G : YM.Gauge} (C : Family G) (f : Extraction.Order)

def AboveUntil (H : ℝ) : Prop :=
  f.late (fun N b => ∀ m : Side, m.val * 2^k ≤ R.val * (C.S.denominator N).val →
    H ≤ rectLoss G (C.beta N b) 1 m)

theorem no_flexible_iff : ¬ FlexibleStarts B R k C f ↔ AboveUntil R k C f B.size := by
  simp only [FlexibleStarts, AboveUntil, Order.late, Filter.Frequently, not_not,
    not_exists, not_and, not_lt]

variable {S : YM.Table C.book} (F : Spec.Final C f S)

theorem gapless_rectangles (h : ¬ ∃ a : ℝ, 0 < a ∧ Gapped F.action a) :
    AboveUntil R k C f B.size := by
  apply (no_flexible_iff B R k C f).mp
  intro hx
  have hp := ceilingMass_pos B R k
  exact h ⟨_,hp,designated_gap F hp (flexible_compare B R k C f F hx)⟩

theorem early_floor (x : F.action.operators.H) {p : E4}
    (hp : p ∈ (F.action.momentum.diagonal x).support) (hn : p ≠ 0)
    (hl : Mink.m p < (ceilingMass B R k)^2) : AboveUntil R k C f B.size := by
  apply (no_flexible_iff B R k C f).mp
  intro h
  have hg := designated_gap F (ceilingMass_pos B R k) (flexible_compare B R k C f F h)
  have ho : IsOpen {y : E4 | y ≠ 0 ∧ Mink.m y < (ceilingMass B R k)^2} :=
    (isClosed_singleton.isOpen_compl).inter (isOpen_lt Mink.cont_m continuous_const)
  exact not_in_open_hole F.action x hp ho hg.2.1 ⟨hn,hl⟩

theorem flexible_floor (x : F.action.operators.H) {p : E4}
    (hp : p ∈ (F.action.momentum.diagonal x).support) (hn : p ≠ 0) :
    AboveUntil R k C f (B.size * shrink (Real.sqrt (Mink.m p) / (2:ℝ)^k) R.val) := by
  let E := Real.sqrt (Mink.m p)
  have he : 0 ≤ E := Real.sqrt_nonneg _
  have hd : 0 ≤ E/(2:ℝ)^k := by positivity
  let A := scaled B (shrink (E/(2:ℝ)^k) R.val) (Real.exp_pos _) (shrink_le hd R.val)
  apply early_floor A R k C f F x hp hn
  have ha : E < ceilingMass A R k := by
    have ha : mass A R.val = mass B R.val + E/(2:ℝ)^k := gain B hd R.property
    rw [ceilingMass, ha, mul_add, mul_div_cancel₀ _ (by positivity : (2:ℝ)^k ≠ 0)]
    exact lt_add_of_pos_left _ (ceilingMass_pos B R k)
  apply lt_of_le_of_lt _ (pow_lt_pow_left₀ ha he (by decide : 2 ≠ 0))
  by_cases hh : 0 ≤ Mink.m p
  · exact (Real.sq_sqrt hh).symm.le
  · exact (le_of_not_ge hh).trans (sq_nonneg _)

include F in
theorem positive_clock_required (hG : G.Simple) :
    ∃ j : ℕ, AboveUntil R j C f B.size := by
  obtain ⟨x,p,hp,ht⟩ := physical_positive_support F hG
  have hn : p ≠ 0 := fun he => ht.ne' (by rw [he]; rfl)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt
    (Real.sqrt (Mink.m p) / mass B R.val) (by norm_num : (1:ℝ) < 2)
  have hm := (div_lt_iff₀ (mass_pos B R.property)).mp hj
  refine ⟨j, early_floor B R j C f F x hp hn ?_⟩
  apply lt_of_le_of_lt _ (pow_lt_pow_left₀ hm (Real.sqrt_nonneg _) (by decide : 2 ≠ 0))
  by_cases hh : 0 ≤ Mink.m p
  · exact (Real.sq_sqrt hh).symm.le
  · exact (le_of_not_ge hh).trans (sq_nonneg _)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
