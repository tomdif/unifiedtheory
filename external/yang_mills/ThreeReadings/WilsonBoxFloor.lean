import WilsonBoxGap
import WilsonBoxRescale

/-!
A converse obstruction. Any nonzero spectral support point bounds the
same-coupling pressure difference from below in terms of invariant mass.
Quantifiers are eventually in mesh at each sufficiently late period.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer MeasureTheory

variable {G : YM.Gauge} {C : Family G} {f : Extraction.Order} {S : YM.Table C.book}
    (F : Spec.Final C f S) (B : Row) (R : Side)

theorem no_start (h : ¬ Starts C f R B) :
    f.late (fun N p => B.size ≤ difference C R N p) := by
  simpa only [Starts, Filter.Frequently, not_not, not_lt, Order.late] using h

theorem low_support {E : ℝ} (he : 0 ≤ E) (hf : Fits C f R)
    (x : F.action.operators.H) {p : E4} (hp : p ∈ (F.action.momentum.diagonal x).support)
    (hn : p ≠ 0) (hm : Mink.m p ≤ E^2) :
    f.late (fun N b => B.size * shrink E R.val ≤ difference C R N b) := by
  let D := scaled B (shrink E R.val) (Real.exp_pos _) (shrink_le he R.val)
  apply no_start D R
  intro h
  have hg := fixed_pair_gap C f R F D hf h
  have hd : E < mass D R.val := by
    exact lt_of_lt_of_eq (lt_add_of_pos_left E (mass_pos B R.property))
      (gain B he R.property).symm
  have hlt : Mink.m p < mass D R.val ^ 2 :=
    hm.trans_lt (pow_lt_pow_left₀ hd he (by decide : 2 ≠ 0))
  let U := {k : E4 | k ≠ 0 ∧ Mink.m k < mass D R.val ^ 2}
  have ho : IsOpen U :=
    (show IsOpen {k : E4 | k ≠ 0} from isClosed_singleton.isOpen_compl).inter
      (isOpen_lt Mink.cont_m continuous_const)
  have hv := (Measure.mem_support_iff_forall p).mp hp U (ho.mem_nhds ⟨hn,hlt⟩)
  have hz : F.action.momentum.region U = 0 := hg.2.1
  exact hv.ne' ((F.action.momentum.null_pair ho.measurableSet x).mpr (by rw [hz]; rfl))

theorem invariant_floor (hf : Fits C f R)
    (x : F.action.operators.H) {p : E4} (hp : p ∈ (F.action.momentum.diagonal x).support)
    (hn : p ≠ 0) :
    f.late (fun N b => B.size * shrink (Real.sqrt (Mink.m p)) R.val ≤ difference C R N b) :=
  low_support F B R (Real.sqrt_nonneg _) hf x hp hn (by
    by_cases h : 0 ≤ Mink.m p
    · exact (Real.sq_sqrt h).symm.le
    · exact (le_of_not_ge h).trans (sq_nonneg _))

theorem gapless_floor (hf : Fits C f R)
    (h : ¬ ∃ a : ℝ, 0 < a ∧ Gapped F.action a) :
    f.late (fun N b => B.size ≤ difference C R N b) :=
  no_start B R fun hs => h ⟨_,mass_pos B R.property,fixed_pair_gap C f R F B hf hs⟩

end UnifiedTheory.Clay.YangMills.WilsonBox
end
