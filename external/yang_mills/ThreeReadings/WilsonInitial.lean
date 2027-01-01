import WilsonReselect

/-!
Three times 0,1,2 suffice when the probes include every forward translate.
An arbitrarily small loss in the candidate rate is allowed separately
on each test. The final mass bound has no rate loss.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
open YM YM.OS YM.Extraction Filter
open WilsonThreeReadings WilsonClock
open scoped Topology
variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)
    {S : YM.Table C.book}

/-- The word can be any finite future word. This includes words translated
arbitrarily far into the future, so the hypothesis is still infinite. -/
def InitialFive (a : ℝ) : Prop :=
  ∀ (w : Future C.book timeAxis) (r : ℝ), Real.exp (-a) < r → r < 1 →
    ∀ δ : ℝ, 0 < δ → ∃ᶠ j in orderedTail, Nonempty (Five (reading C f w j) r δ 0)

variable (F : Spec.Final C f S)
include F

theorem initial_control (w : Future C.book timeAxis) {r : ℝ} (hr : 0 < r) (hu : r < 1)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ j in orderedTail, Nonempty (Five (reading C f w j) r δ 0)) :
    loss (step F.α.room) (step F.α.room (F.α.room.GNS.plant w)) ≤
      r * loss (step F.α.room) (F.α.room.GNS.plant w) := by
  let c := raw (step F.α.room) (F.α.room.GNS.plant w)
  have hc := actual_limit C f F.α.room F.room.ordered F.room.kernel.smooth w
  have he : changeAt c 1 ≤ r * changeAt c 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    apply le_of_tendsto_of_tendsto_of_frequently ((hc 1).sub (hc 2))
      ((((hc 0).sub (hc 1)).const_mul r).add_const ε)
    refine (h (ε/5) (by positivity)).mono ?_
    rintro j ⟨A⟩
    exact (finite_comparison hr hu A).trans_eq (by unfold changeAt; norm_num; ring)
  unfold c at he
  rw [raw_change, raw_change, pow_one, pow_zero, one_apply_eq_self] at he
  exact he

theorem initial_comparison {a : ℝ} (ha : 0 < a) (ht : InitialFive C f a) :
    Compare C f a := by
  let q := Real.exp (-a)
  have hq := Real.exp_pos (-a)
  have hu : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)
  let V := F.α.room
  apply (comparison_iff C f V F.room.ordered F.room.kernel.smooth ha).mpr
  apply offFixed_of_triples (step V) (step_symm V) (step_le V) V.GNS.plant V.GNS.dense hq hu
  intro w n
  refine ⟨n,le_rfl,?_⟩
  obtain ⟨v,hv⟩ := shift_vector V w n
  rw [raw_change, raw_change, pow_succ', mul_apply_eq_comp, hv]
  have hl : Tendsto (fun r : ℝ => r * loss (step V) (V.GNS.plant v)) (𝓝[>] q)
      (𝓝 (q * loss (step V) (V.GNS.plant v))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with r hr hr'
  exact initial_control C f F v (hq.trans hr) hr' (ht v r hr hr')

end UnifiedTheory.Clay.YangMills.WilsonPhaseTransfer
end
