import WilsonCrossBox
import WilsonFlexibleFloor

/-! The first-rectangle interval cannot occur on a cofinal sequence of
a nontrivial limiting theory satisfying the designated interface. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

variable {G : YM.Gauge} (C : Family G) (f : Extraction.Order)
  {S : YM.Table C.book} (F : Spec.Final C f S)

include F in
theorem fixed_tick_floor (B : Row) (m : Side) (hG : G.Simple) :
    f.late (fun N b => B.size ≤ rectLoss G (C.beta N b) 1 m) := by
  obtain ⟨j,hj⟩ := positive_clock_required B 1 C f F hG
  have hd := (C.S.den_strict.tendsto_atTop.comp f.mesh.cofinal).eventually
    (eventually_ge_atTop (m.val * 2^j))
  unfold AboveUntil Order.late at hj
  unfold Order.late
  filter_upwards [hj] with k hk
  filter_upwards [hk,hd] with i hi hdi
  exact hi m (by rw [PNat.one_coe, one_mul]; exact hdi)

include F in
theorem coupling_floor (B : Row) (hG : G.Simple) :
    f.late (fun N b => B.size ≤ (2+B.size)*(384*|C.beta N b|)^2) := by
  have hh := fixed_tick_floor C f F B 1 hG
  exact hh.mono fun _ hk => hk.mono fun _ hi =>
    le_of_not_gt (fun h => (not_lt.mpr hi) (small_beta_seed G _ B h))

include F in
theorem outside_first_interval (hG : G.Simple) :
    f.late (fun N b => 1/3700 < |C.beta N b|) := by
  have hh := fixed_tick_floor C f F wide 1 hG
  exact hh.mono fun _ hk => hk.mono fun _ hi =>
    lt_of_not_ge (fun h => (not_lt.mpr hi) (small_beta_wide G _ h))

end UnifiedTheory.Clay.YangMills.WilsonBox
end
