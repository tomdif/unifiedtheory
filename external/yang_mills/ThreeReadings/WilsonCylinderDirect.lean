import WilsonCrossBox
import WilsonCrossDecay
import WilsonCylinderHaar

/-! The rectangle bound implies the three-cylinder inequality with no
choice of offset and no rounding loss in the exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

theorem spread_log (A : Cell) (p d : ℕ) :
    spreadLoss A p d ≤ Real.log (z A p) := by
  have hz := zero_lt_one.trans_le (z_ge A p)
  have ht := zero_lt_one.trans_le (z_ge A (p+2*d))
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hz)
  unfold spreadLoss minorLoss
  apply sub_le_sub_left
  rw [le_div_iff₀ (mul_pos hz ht), ← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul]
  exact (z_mono A (by omega : p+d ≤ p+2*d)).trans
    (by nlinarith [z_ge A (p+d)])

theorem spread_cost (A : Cell) (p d : ℕ) : spreadLoss A p d ≤ cost A p := by
  have h := Real.log_le_log (zero_lt_one.trans_le (z_ge A (2*p)))
    (z_mono A (by omega : p ≤ 2*p))
  apply (spread_log A p d).trans
  unfold cost value
  push_cast
  linarith only [h]

theorem spread_tail (A : Cell) (p d : ℕ) : spreadLoss A p d ≤ tail A p := by
  refine (spread_log A p d).trans ((Real.log_le_sub_one_of_pos
    (zero_lt_one.trans_le (z_ge A p))).trans_eq ?_)
  unfold z
  ring

variable (G : YM.Gauge) (β : ℝ) (D : Side) (p d : ℕ)

theorem cylinder_cross (hp : 0 < p) :
    cylinderLoss G β D p d ≤
      2*(sliceRate β D p)^(D.val*(2*p))/(1-(sliceRate β D p)^(D.val*(2*p))) := by
  apply le_of_tendsto (cylinderLoss_limit G β D p d hp)
  exact Eventually.of_forall fun k =>
    (spread_cost _ p d).trans (torus_cost_cross G β D k p p hp)

theorem unpack_ticks (hp : 0 < p) : ticks D p = ticks 1 (p*D.val) := by
  have hd := D.property
  apply Subtype.ext
  change (ticks D p).val = (ticks 1 (p*D.val)).val
  rw [ticks_count D p hp, ticks_count 1 _ (by positivity)]
  change D.val * (2*p) = 1 * (2*(p*D.val))
  ring

theorem cylinder_ticks (hp : 0 < p) :
    cylinderLoss G β D p d = cylinderLoss G β 1 (p*D.val) (d*D.val) := by
  unfold cylinderLoss cylinder
  rw [unpack_ticks D p hp, unpack_ticks D (p+d) (by omega),
    unpack_ticks D (p+2*d) (by omega), add_mul, add_mul, mul_assoc 2 d]

theorem rect_to_cylinder (B : Row) (m : Side)
    (h : rectLoss G β 1 m < B.size) (hp : 2*m.val ≤ p*D.val) :
    cylinderLoss G β D p d ≤ Real.exp (-mass B m.val) ^ (2*(p*D.val)) := by
  have hu : 0 < p*D.val := (show 0 < 2*m.val from Nat.mul_pos (by decide) m.property).trans_le hp
  rw [cylinder_ticks G β D p d (Nat.pos_of_mul_pos_right hu)]
  apply le_of_tendsto (cylinderLoss_limit G β 1 _ _ hu)
  filter_upwards [(rectLoss_limit G β 1 m).eventually (gt_mem_nhds h)] with k hk
  exact (spread_tail _ _ _).trans (sharp_box B (torusBoxes G k β 1) m.property hk.le hp)

theorem cylinder_wide (h : |β| ≤ 1/3700) (hp : 2 ≤ p*D.val) :
    cylinderLoss G β D p d ≤ (0.997:ℝ) ^ (p*D.val) := by
  refine (rect_to_cylinder G β D p d wide 1 (small_beta_wide G β h) hp).trans_eq ?_
  change Real.exp (-(-Real.log 0.997 / (2*((1:ℕ):ℝ)))) ^ (2*(p*D.val)) = _
  rw [pow_mul, ← Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ) * -(-Real.log 0.997 / (2*1)) = Real.log 0.997 by ring,
    Real.exp_log (by norm_num)]

theorem cylinder_fast (h : |β| ≤ 1/5500) (hp : 2 ≤ p*D.val) :
    cylinderLoss G β D p d ≤ (0.39:ℝ) ^ (p*D.val) := by
  refine (rect_to_cylinder G β D p d fast 1 (small_beta_fast G β h) hp).trans_eq ?_
  change Real.exp (-(-Real.log 0.39 / (2*((1:ℕ):ℝ)))) ^ (2*(p*D.val)) = _
  rw [pow_mul, ← Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ) * -(-Real.log 0.39 / (2*1)) = Real.log 0.39 by ring,
    Real.exp_log (by norm_num)]


end UnifiedTheory.Clay.YangMills.WilsonBox
end
