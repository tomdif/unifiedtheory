import WilsonAutomaticCut

/-!
Find a small rectangle at any even clock of bounded physical duration.
The available clocks need not divide the mesh denominator or agree
between regulators. Every target with enough ticks inherits a bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

theorem cost_tail (A : Cell) {u t : ℕ} (h : u ≤ t) :
    cost A t ≤ 2 * tail A u := by
  have hz := zero_lt_one.trans_le (z_ge A t)
  have hl := (Real.log_le_sub_one_of_pos hz).trans (sub_le_sub_right (z_mono A h) 1)
  have hn := Real.log_nonneg (z_ge A (2*t))
  unfold cost value
  push_cast
  unfold z at hl hn ⊢
  linarith only [hl, hn]

theorem flexible_cost (A : Boxes) (B : Row) {m t j : ℕ} (hm : 0 < m)
    (h : defect A m ≤ B.size) (ht : m * 2^j ≤ t) :
    defect A t ≤ 2 * B.q ^ (2^j : ℕ) := by
  obtain ⟨i,hi,lo,up⟩ := bracket hm (Nat.mul_le_mul_left 2 ht)
  have hd := decay A B hm h i
  have hb := (one_step A B (by positivity) lo up (pow_nonneg (q_pos B).le _)
    (pow_le_one₀ (q_pos B).le B.contracts.le) hd).2
  rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^i from Nat.one_le_iff_ne_zero.mpr
    (by positivity))] at hb
  have hs : m * 2^i ≤ t := by omega
  apply (cost_tail _ hs).trans
  exact mul_le_mul_of_nonneg_left
    (hb.trans (pow_le_pow_of_le_one (q_pos B).le B.contracts.le
      (Nat.pow_le_pow_right (by decide) hi))) (by norm_num)

variable (G : YM.Gauge) (β : ℝ) (D R : Side)

theorem rect_ticks : rectLoss G β D R = rectLoss G β 1 (R*D) := by
  unfold rectLoss
  simp only [mul_one, mul_assoc]

theorem flexible_haar (B : Row) (m : Side) {j : ℕ} (h : rectLoss G β 1 m < B.size)
    (ht : m.val * 2^j ≤ R.val * D.val) :
    rectLoss G β D R ≤ 2 * B.q ^ (2^j : ℕ) := by
  rw [rect_ticks]
  apply le_of_tendsto (rectLoss_limit G β 1 (R*D))
  filter_upwards [(rectLoss_limit G β 1 m).eventually (gt_mem_nhds h)] with l hl
  exact flexible_cost (torusBoxes G l β 1) B m.property hl.le ht

theorem haar_before (B : Row) (m : Side) {k : ℕ} (h : rectLoss G β 1 m < B.size)
    (ht : m.val * 2^k ≤ R.val * D.val) (j : ℕ) :
    rectLoss G β D (R*2^j) ≤ 2 * (B.q ^ (2^k : ℕ)) ^ (2^j : ℕ) := by
  rw [← pow_mul, ← pow_add]
  apply flexible_haar G β D _ B m h
  simp only [PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat, pow_add]
  rw [← mul_assoc, mul_right_comm R.val]
  exact Nat.mul_le_mul_right _ ht

end UnifiedTheory.Clay.YangMills.WilsonBox
end
