import WilsonPaceGap
import WilsonCylinderDirect

/-! Direct sufficient tests using the two positive Wilson partition functions.
Both approximate values may carry a certified one-sided relative error. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open YM YM.Lattice YM.OS YM.Extraction Filter WilsonPhaseTransfer WilsonThreeReadings
open scoped Topology ComplexConjugate

theorem pace_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 0.9494*a^2 ≤ b) :
    2*Real.log a - Real.log b < 0.052 := by
  have he : 1 < Real.exp 0.052 * 0.9494 := by
    have hh := mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg
      (by norm_num : (0:ℝ) ≤ 0.052)) (by norm_num : (0:ℝ) ≤ 0.9494)
    linarith only [hh]
  have hq : a^2 < Real.exp 0.052*b := by
    calc
      _ = 1 * a^2 := (one_mul _).symm
      _ < _ := mul_lt_mul_of_pos_right he (pow_pos ha 2)
      _ = Real.exp 0.052 * (0.9494*a^2) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hl := (Real.log_lt_iff_lt_exp (div_pos (pow_pos ha 2) hb)).mpr ((div_lt_iff₀ hb).mpr hq)
  rw [Real.log_div (pow_pos ha 2).ne' hb.ne', Real.log_pow, Nat.cast_ofNat] at hl
  exact hl

theorem pace_test {a b u v : ℝ} (ha : 0 < a) (hu : 0.9999*a ≤ u) (hv : v ≤ b)
    (h : 0.9496*u^2 ≤ v) : 0.9494*a^2 ≤ b := by
  have hu' := pow_le_pow_left₀ (by positivity) hu 2
  apply le_trans _ (h.trans hv)
  nlinarith only [sq_nonneg a, hu']

variable (G : YM.Gauge) (β : ℝ) (m : Side)

def PaceRatio : Prop :=
  let s := 2*(2*m)*1
  0.9494*(haarRect G β s s s (2*m*1))^2 ≤ YM.Wilson.partition G s β

theorem pace_ratio (h : PaceRatio G β m) : rectLoss G β 1 m < 0.052 :=
  pace_log (haarRect_pos G β _ _ _ _) (YM.Wilson.partition_pos _) h

theorem pace_cylinder (D : Side) (p d : ℕ) (hn : 6400 ≤ m.val)
    (hh : rectLoss G β 1 m < 0.052) (hp : 208*m.val ≤ p*D.val) :
    cylinderLoss G β D p d ≤ Real.exp (-mass paceRow (104*m.val)) ^ (2*(p*D.val)) := by
  obtain ⟨t,_,ht,hc⟩ := pace_small G β m hn hh
  refine (rect_to_cylinder G β D p d paceRow t hc (by omega)).trans ?_
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [Real.exp_le_exp, neg_le_neg_iff, mass, mass]
  exact div_le_div_of_nonneg_left (neg_nonneg.mpr (Real.log_neg (q_pos paceRow)
    paceRow.contracts).le) (by have := t.property; positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by norm_num))

theorem pace_ratio_gap (R : Side) (k : ℕ) {A : YM.Gauge} (C : Family A)
    (f : Extraction.Order) {S : YM.Table C.book} (F : Spec.Final C f S) (hG : A.Simple)
    (h : ∃ᶠ v : ℕ in atTop, ∃ᶠ i : ℕ in atTop, ∃ n : Side, 6400 ≤ n.val ∧
      n.val * 2^k ≤ R.val * (C.S.denominator (f.mesh i)).val ∧
        PaceRatio A (C.beta (f.mesh i) (f.per v)) n) :
    0 < ceilingMass paceRow (104*R) k ∧ Gapped F.action (ceilingMass paceRow (104*R) k) ∧
      Excited F.action (ceilingMass paceRow (104*R) k) := by
  refine pace_gap R k C f F hG (h.mono fun v hv => hv.mono fun i hi => ?_)
  obtain ⟨n,hn,ht,hh⟩ := hi
  exact ⟨n,hn,ht,pace_ratio A _ n hh⟩


end UnifiedTheory.Clay.YangMills.WilsonBox
end
