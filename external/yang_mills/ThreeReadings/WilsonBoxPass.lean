import WilsonBoxMark
import Mathlib.Data.Nat.Log

/-!
Convert two fixed cube values into a finite three-reading inequality
with explicit errors. No agreement with a continuum theory is used here.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open WilsonClock WilsonThreeReadings Filter

theorem bracket {R p m : ℕ} (hR : 0 < R) (hp : 2*(R*2^m) ≤ p) :
    ∃ j ≥ m, 2*(R*2^j) ≤ p ∧ p ≤ 2*(2*(R*2^j)) := by
  let a := p / (2*R)
  have hd : 0 < 2*R := by positivity
  have hs (j : ℕ) : 2^j ≤ a ↔ 2*(R*2^j) ≤ p := by
    rw [show a = p/(2*R) from rfl, Nat.le_div_iff_mul_le hd, mul_comm (2^j), mul_assoc]
  have he := (hs m).mpr hp
  have ha : a ≠ 0 := (lt_of_lt_of_le (by positivity : (0:ℕ) < 2^m) he).ne'
  refine ⟨Nat.log 2 a,Nat.le_log_of_pow_le (by decide) he,
    (hs _).mp (Nat.pow_log_le_self 2 ha),?_⟩
  have hl := not_le.mp (mt (hs _).mpr (not_le.mpr (Nat.lt_pow_succ_log_self
    (by decide : (1:ℕ)<2) a)))
  exact hl.le.trans_eq (by rw [pow_succ]; ring)

theorem late_power (B : Row) {M ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ j ≥ m, B.q ^ (2^j : ℕ) * M ≤ ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos B).le B.contracts).mul_const M
  rw [zero_mul] at ht
  obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  exact ⟨m,fun j hj => (hm _ (hj.trans (Nat.lt_two_pow_self (n := j)).le)).le⟩

/-- The marked data on the exact spatial cube of side 2p. -/
structure Marked (G : Boxes) (p : ℕ) where
  W : ℕ
  F : Matrix (Fin ((G.atSide p p p).N+1)) (Fin ((G.atSide p p p).N+1)) ℂ

variable {G : Boxes} {p : ℕ}

def read (M : Marked G p) := measured (G.atSide p p p).x M.F (2*p) M.W
def repeatNorm (M : Marked G p) :=
  Real.sqrt (fourth M.F (padding (G.atSide p p p).x (2*p) M.W))

theorem measured_bound (B : Row) {R j : ℕ} (hR : 0 < R)
    (lo : 2*(R*2^j) ≤ p) (hi : p ≤ 2*(2*(R*2^j)))
    (h : 16*cube G R - cube G (2*R) ≤ B.size) (M : Marked G p) :
    changeAt (read M) 1 - Real.exp (-mass B R) * changeAt (read M) 0 ≤
    B.q ^ (2^j : ℕ) * repeatNorm M := by
  have ht := final_tail G B hR h lo hi
  have hu := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mass_pos B hR))
  exact (signed_three _ M.F p M.W (Real.exp_pos _) hu
    (fun _ hi' => eigenvalue _ B hR ht hi') lo).trans
      (mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg _))

theorem finite_bound (B : Row) {R : ℕ} (hR : 0 < R) {M ε : ℝ} (he : 0 < ε) :
    ∃ P : ℕ, ∀ (G : Boxes) (p : ℕ) (A : Marked G p) (c : ℕ → ℝ), P ≤ p →
      16*cube G R - cube G (2*R) ≤ B.size → repeatNorm A ≤ M →
      (∀ n, n ≤ 2 → |c n - read A n| ≤ ε) →
      changeAt c 1 ≤ Real.exp (-mass B R) * changeAt c 0 + 5*ε := by
  obtain ⟨m,hm⟩ := late_power B (M := M) he
  refine ⟨2*(R*2^m),?_⟩
  intro G p A c hp h hA hc
  obtain ⟨j,hj,lo,hi⟩ := bracket hR hp
  have hv := (measured_bound B hR lo hi h A).trans
    ((mul_le_mul_of_nonneg_left hA (pow_nonneg (q_pos B).le _)).trans (hm j hj))
  have h₀ := (abs_le.mp (hc 0 (by decide))).1
  have h₁ := (abs_le.mp (hc 1 (by decide))).2
  have h₂ := (abs_le.mp (hc 2 (by decide))).1
  have hq := Real.exp_pos (-mass B R)
  have hu := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mass_pos B hR))
  unfold changeAt at hv ⊢
  linarith only [hv,h₁,h₂,mul_le_mul_of_nonneg_left h₀ hq.le,
    mul_le_mul_of_nonneg_left h₁ hq.le,mul_le_of_le_one_left he.le hu.le]

end UnifiedTheory.Clay.YangMills.WilsonBox
end
