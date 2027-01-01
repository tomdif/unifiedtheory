import Mathlib

/-!
Elementary Turán inequality and order bounds for the SU(2) Wilson coefficients.
The hypotheses in this file are discharged by integration in WilsonQuaternionTransfer.
-/

noncomputable section

namespace WilsonGln

/-- No special function theorem or boundary value at infinite spin is assumed. -/
structure Ladder (b : ℝ) (w : ℕ → ℝ) : Prop where
  pos : 0 < b
  nonneg (n : ℕ) : 0 ≤ w n
  first : 3 * w 1 ≤ 2 * b * (w 0 - w 1)
  step (n : ℕ) : b * (w n - w (n+2)) = 2 * (n + 2 : ℝ) * w (n+1)

namespace Ladder

variable {b : ℝ} {w : ℕ → ℝ} (h : Ladder b w)
include h

theorem twoStep (n : ℕ) : w (n+2) ≤ w n := by
  have k := h.step n
  have p := h.nonneg (n+1)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((show 0 ≤ 2 * (n + 2 : ℝ) * w (n+1) by positivity).trans k.ge) h.pos)

theorem bound (n : ℕ) : w n ≤ w 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact le_rfl
  | one =>
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right ((mul_nonneg (by norm_num) (h.nonneg 1)).trans
      h.first) (mul_pos (by norm_num) h.pos)
  | more n ih _ => exact (h.twoStep n).trans ih

theorem factorialStep (n : ℕ) : 2 * (n + 2 : ℝ) * w (n+1) ≤ b * w n := by
  rw [← h.step n]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (h.nonneg _)) h.pos.le

def turanDet (w : ℕ → ℝ) (n : ℕ) := w (n+1) ^ 2 - w n * w (n+2)

theorem pair (n : ℕ) : b * (turanDet w n + turanDet w (n+1)) =
    2 * w (n+1) * w (n+2) := by
  unfold turanDet
  have r := h.step (n+1)
  push_cast at r
  linear_combination w (n+1) * r - w (n+2) * (h.step n)

theorem detMono (n : ℕ) : turanDet w (n+2) ≤ turanDet w n := by
  have m := mul_le_mul_of_nonneg_left (h.twoStep (n+1))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h.nonneg (n+2)))
  have p := h.pair (n+1)
  have q := h.pair n
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [m, p, q]

theorem detTail (n k : ℕ) : turanDet w (n + 2*k) ≤ turanDet w n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (h.detMono _).trans ih

/-- The sign at infinity follows from the recurrence and the uniform bound. -/
theorem turan (n : ℕ) : 0 ≤ turanDet w n := by
  by_contra! e
  obtain ⟨k, hk⟩ := exists_nat_gt (b * w 0 ^ 2 / (-turanDet w n))
  have hk' := (div_lt_iff₀ (neg_pos.mpr e)).mp hk
  set m := n + 2*k with hm
  have t : turanDet w m ≤ turanDet w n := h.detTail n k
  have a : -turanDet w n ≤ w 0 * w (m+2) := by
    have v := mul_le_mul_of_nonneg_right (h.bound m) (h.nonneg (m+2))
    unfold turanDet at *
    linarith only [t, v, sq_nonneg (w (m+1))]
  have r : (k : ℝ) * w (m+2) ≤ b * w 0 := by
    apply le_trans _ ((h.factorialStep (m+1)).trans
      (mul_le_mul_of_nonneg_left (h.bound (m+1)) h.pos.le))
    apply mul_le_mul_of_nonneg_right _ (h.nonneg _)
    rw [hm]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
  have j := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k)
  have i := mul_le_mul_of_nonneg_left r (h.nonneg 0)
  linarith only [j, i, hk']

theorem ratio (n : ℕ) : (b + (n:ℝ) + 1) * w (n+1) ≤ b * w n := by
  cases n with
  | zero =>
    push_cast
    linarith only [h.first, h.nonneg 1]
  | succ m =>
    have t := h.turan m
    unfold turanDet at t
    have g := mul_nonneg h.pos.le t
    have r := congrArg (fun x : ℝ => x * w (m+2)) (h.step m)
    push_cast
    obtain e | e := (h.nonneg (m+1)).eq_or_lt
    · have a := h.factorialStep (m+1)
      rw [← e, mul_zero] at a
      have k := nonpos_of_mul_nonpos_right a (by positivity)
      rw [← e, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by have := h.pos; positivity) k
    · apply le_of_mul_le_mul_left _ e
      have z := mul_nonneg h.pos.le (sq_nonneg (w (m+1) - w (m+2)))
      linarith only [g, r, z]

theorem mono (n : ℕ) : w (n+1) ≤ w n := by
  apply le_of_mul_le_mul_left _ h.pos
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (h.nonneg _)) (h.ratio n)

theorem lower (n : ℕ) : b * w n ≤ (b + 2 * (n + 2 : ℝ)) * w (n+1) := by
  have u := mul_le_mul_of_nonneg_left (h.mono (n+1)) h.pos.le
  linarith only [h.step n, u]

theorem positive (z : 0 < w 0) (n : ℕ) : 0 < w n := by
  induction n with
  | zero => exact z
  | succ n ih =>
    have j := (mul_pos h.pos ih).trans_le (h.lower n)
    exact pos_of_mul_pos_right j (by have := h.pos; positivity)

theorem ratioMonotone (z : 0 < w 0) :
    Antitone (fun n => w (n+1) / w n) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [div_le_div_iff₀ (h.positive z (n+1)) (h.positive z n)]
  have t := h.turan n
  unfold turanDet at t
  linarith only [t]

theorem geometric (z : 0 < w 0) (n : ℕ) :
    w n ≤ (w 1 / w 0) ^ n * w 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have r := (div_le_iff₀ (h.positive z n)).mp (h.ratioMonotone z (Nat.zero_le n))
    rw [pow_succ', mul_assoc]
    exact r.trans (mul_le_mul_of_nonneg_left ih (div_nonneg (h.nonneg 1) z.le))

end Ladder
end WilsonGln

