/-
The strength a n of harmonic n in the angular force kernel.
Strict monotonicity in the tail and identification of the global maximum.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace UnifiedTheory.Audit.ForceContact

def a (p : ℝ) (n : ℕ) : ℝ := (n+1:ℝ)*p^n
def Wins (p : ℝ) (n : ℕ) : Prop := ∀ m : ℕ, m ≠ n → a p m < a p n

theorem gap (p : ℝ) (n : ℕ) :
    a p (n+1) - a p n = ((n+2:ℝ)*p-(n+1:ℝ))*p^n := by
  unfold a
  push_cast
  rw [pow_succ]
  ring

theorem decreasing {p : ℝ} (hp : 0<p) (hlt : p<1) {n : ℕ}
    (hn : (n+2:ℝ)*p < n+1) {m : ℕ} (hm : n ≤ m) :
    a p (m+1)<a p m := by
  have hc : (n:ℝ) ≤ m := by exact_mod_cast hm
  rw [← sub_neg, gap]
  apply mul_neg_of_neg_of_pos _ (by positivity)
  nlinarith only [hn, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hlt.le)]

theorem tail {p : ℝ} (hp : 0<p) (hlt : p<1) {n : ℕ}
    (hn : (n+2:ℝ)*p < n+1) {m : ℕ} (hm : n < m) :
    a p m < a p n := by
  induction m with
  | zero => omega
  | succ i ih =>
    have hi : n ≤ i := by omega
    have h := decreasing hp hlt hn hi
    rcases eq_or_lt_of_le hi with he | he
    · rw [he]
      exact h
    · exact lt_trans h (ih he)

theorem zero_turn {p : ℝ} (hp : 0 ≤ p) (h : 2*p<1) : Wins p 0 := by
  intro m hm
  rcases eq_or_lt_of_le hp with e | e
  · simp [a, ← e, zero_pow hm]
  · exact tail e (by linarith) (by norm_num; linarith) (by omega)

theorem one_turn {p : ℝ} (hl : 1<2*p) (hu : 3*p<2) : Wins p 1 := by
  intro m hm
  rcases lt_or_gt_of_ne hm with lt | gt
  · have h : m=0 := by omega
    norm_num [a,h]
    linarith
  · exact tail (by linarith) (by linarith) (by norm_num; linarith) gt

theorem two_turns {p : ℝ} (hl : 2<3*p) (hu : 4*p<3) : Wins p 2 := by
  have hp : 0<p := by linarith
  have h : a p 1 < a p 2 := by
    norm_num [a]
    nlinarith only [mul_lt_mul_of_pos_right hl hp]
  intro m hm
  rcases lt_or_gt_of_ne hm with lt | gt
  · rcases (show m=0 ∨ m=1 by omega) with e | e
    · apply lt_trans _ h
      norm_num [a,e]
      linarith
    · exact e ▸ h
  · exact tail hp (by linarith) (by norm_num; linarith) gt

theorem tie_low : a (1/2) 0 = a (1/2) 1 := by norm_num [a]

theorem tie_high : a (2/3) 1 = a (2/3) 2 := by norm_num [a]

theorem identified {p : ℝ} {m n : ℕ} (hm : Wins p m) (hn : Wins p n) : m=n := by
  by_contra he
  exact (not_lt.mpr (hm n (Ne.symm he)).le) (hn m he)

end UnifiedTheory.Audit.ForceContact
