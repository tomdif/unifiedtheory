import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar induction and exact numerical checks for WILSON_MIXED_FACE_PRODUCTS.
Applications to link convolution, Schatten Hölder, paths and Taylor remainders
are proved in the note. No native decision procedure or external witness.
-/
namespace UnifiedTheory.Audit.WilsonMixedFaceProducts

/-- L is a log ratio and C is the log budget. H is the number of directions
appearing among marks. The step provides the log version of the cutting
inequality, and the exact count of marks in the repeated copies. -/
theorem log_budget {W : Type} (L C : W → ℝ) (H : W → ℕ)
    (base : ∀ w, H w = 0 → L w ≤ C w)
    (step : ∀ w, 0 < H w → ∃ (n : ℕ) (x : ℝ) (v : Fin n → W),
      0 < (n : ℝ) ∧ (∀ j, H (v j) < H w) ∧
      (n : ℝ) * L w ≤ (n : ℝ) * x + ∑ j, L (v j) ∧
      (n : ℝ) * C w = (n : ℝ) * x + ∑ j, C (v j)) :
    ∀ w, L w ≤ C w := by
  suffices aux : ∀ m : ℕ, ∀ w, H w ≤ m → L w ≤ C w by
    exact fun w => aux (H w) w le_rfl
  intro m
  induction m with
  | zero =>
    intro w hw
    exact base w (Nat.eq_zero_of_le_zero hw)
  | succ m ih =>
    intro w hw
    rcases Nat.eq_zero_or_pos (H w) with h | h
    · exact base w h
    obtain ⟨n,x,v,hn,hv,hl,hc⟩ := step w h
    have hs : (∑ j, L (v j)) ≤ ∑ j, C (v j) :=
      Finset.sum_le_sum fun j _ => ih (v j) (Nat.le_of_lt_succ (lt_of_lt_of_le (hv j) hw))
    apply le_of_mul_le_mul_left _ hn
    rw [hc]
    exact hl.trans (add_le_add le_rfl hs)

theorem class_endpoint (c : ℝ) :
    -(1-c)*c + (1-c^2) = 1-c := by ring

theorem shc_argument (x : ℝ) (hx : -1 ≤ x) (hz : x ≤ 0) :
    (1+x)^2 ≤ 1-x^2 := by
  have hp := mul_nonpos_of_nonpos_of_nonneg hz (show 0 ≤ 1+x by linarith)
  linarith

theorem edge_numbers : 4*5 = 20 ∧ 20-5 = 15 := by decide

theorem vertex_numbers : 4*(24-1)-4*5 = 72 ∧ 72-23 = 49 := by decide

theorem animal_denominators (k h : ℕ) :
    (k+1)^(k+1) * h = ((k+1)^k * (k+1))*h := by rw [pow_succ]

/-- (2 n+1)! q^(2 n) times shc(p/q) truncated after degree 2 n. -/
def partialShc (p q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+3)*(2*n+2)*q^2*partialShc p q n + p^(2*n+2)

def scaleShc (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*n+3)*(2*n+2)*q^2*scaleShc q n

set_option maxRecDepth 4096

theorem edge_path : 15 * scaleShc 500 12 < partialShc 2507 500 12 := by decide

theorem vertex_path : 49 * scaleShc 2 12 < partialShc 13 2 12 := by decide

theorem edge_animals :
    15^15 * scaleShc 5 12 < 14^14 * partialShc 31 5 12 := by decide

theorem vertex_animals :
    49^49 * scaleShc 100 12 < 48^48 * partialShc 761 100 12 := by decide

theorem eight : 1000000 * scaleShc 1 12 < 5368 * partialShc 8 1 12 := by decide

end UnifiedTheory.Audit.WilsonMixedFaceProducts
