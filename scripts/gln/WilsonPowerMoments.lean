import Mathlib

/-!
From the Clebsch–Gordan step for monomials to the Wilson exponential recurrence.
-/

noncomputable section
namespace WilsonGln

structure Moments (a : ℕ → ℕ → ℝ) : Prop where
  base (n : ℕ) : a 0 n = if n = 0 then 1 else 0
  first (k : ℕ) : a (k+1) 0 = a k 1
  split (k n : ℕ) : 2 * (n+2 : ℝ) * a (k+1) (n+1) =
    (n+1 : ℝ) * a k n + (n+3 : ℝ) * a k (n+2)

namespace Moments

variable {a : ℕ → ℕ → ℝ} (h : Moments a)
include h

theorem nonneg (k n : ℕ) : 0 ≤ a k n := by
  induction k generalizing n with
  | zero => rw [h.base]; split <;> norm_num
  | succ k ih =>
    cases n with
    | zero => rw [h.first]; exact ih _
    | succ n =>
      apply nonneg_of_mul_nonneg_right _ (by positivity : (0:ℝ) < 2 * (n+2:ℝ))
      rw [h.split]
      exact add_nonneg (mul_nonneg (by positivity) (ih _)) (mul_nonneg (by positivity) (ih _))

/-- A polynomial form of radial integration by parts. -/
theorem ward (k n : ℕ) : (k+1 : ℝ) * (a k n - a k (n+2)) =
    2 * (n+2 : ℝ) * a (k+1) (n+1) := by
  induction k generalizing n with
  | zero =>
    rw [h.split, h.base, h.base]
    cases n <;> simp
  | succ k ih =>
    have upper (j : ℕ) : (k+1 : ℝ) * (a (k+1) (j+1) - a k (j+2)) =
        (j+1 : ℝ) * a (k+1) (j+1) := by
      apply mul_left_cancel₀ (by positivity : 2 * (j+2:ℝ) ≠ 0)
      linear_combination ((k:ℝ)+1) * (h.split k j) + ((j:ℝ)+1) * (ih j)
    have lower (j : ℕ) : (k+1 : ℝ) * (a k j - a (k+1) (j+1)) =
        (j+3 : ℝ) * a (k+1) (j+1) := by
      linear_combination (ih j) - (upper j)
    have left (j : ℕ) : (k+1 : ℝ) * (a (k+1) j - a k (j+1)) =
        (j:ℝ) * a (k+1) j := by
      cases j with
      | zero => simp [h.first]
      | succ j => simpa using upper j
    have l := lower (n+1)
    push_cast at l ⊢
    linear_combination (left n) + l - (h.split (k+1) n)

theorem seriesNonneg {b : ℝ} {w : ℕ → ℝ} (hb : 0 ≤ b)
    (s : ∀ n, HasSum (fun k : ℕ => (b^k / k.factorial) * a k n) (w n)) (n : ℕ) :
    0 ≤ w n := by
  rw [← (s n).tsum_eq]
  exact tsum_nonneg fun k => mul_nonneg (by positivity) (h.nonneg k n)

theorem seriesStep {b : ℝ} {w : ℕ → ℝ}
    (s : ∀ n, HasSum (fun k : ℕ => (b^k / k.factorial) * a k n) (w n)) (n : ℕ) :
    b * (w n - w (n+2)) = 2 * (n+2 : ℝ) * w (n+1) := by
  have u := (hasSum_nat_add_iff' 1).mpr (s (n+1))
  simp only [Finset.sum_range_one, h.base, Nat.succ_ne_zero, ite_false, mul_zero, sub_zero] at u
  apply (((s n).sub (s (n+2))).mul_left b).unique
  refine (u.mul_left (2 * (n+2:ℝ))).congr_fun ?_
  intro k
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  linear_combination b^k * b * (h.ward k n)

end Moments
end WilsonGln

