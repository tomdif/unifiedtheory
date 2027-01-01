/-
Arithmetic and descent in WILSON_OPEN_BENDS.md. The input resolution is
the local Haar move with the charge to the surviving nodes. The analytic
identity and the interpretation of the graph are separate.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section

namespace UnifiedTheory.Audit.WilsonOpenBends

/-- At most four common directions. If either endpoint has degree two,
at most two common directions. One common node is the eliminated node. -/
theorem possible_rises {m d a b : ℕ} (hd : m ≤ 4) (hc : 1 ≤ m)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc' : a + b > 0 → m ≤ 2)
    (ht : d ≤ m - 1 + a + b) : d ≤ 3 := by omega

/-- Count factors in twenty-fourths of a power of two. -/
theorem pure_charge {d : ℕ} (hd : d ≤ 3) : 2 * d + 2 ≤ 8 := by omega

theorem high_charge {d : ℕ} (hd : d ≤ 3) : 3 * d + 3 ≤ 12 := by omega

theorem pure_allowance {r : ℝ} (hr : r ^ 24 = 2) : (r ^ 6) ^ 4 = 2 := by
  rw [← pow_mul]
  exact hr

theorem high_allowance {r : ℝ} (hr : r ^ 24 = 2) : (r ^ 12) ^ 4 = 4 := by
  calc
    (r ^ 12) ^ 4 = (r ^ 24) ^ 2 := by ring
    _ = 4 := by rw [hr]; norm_num

/-- A lower bound sufficient for the square root of the high pair price. -/
theorem pair_price : (799 : ℝ) / 1000 ≤ Real.exp (-(212 : ℝ) / 1000) := by
  let y : ℝ := -(106 : ℝ) / 1000
  have he := Real.add_one_le_exp y
  have hy : 0 ≤ y+1 := by unfold y; norm_num
  rw [show -(212 : ℝ) / 1000 = y+y by unfold y; norm_num, Real.exp_add]
  exact le_trans (show (799 : ℝ) / 1000 ≤ (y+1)*(y+1) by unfold y; norm_num)
    (mul_self_le_mul_self hy he)

theorem pair_constant :
    (4 : ℝ) ≤ 3 * ((799 : ℝ) / 1000) ^ 4 * (3 / 2) ^ 3 := by norm_num

/-- b is the price of a high node, and w^4 the face factor allocated
to the fourth power of a single vertex. -/
theorem high_margin {d b w : ℝ} (hd : 3 ≤ d)
    (hb : 799 / 1000 ≤ b) (hw : (3 / 2) ^ 3 ≤ w ^ 4) :
    4 ≤ d * (b*w) ^ 4 := by
  rw [mul_pow, ← mul_assoc]
  refine pair_constant.trans ?_
  have hb' : 0 ≤ b := by linarith
  have hd' : 0 ≤ d := by linarith
  have h : ((799 : ℝ)/1000)^4 ≤ b^4 := pow_le_pow_left₀ (by norm_num) hb 4
  exact mul_le_mul (mul_le_mul hd h (by positivity) hd') hw (by positivity) (by positivity)

/-- Unified step. N is the charge available before removing the node.
K includes its own discount and every price increase that the move causes. -/
theorem trade {r a b : ℝ} {k n : ℕ} (hr : 1 ≤ r) (ha : 0 ≤ a)
    (hk : k ≤ n) (hab : a * r ^ n ≤ b) :
    a * r ^ k ≤ b :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hk) ha).trans hab

/-- Conditional induction on the number of nonisolated nodes. -/
theorem descend {G : Type*} (size : G → ℕ) (v price : G → ℝ)
    (step : ∀ g : G, v g ≤ price g ∨ ∃ g' : G, size g' < size g ∧
      ∃ c : ℝ, 0 ≤ c ∧ v g = c * v g' ∧ c * price g' ≤ price g)
    (g : G) : v g ≤ price g := by
  suffices h : ∀ n : ℕ, ∀ x : G, size x ≤ n → v x ≤ price x from h _ _ le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    rcases step x with h | ⟨y, hy, _⟩
    · exact h
    · omega
  | succ n ih =>
    intro x hx
    rcases step x with h | ⟨y, hy, c, hc, he, hb⟩
    · exact h
    · rw [he]
      exact (mul_le_mul_of_nonneg_left (ih y (by omega)) hc).trans hb

/-- Upward integer envelopes for the two discount factors. -/
theorem pure_rounding :
    2 * (34006656023022862 : ℕ)^12 < (2^55)^12 ∧
    (2^55)^12 ≤ 2 * (34006656023022863 : ℕ)^12 := by decide

theorem high_rounding :
    2 * (33038552538190364 : ℕ)^8 < (2^55)^8 ∧
    (2^55)^8 ≤ 2 * (33038552538190365 : ℕ)^8 := by decide

end UnifiedTheory.Audit.WilsonOpenBends
