/-
Finite comparisons in WILSON_LOG_STRIP.md and WILSON_TRANSFER_AUDIT.md.
The Gibbs coupling, repeated Wilson probabilities and their identification
with operators are inputs. No physical mass is assumed or computed here.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
namespace UnifiedTheory.Audit.WilsonLogStrip

/-- (11.3) with the identity comparison and zero error, on the excited line. -/
theorem lower_does_not_give_upper (x y : ℝ) (h : x < y) :
    (∀ a : ℝ, x * a ^ 2 ≤ y * a ^ 2) ∧ ¬ (∀ a : ℝ, y * a ^ 2 ≤ x * a ^ 2) := by
  refine ⟨fun a => mul_le_mul_of_nonneg_right h.le (sq_nonneg a), ?_⟩
  intro hh
  have hz := hh 1
  norm_num at hz
  exact h.not_ge hz

theorem summable_cost_can_use_margin (r : ℝ) (k : ℕ) :
    (1 - r ^ (k + 1)) - (1 - r ^ k) = (1 - r) * r ^ k := by
  rw [pow_succ]
  ring

theorem off_diagonal_obstruction (r : ℝ) (h : r ≠ 0) :
    2 * r * 1 * (-r) < 0 := by
  nlinarith [sq_pos_of_ne_zero h]

/-- The local field has length t and projection p along the staple sum H.
    Its displacement from that sum has length at most two. -/
theorem direction_bound {H t p : ℝ} (hh : 39 / 10 ≤ H)
    (hs : t ^ 2 + H ^ 2 - 2 * H * p ≤ 4) :
    17 / 20 * t ≤ p := by
  by_contra! hp
  have hH : (39 / 10 : ℝ) ^ 2 ≤ H ^ 2 := by nlinarith
  have ha := mul_lt_mul_of_pos_left hp (show 0 < H by linarith)
  nlinarith [sq_nonneg (t - (17 / 20) * H)]

theorem alignment_tail {a c d : ℝ} (ha : 17 / 20 ≤ a) (hc : c ≤ 2 / 5)
    (hd : a - c ≤ d) : 81 / 800 ≤ d ^ 2 / 2 := by
  have : 9 / 20 ≤ d := by linarith
  nlinarith

theorem tilt_rate {t : ℝ} (ht : 600 ≤ t) :
    t + 45 / 4 ≤ (81 / 80 : ℝ) ^ 2 * t := by linarith

theorem interior_field {H l r : ℝ} (hh : 39 / 10 ≤ H)
    (hl : 3 / 10 ≤ l) (hr : 3 / 10 ≤ r) :
    81 / 80 ≤ (9 / 40) * (H + l + r) := by linarith

theorem end_field {H l r : ℝ} (hh : 39 / 10 ≤ H)
    (hl : -1 ≤ l) (hr : 3 / 10 ≤ r) :
    81 / 80 ≤ (1 / 3) * (H + l + r) := by linarith

def barrier (z τ : ℝ) := 2 * z + 8 * τ

theorem interior_barrier {z : ℝ} (hz : 0 ≤ z) {τ : ℝ} (ht : 0 ≤ τ) :
    (9 / 40) * (barrier (1 / 3 * z) τ + barrier (4 * z) τ) + 4 * τ ≤
      barrier z τ := by
  unfold barrier
  linarith

theorem end_barrier {z τ : ℝ} (ht : 0 ≤ τ) :
    (1 / 3) * barrier (3 * z) τ + 2 * τ ≤ barrier z τ := by
  unfold barrier
  linarith

theorem maximum_interior {d l r x a b τ M : ℝ} (h : d ≤ 9 / 40 * (l + r) + 4 * τ)
    (hs : 9 / 40 * (a + b) + 4 * τ ≤ x) (he : M = d - x)
    (hl : l - a ≤ M) (hr : r - b ≤ M) : M ≤ 0 := by linarith

theorem maximum_left {d r x b τ M : ℝ} (h : d ≤ 1 / 3 * r + 2 * τ)
    (hs : 1 / 3 * b + 2 * τ ≤ x) (he : M = d - x)
    (hr : r - b ≤ M) : M ≤ 0 := by linarith

/-- The full bad contribution is controlled directly. Only the good
    conditional means enter the upper bound. -/
theorem good_bad_split {full good bad l r a c δ ε : ℝ}
    (h : full = good + bad) (hb : bad ≤ ε)
    (hg : good ≤ a + δ) (hp : 2 * a ≤ l + r)
    (hl : l ≤ c) (hr : r ≤ c) : full ≤ c + (δ + ε) := by linarith

section Comparisons

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F]

theorem pair_cost [InnerProductSpace ℝ F] (p q : F) :
    2 * ⟪p, q⟫ ≤ ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  have h := sq_nonneg ‖p - q‖
  rw [norm_sub_sq_real] at h
  linarith

theorem invisible_bound (P : E → E) (U : E → F) (ε : ℝ)
    (h : ∀ x : E, ⟪x, P x⟫ ≤ ‖U x‖ ^ 2 + ε * ‖x‖ ^ 2)
    (x : E) (hx : U x = 0) : ⟪x, P x⟫ ≤ ε * ‖x‖ ^ 2 := by
  simpa [hx] using h x

theorem band_survival (P : E → E) (U : E → F) (ε w : ℝ)
    (h : ∀ x : E, ⟪x, P x⟫ ≤ ‖U x‖ ^ 2 + ε * ‖x‖ ^ 2)
    (x : E) (hx : w * ‖x‖ ^ 2 ≤ ⟪x, P x⟫) :
    (w - ε) * ‖x‖ ^ 2 ≤ ‖U x‖ ^ 2 := by
  linarith [h x]

/-- Insert a contraction on both sides of the comparison. -/
theorem sandwich (P A : E → E) (U : E → F) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ x : E, ⟪x, P x⟫ ≤ ‖U x‖ ^ 2 + ε * ‖x‖ ^ 2)
    (ha : ∀ x : E, ‖A x‖ ≤ ‖x‖) (x : E) :
    ⟪A x, P (A x)⟫ ≤ ‖U (A x)‖ ^ 2 + ε * ‖x‖ ^ 2 := by
  have hs : ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [ha x, norm_nonneg (A x)]
  exact (h (A x)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs he))

end Comparisons

theorem transfer_back {q ρ ε : ℝ} (s h : ℕ) (hq : 0 ≤ q)
    (hu : q ≤ 1) (he : 0 ≤ ε) (hr : q ^ s * (q ^ h - ε) ≤ ρ) :
    q ^ (s + h) ≤ ρ + ε := by
  have ht : q ^ s ≤ 1 := pow_le_one₀ hq hu
  rw [pow_add]
  nlinarith [mul_le_mul_of_nonneg_right ht he]

end UnifiedTheory.Audit.WilsonLogStrip
