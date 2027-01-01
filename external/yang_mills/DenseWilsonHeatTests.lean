import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic

/-! The form test on a dense prepared space, and the scalar comparison
for a deleted-link observer. The Wilson density argument uses separate
complex analysis on a finite lattice. -/

namespace DenseWilsonHeatTests

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dense_heat_form {S : Type*} (prepare : S → E)
    (full : DenseRange prepare) (transfer : E →L[ℝ] E) (q : ℝ) :
    (∀ source, ⟪prepare source, transfer (prepare source)⟫ ≤
        q * ‖prepare source‖ ^ 2) ↔
    ∀ state, ⟪state, transfer state⟫ ≤ q * ‖state‖ ^ 2 := by
  constructor
  · intro test state
    have closed : IsClosed {x : E | ⟪x, transfer x⟫ ≤ q * ‖x‖ ^ 2} :=
      isClosed_le (continuous_id.inner transfer.continuous)
        (continuous_const.mul (continuous_norm.pow 2))
    exact full.induction_on (p := fun x => ⟪x, transfer x⟫ ≤ q * ‖x‖ ^ 2)
      state closed test
  · intro bound source
    exact bound (prepare source)

private theorem terminal_increment (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (n : ℝ) * x ^ n * (1 - x) ≤ 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ ((n : ℝ) + 1) * x ^ n * (1 - x) ^ 2 := by positivity
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, h]

/-- The loss from an omitted component is small relative to the true edge
loss, even when the edge approaches one. -/
theorem edge_increment_ratio (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (n : ℝ) * r ^ n * (1 - r ^ 2) ≤ 2 * (1 - r ^ n) := by
  have h := terminal_increment r hr n
  have sq : 0 ≤ (n : ℝ) * r ^ n * (1 - r) ^ 2 := by positivity
  linarith only [h, sq]

private theorem power_loss (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) :
    1 - x ^ n ≤ (n : ℝ) * (1 - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 ≤ (1 - x ^ n) * (1 - x) :=
      mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx hx')) (sub_nonneg.mpr hx')
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, h]

theorem prepared_loss (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (k n : ℕ) :
    ((k : ℝ) + n) * x ^ k * (1 - x ^ n) ≤ n := by
  have a := mul_le_mul_of_nonneg_left (power_loss x hx hx' n)
    (show 0 ≤ (k : ℝ) * x ^ k by positivity)
  have b := mul_le_mul_of_nonneg_left (terminal_increment x hx k)
    (show 0 ≤ (n : ℝ) by positivity)
  have d : 0 ≤ (n : ℝ) * x ^ k * x ^ n := by positivity
  linarith only [a, b, d]

end DenseWilsonHeatTests
