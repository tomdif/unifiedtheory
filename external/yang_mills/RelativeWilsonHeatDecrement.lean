import Mathlib.Tactic

/-! The spectral comparison for moving both endpoint observations outwards
by one tick. It remains valid at a zero-energy atom. -/

namespace RelativeWilsonHeatDecrement

private theorem terminal_increment (x : ℝ) (hx : 0 ≤ x) (t : ℕ) :
    (t : ℝ) * x^t * (1-x) ≤ 1-x^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp : 0 ≤ x^t := pow_nonneg hx _
    have ht : 0 ≤ (t : ℝ) + 1 := by positivity
    have loss : 0 ≤ ((t : ℝ)+1) * x^t * (1-x)^2 := by positivity
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, loss]

theorem two_more_ticks (x : ℝ) (hx : 0 ≤ x) (t : ℕ) :
    (t : ℝ) * (1-x^(t+2)) ≤ ((t : ℝ)+2) * (1-x^t) := by
  have extra : 0 ≤ (t : ℝ) * x^t * (1-x)^2 := by positivity
  rw [pow_add]
  linarith only [terminal_increment x hx t, extra]

theorem relative_loss (x : ℝ) (hx : 0 ≤ x) {t : ℕ} (ht : 0 < t) :
    1-x^(t+2) ≤ (1+2/(t : ℝ)) * (1-x^t) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h := two_more_ticks x hx t
  field_simp [ht'.ne']
  nlinarith only [h]

end RelativeWilsonHeatDecrement
