import Mathlib

namespace YangMillsMassGap.IncrementExchangeAndTimePrediction

/-- A Wilson midpoint exchange copies the later increment to the left
and conjugates the earlier one. No commutativity assumption is used. -/
theorem exchange_increments {G : Type*} [Group G] (y x z : G) :
    y⁻¹ * (y * x⁻¹ * z) = x⁻¹ * z ∧
    (y * x⁻¹ * z)⁻¹ * z =
      (x⁻¹ * z)⁻¹ * (y⁻¹ * x) * (x⁻¹ * z) := by constructor <;> group

/-- The variance remaining after the best linear prediction from two
cuts in a transfer spectral fiber, including both optimal coefficients. -/
theorem two_cut_prediction (u v l r : ℝ) (hu : 0 ≤ u) (hua : u < 1)
    (hv : 0 ≤ v) (hva : v < 1) :
    let d := 1-(u*v)^2
    let l₀ := u*(1-v^2)/d
    let r₀ := v*(1-u^2)/d
    1 - 2*(l*u+r*v) + l^2 + r^2 + 2*l*r*u*v =
        (1-u^2)*(1-v^2)/d + ((l-l₀)+u*v*(r-r₀))^2 + d*(r-r₀)^2 := by
  dsimp only
  have huv : u*v < 1 := calc
    u*v ≤ 1*v := mul_le_mul_of_nonneg_right hua.le hv
    _ < 1 := by simpa using hva
  have hn : 1-(u*v)^2 ≠ 0 := by
    have hp := mul_pos (sub_pos.mpr huv) (by positivity : 0 < 1+u*v)
    nlinarith
  generalize hd : 1-(u*v)^2 = D at hn ⊢
  field_simp [hn]
  rw [← hd]
  ring

/-- The squared triangle estimate in the short word of stationary
local transformations, after splitting at inverse squared word length. -/
theorem word_cost (lo hi d : ℝ) (h : d ≤ Real.sqrt 32 * lo + 2 * hi)
    (hd : 0 ≤ d) :
    d^2 ≤ 36*(lo^2 + hi^2) := by
  have hs : Real.sqrt 32 ^ 2 = (32 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc := sq_nonneg (2*lo-Real.sqrt 32*hi)
  have hh := mul_self_le_mul_self hd h
  nlinarith [show (Real.sqrt 32*lo+2*hi)^2 + (2*lo-Real.sqrt 32*hi)^2 =
      36*(lo^2+hi^2) by linear_combination (lo^2+hi^2)*hs]

end YangMillsMassGap.IncrementExchangeAndTimePrediction

#print axioms YangMillsMassGap.IncrementExchangeAndTimePrediction.exchange_increments
#print axioms YangMillsMassGap.IncrementExchangeAndTimePrediction.two_cut_prediction
#print axioms YangMillsMassGap.IncrementExchangeAndTimePrediction.word_cost
