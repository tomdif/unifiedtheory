import Mathlib

/-! Real inequalities for the time-cover step in the interbox Wilson estimate. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.InterboxThermalCovers

open Filter Topology

/-- A geometric bound on adjacent dyadic-cover errors controls the difference
from the infinite-time pressure on the same fixed spatial regulator. -/
theorem pressure_limit_of_cover_errors (pressure : ℕ → ℝ) (vacuum budget : ℝ)
    (hbudget : 0 ≤ budget) (hlim : Tendsto pressure atTop (𝓝 vacuum))
    (hstep : ∀ k, |pressure (k+1) - pressure k| ≤ budget * (1/2 : ℝ)^(k+1)) :
    |vacuum - pressure 0| ≤ budget := by
  have sum_bound (n : ℕ) : |pressure n - pressure 0| ≤ budget * (1 - (1/2 : ℝ)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ |pressure (n+1) - pressure n| + |pressure n - pressure 0| :=
          abs_sub_le _ _ _
        _ ≤ budget * (1/2 : ℝ)^(n+1) + budget * (1 - (1/2 : ℝ)^n) :=
          add_le_add (hstep n) ih
        _ = _ := by rw [pow_succ]; ring
  apply le_of_tendsto' ((hlim.sub tendsto_const_nhds).abs)
  intro n
  calc
    _ ≤ _ := sum_bound n
    _ ≤ budget := by
      have hpow : 0 ≤ (1/2 : ℝ)^n := by positivity
      nlinarith [mul_nonneg hbudget hpow]

/-- The three-cover curvature of the homogeneous action differs from the
second difference of overlap costs by precisely the reference curvature. -/
theorem overlap_curvature (full reference : ℕ → ℝ) (n : ℕ) :
    let D := fun j => reference j - full j
    full n + full (3*n) - 2*full (2*n) =
      (reference n + reference (3*n) - 2*reference (2*n)) +
      (2*D (2*n) - D n - D (3*n)) := by
  dsimp
  ring

/-- Positive band weight forces a lower bound on three-cover relative
variance once the quarter-source estimate is inserted. -/
theorem band_forces_curvature (weight price variance : ℝ)
    (hw : 0 ≤ weight) (hp : 0 < price) (hv : 0 ≤ variance)
    (hband : weight ≤ price * Real.sqrt variance) :
    (weight / price)^2 ≤ variance := by
  have hdiv : weight / price ≤ Real.sqrt variance := by
    apply (div_le_iff₀ hp).2
    simpa [mul_comm] using hband
  calc
    _ ≤ (Real.sqrt variance)^2 :=
      pow_le_pow_left₀ (div_nonneg hw hp.le) hdiv 2
    _ = _ := Real.sq_sqrt hv

end UnifiedTheory.Clay.YangMills.InterboxThermalCovers
