/-
Algebra and finite telescoping for the spatial moment and three-reading
tests accompanying SpatialMomentumKurtosisOfTheEmptyWilsonSlab.txt.
The derivative theorem explicitly assumes the derivative of the tilted
mean. These statements concern real-number algebra and calculus;
they do not establish the Wilson moment law or a continuum mass gap.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonSpatialKurtosis

open scoped BigOperators

/-- The moment substitution separates the normalized fourth-moment excess
into a relative variance and the inverse time-mean term. -/
theorem moment_kurtosis_identity (t μ e2 p2 p4 : ℝ)
    (ht : t ≠ 0) (hμ : μ ≠ 0)
    (hp2 : p2 = μ / t) (hp4 : p4 = 3 * (e2 / t ^ 2 + μ / t ^ 3)) :
    p4 / (3 * p2 ^ 2) - 1 =
      (e2 - μ ^ 2) / μ ^ 2 + 1 / (t * μ) := by
  rw [hp2, hp4]
  field_simp [ht, hμ]
  ring

/-- Three strictly decreasing readings yield the exact adjacent curvature.
Positivity of the readings themselves is not needed for this identity. -/
theorem three_reading_curvature_identity (C0 C1 C2 : ℝ)
    (h21 : C2 < C1) (h10 : C1 < C0) :
    C1 / (C1 - C2) - C0 / (C0 - C1) =
      (C0 * C2 - C1 ^ 2) / ((C0 - C1) * (C1 - C2)) := by
  have h01 : C0 - C1 ≠ 0 := ne_of_gt (sub_pos.mpr h10)
  have h12 : C1 - C2 ≠ 0 := ne_of_gt (sub_pos.mpr h21)
  field_simp [h01, h12]
  ring

/-- Summing the adjacent three-reading curvatures leaves only the two
endpoint inverse drops. Only the displayed finite range must decrease. -/
theorem finite_curvature_telescope (C : ℕ → ℝ) (n : ℕ)
    (hdec : ∀ j ≤ n, C (j + 1) < C j) :
    (∑ j ∈ Finset.range n,
      (C j * C (j + 2) - C (j + 1) ^ 2) /
        ((C j - C (j + 1)) * (C (j + 1) - C (j + 2)))) =
      C n / (C n - C (n + 1)) - C 0 / (C 0 - C 1) := by
  calc
    _ = ∑ j ∈ Finset.range n,
        (C (j + 1) / (C (j + 1) - C (j + 2)) -
          C j / (C j - C (j + 1))) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      exact (three_reading_curvature_identity (C j) (C (j + 1)) (C (j + 2))
        (hdec (j + 1) (Nat.succ_le_of_lt hjn))
        (hdec j (Nat.le_of_lt hjn))).symm
    _ = _ := Finset.sum_range_sub (fun j => C j / (C j - C (j + 1))) n

/-- If the tilted mean has derivative minus its variance, then t times
the moment kurtosis is the derivative of t divided by that mean.
The differentiability and variance identity are hypotheses, not dynamics
proved in this file. -/
theorem hasDerivAt_time_over_mean (μ : ℝ → ℝ) (t e2 p2 p4 : ℝ)
    (ht : t ≠ 0) (hμ : μ t ≠ 0)
    (hderiv : HasDerivAt μ ((μ t) ^ 2 - e2) t)
    (hp2 : p2 = μ t / t)
    (hp4 : p4 = 3 * (e2 / t ^ 2 + μ t / t ^ 3)) :
    HasDerivAt (fun x => x / μ x) (t * (p4 / (3 * p2 ^ 2) - 1)) t := by
  have hcoef : (1 * μ t - t * ((μ t) ^ 2 - e2)) / (μ t) ^ 2 =
      t * (p4 / (3 * p2 ^ 2) - 1) := by
    rw [moment_kurtosis_identity t (μ t) e2 p2 p4 ht hμ hp2 hp4]
    field_simp [ht, hμ]
    ring
  have hquot := (hasDerivAt_id' t).fun_div hderiv hμ
  rw [hcoef] at hquot
  exact hquot

end UnifiedTheory.Clay.YangMills.WilsonSpatialKurtosis
