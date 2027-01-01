/- A quantitative audit of repeated finite-block comparison factors.
Strict contraction at every step need not force decay when the guaranteed
losses are summable. This is a counterexample for the bound-propagation rule,
not a claim about the spectrum or correlations of Yang--Mills theory. -/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.ResponseLossIteration
noncomputable section
open scoped BigOperators
open Filter

/-- The envelope obtained when the j-th guaranteed loss is r^(j+1). -/
def envelope (r : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - r ^ (j + 1))

theorem envelope_succ (r : ℝ) (k : ℕ) :
    envelope r (k + 1) = envelope r k * (1 - r ^ (k + 1)) := by
  exact Finset.prod_range_succ _ _

theorem envelope_nonneg (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    0 ≤ envelope r k := by
  apply Finset.prod_nonneg
  intro j _
  exact sub_nonneg.mpr (pow_le_one₀ hr hr1)

/-- The total guaranteed loss controls how far this product can fall. -/
theorem envelope_lower_sum (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    1 - ∑ j ∈ Finset.range k, r ^ (j + 1) ≤ envelope r k := by
  induction k with
  | zero => simp [envelope]
  | succ k ih =>
    rw [envelope_succ, Finset.sum_range_succ]
    have hq : 0 ≤ 1 - r ^ (k + 1) := sub_nonneg.mpr (pow_le_one₀ hr hr1)
    have h := mul_le_mul_of_nonneg_right ih hq
    have hs : 0 ≤ ∑ j ∈ Finset.range k, r ^ (j + 1) :=
      Finset.sum_nonneg (fun _ _ => pow_nonneg hr _)
    nlinarith [mul_nonneg hs (pow_nonneg hr (k + 1))]

theorem loss_sum_bound (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, r ^ (j + 1)) ≤ r / (1 - r) := by
  have he := geom_sum_mul_neg r k
  have hs : (∑ j ∈ Finset.range k, r ^ (j + 1)) =
      (∑ j ∈ Finset.range k, r ^ j) * r := by
    simp_rw [pow_succ]
    exact (Finset.sum_mul _ _ _).symm
  apply (le_div_iff₀ (by linarith : 0 < 1 - r)).mpr
  rw [hs]
  nlinarith [mul_nonneg hr (pow_nonneg hr k)]

/-- A positive floor for every depth, even though each factor is below one. -/
theorem envelope_positive_floor (r : ℝ) (hr : 0 ≤ r) (hr4 : r ≤ 1 / 4) (k : ℕ) :
    (2 / 3 : ℝ) ≤ envelope r k := by
  have h1 : r < 1 := by linarith
  have hs := loss_sum_bound r hr h1 k
  have hb : r / (1 - r) ≤ (1 / 3 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - r)).mpr
    linarith
  have he := envelope_lower_sum r hr h1.le k
  linarith

theorem envelope_not_tendsto_zero (r : ℝ) (hr : 0 ≤ r) (hr4 : r ≤ 1 / 4) :
    ¬Tendsto (envelope r) atTop (nhds 0) := by
  intro h
  have hz : (2 / 3 : ℝ) ≤ 0 :=
    ge_of_tendsto h (Eventually.of_forall (envelope_positive_floor r hr hr4))
  norm_num at hz

/-- A genuine strictly contracting recurrence with no decay to zero. -/
theorem strict_step (r : ℝ) (hr : 0 < r) (hr4 : r ≤ 1 / 4) (k : ℕ) :
    envelope r (k + 1) < envelope r k := by
  have hp : 0 < envelope r k := lt_of_lt_of_le (by norm_num)
    (envelope_positive_floor r hr.le hr4 k)
  rw [envelope_succ]
  nlinarith [mul_pos hp (pow_pos hr (k + 1))]

/-- Exact exponential form of the same recurrence: block cost c*(k+1). -/
theorem exponential_cost_step (c : ℝ) (k : ℕ) :
    envelope (Real.exp (-c)) (k + 1) = envelope (Real.exp (-c)) k *
      (1 - Real.exp (-(c * (k + 1 : ℕ)))) := by
  rw [envelope_succ, ← Real.exp_nat_mul]
  congr 3
  push_cast
  ring

/-- The actual Wilson block-comparison cost, evaluated on the explicit
schedule of block sizes k+1, gives such a nonvanishing upper envelope.
This schedule is a scalar test of the estimates, not a constructed YM law. -/
theorem wilson_cost_envelope_not_vanishing (β : ℝ) (hβ : Real.log 4 ≤ 24 * |β|) :
    ¬Tendsto (envelope (Real.exp (-(24 * |β|)))) atTop (nhds 0) := by
  apply envelope_not_tendsto_zero _ (Real.exp_pos _).le
  calc
    Real.exp (-(24 * |β|)) ≤ Real.exp (-Real.log 4) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

end
end UnifiedTheory.Clay.YangMills.ResponseLossIteration
