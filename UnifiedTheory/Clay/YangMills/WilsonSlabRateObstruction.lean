/-
The existing Wilson minorization bound loses its contraction after continuum
scaling, even when one iterates over a fixed physical time interval. This is a
statement about that proved upper bound, NOT about the true transfer norm or
the existence of a Yang--Mills mass gap.

On a spatial unit torus with spacing 1/(n+1), one physical unit of time has
n+1 transfer steps. For every coupling sequence eventually at least one, the
available cap (1-exp(-24*beta*(n+1)^3))^(n+1) tends to one. Thus batching the
current minorization estimate cannot supply a uniform physical contraction.
-/
import UnifiedTheory.Clay.YangMills.WilsonSlabContraction
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonSlabRateObstruction
noncomputable section
open Filter WilsonTimeSlab
open scoped Topology

/-- The improvement from iterating a cap is at most the number of steps times
its one-step improvement. -/
theorem iterated_defect_le (q : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    1 - q ^ k ≤ (k : ℝ) * (1 - q) := by
  have h := one_add_mul_sub_le_pow (a := q) (by linarith : -1 ≤ q) k
  nlinarith

/-- Necessary clock budget for this particular cap to reach a target below 1.
It is not a lower bound on the actual operator's contraction. -/
theorem clock_budget_needed (A q : ℝ) (hA : 0 ≤ A) (k : ℕ)
    (hcap : (1 - Real.exp (-A)) ^ k ≤ q) :
    1 - q ≤ (k : ℝ) * Real.exp (-A) := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA)
  have h := iterated_defect_le (1 - Real.exp (-A)) (by linarith) k
  simp only [sub_sub_cancel] at h
  linarith

def physicalSlabCap (beta : ℕ → ℝ) (n : ℕ) : ℝ :=
  WilsonSlabContraction.ratioCap (n+1) (beta n) ^ (n+1)

theorem physical_slab_cap_tendsto_one (beta : ℕ → ℝ)
    (hbeta : ∀ᶠ n in atTop, 1 ≤ beta n) :
    Tendsto (physicalSlabCap beta) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)+1) * Real.exp (-((n : ℝ)+1)))
      atTop (𝓝 0) := by
    simpa only [pow_one] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ => 1 - ((n : ℝ)+1) * Real.exp (-((n : ℝ)+1)))
    (h := fun _ : ℕ => (1 : ℝ))
    (by simpa only [sub_zero] using tendsto_const_nhds.sub ht) tendsto_const_nhds
  · filter_upwards [hbeta] with n hb
    have hb0 : 0 ≤ beta n := by linarith
    have hx : 1 ≤ (n : ℝ)+1 := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hc : (Fintype.card (SpatialVertex (n+1)) : ℝ) = ((n : ℝ)+1)^3 := by
      simp [SpatialVertex, ZMod.card]
    have hpow : (n : ℝ)+1 ≤ ((n : ℝ)+1)^3 := by
      nlinarith [sq_nonneg (n : ℝ)]
    have ha : (n : ℝ)+1 ≤ 24 * beta n * ((n : ℝ)+1)^3 := by
      nlinarith [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ ((n : ℝ)+1)^3)]
    have he : Real.exp (-(24 * beta n * ((n : ℝ)+1)^3)) ≤
        Real.exp (-((n : ℝ)+1)) := Real.exp_le_exp.mpr (neg_le_neg ha)
    have hd := iterated_defect_le _
      (WilsonSlabContraction.ratioCap_nonneg (n+1) (beta n) hb0) (n+1)
    rw [WilsonSlabContraction.ratioCap, hc] at hd
    simp only [sub_sub_cancel, Nat.cast_add, Nat.cast_one] at hd
    change 1 - _ ≤ WilsonSlabContraction.ratioCap (n+1) (beta n) ^ (n+1)
    unfold WilsonSlabContraction.ratioCap
    rw [hc]
    nlinarith [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n : ℝ)+1)]
  · filter_upwards [hbeta] with n hb
    exact pow_le_one₀ (WilsonSlabContraction.ratioCap_nonneg (n+1) (beta n) (by linarith))
      (WilsonSlabContraction.ratioCap_lt_one (n+1) (beta n)).le

/-- No fixed cap below one follows by this batching, even eventually along
the cutoff sequence. The true norm may be strictly smaller. -/
theorem no_uniform_physical_slab_cap (beta : ℕ → ℝ)
    (hbeta : ∀ᶠ n in atTop, 1 ≤ beta n) (q : ℝ) (hq : q < 1) :
    ¬ ∀ᶠ n in atTop, physicalSlabCap beta n ≤ q := by
  intro h
  have he := le_of_tendsto (physical_slab_cap_tendsto_one beta hbeta) h
  linarith

end
end UnifiedTheory.Clay.YangMills.WilsonSlabRateObstruction
