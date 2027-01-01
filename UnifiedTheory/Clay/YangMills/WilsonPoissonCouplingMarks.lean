/-
Finite-face marking algebra from
external/yang_mills/PoissonCouplingChangeAndWilsonMarkConnectivity.txt.

For Wilson face prices s, independent Poisson counts with means d * s have
binary occupied probabilities 1 - exp (-d * s). This file verifies their
finite mask weights, the exact change of coupling, and recovery of the
original homogeneous weight by summing all masks. It does not construct a
Poisson probability space or prove any Wilson Ward or mass-gap estimate.
The final theorem is an abstract implication of two explicitly assumed limits.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UnifiedTheory.Clay.YangMills.WilsonPoissonCouplingMarks

open scoped BigOperators
open Filter

variable {ι : Type*} [DecidableEq ι]

/-- The original finite-face homogeneous Wilson weight, before integration. -/
noncomputable def wilsonWeight (F : Finset ι) (b : ℝ) (s : ι → ℝ) : ℝ :=
  Real.exp (-b * ∑ p ∈ F, s p)

/-- Conditional probability of the occupied mask A on the selected faces S.
The intended masks satisfy A ⊆ S. -/
noncomputable def maskFactor (S A : Finset ι) (d : ℝ) (s : ι → ℝ) : ℝ :=
  (∏ p ∈ A, (1 - Real.exp (-d * s p))) *
    ∏ p ∈ S \ A, Real.exp (-d * s p)

/-- The same joint weight written with increased selected-face coupling. -/
noncomputable def tiltedMaskWeight (F S A : Finset ι) (b d : ℝ)
    (s : ι → ℝ) : ℝ :=
  Real.exp (-b * (∑ p ∈ F, s p) - d * (∑ p ∈ S, s p)) *
    ∏ p ∈ A, (Real.exp (d * s p) - 1)

/-- The one-face occupied factor, with its normalization retained. -/
theorem occupied_factor_identity (x : ℝ) :
    1 - Real.exp (-x) = Real.exp (-x) * (Real.exp x - 1) := by
  have h : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add]
    simp
  nlinarith

/-- A genuine nonnegative binary mask weight for nonnegative Poisson means. -/
theorem maskFactor_nonneg (S A : Finset ι) (d : ℝ) (s : ι → ℝ)
    (hAS : A ⊆ S) (hd : 0 ≤ d) (hs : ∀ p ∈ S, 0 ≤ s p) :
    0 ≤ maskFactor S A d s := by
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro p hp
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    simpa only [neg_mul] using neg_nonpos.mpr (mul_nonneg hd (hs p (hAS hp)))
  · exact Finset.prod_nonneg (fun p _ => (Real.exp_pos _).le)

/-- Every possible occupied mask is included; the conditional total is one. -/
theorem sum_maskFactor (S : Finset ι) (d : ℝ) (s : ι → ℝ) :
    (∑ A ∈ S.powerset, maskFactor S A d s) = 1 := by
  unfold maskFactor
  rw [← Finset.prod_add]
  simp

/-- Exact finite-face change of coupling; no independence after integrating
the original link configuration is asserted. -/
theorem wilson_mask_identity (F S A : Finset ι) (b d : ℝ) (s : ι → ℝ)
    (hAS : A ⊆ S) :
    wilsonWeight F b s * maskFactor S A d s =
      tiltedMaskWeight F S A b d s := by
  have hfactor : maskFactor S A d s =
      (∏ p ∈ S, Real.exp (-d * s p)) *
        ∏ p ∈ A, (Real.exp (d * s p) - 1) := by
    unfold maskFactor
    simp_rw [show ∀ p, 1 - Real.exp (-d * s p) =
        Real.exp (-d * s p) * (Real.exp (d * s p) - 1) from
      fun p => by simpa only [neg_mul] using occupied_factor_identity (d * s p)]
    rw [Finset.prod_mul_distrib]
    calc
      _ = ((∏ p ∈ S \ A, Real.exp (-d * s p)) *
          ∏ p ∈ A, Real.exp (-d * s p)) *
          ∏ p ∈ A, (Real.exp (d * s p) - 1) := by ring
      _ = _ := by rw [Finset.prod_sdiff hAS]
  rw [hfactor, ← Real.exp_sum, ← Finset.mul_sum]
  unfold wilsonWeight tiltedMaskWeight
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Summing the increased-coupling representation over all masks recovers
the original homogeneous Wilson weight exactly. -/
theorem sum_tiltedMaskWeight (F S : Finset ι) (b d : ℝ) (s : ι → ℝ) :
    (∑ A ∈ S.powerset, tiltedMaskWeight F S A b d s) =
      wilsonWeight F b s := by
  calc
    _ = ∑ A ∈ S.powerset, wilsonWeight F b s * maskFactor S A d s := by
      apply Finset.sum_congr rfl
      intro A hA
      exact (wilson_mask_identity F S A b d s (Finset.mem_powerset.mp hA)).symm
    _ = _ := by rw [← Finset.mul_sum, sum_maskFactor, mul_one]

/-- If every face is selected and every count is zero, the coupling changes
from b to b+d, without any residual mask factor. -/
theorem all_unmarked_homogeneous_weight (F : Finset ι) (b d : ℝ) (s : ι → ℝ) :
    wilsonWeight F b s * maskFactor F ∅ d s = wilsonWeight F (b + d) s := by
  rw [wilson_mask_identity F F ∅ b d s (Finset.empty_subset F)]
  simp only [tiltedMaskWeight, Finset.prod_empty, mul_one, wilsonWeight]
  congr 1
  ring

/-- A positive rescaled covariance limit and a zero rescaled connectivity
limit exclude every fixed eventual domination constant. These limits are
assumptions here, not a formalization of the Wilson asymptotic estimates. -/
theorem no_eventual_connectivity_domination
    (scale covariance connectivity : ℕ → ℝ) (limit : ℝ)
    (hscale : ∀ n, 0 ≤ scale n) (hlimit : 0 < limit)
    (hcov : Tendsto (fun n => scale n * covariance n) atTop (nhds limit))
    (hconn : Tendsto (fun n => scale n * connectivity n) atTop (nhds 0)) :
    ¬ ∃ C : ℝ, ∀ᶠ n in atTop, covariance n ≤ C * connectivity n := by
  rintro ⟨C, hC⟩
  have hscaled : ∀ᶠ n in atTop,
      scale n * covariance n ≤ C * (scale n * connectivity n) := by
    filter_upwards [hC] with n hn
    calc
      _ ≤ scale n * (C * connectivity n) := mul_le_mul_of_nonneg_left hn (hscale n)
      _ = _ := by ring
  have hzero : Tendsto (fun n => C * (scale n * connectivity n)) atTop
      (nhds 0) := by simpa using hconn.const_mul C
  exact (not_le_of_gt hlimit) (le_of_tendsto_of_tendsto hcov hzero hscaled)

end UnifiedTheory.Clay.YangMills.WilsonPoissonCouplingMarks
