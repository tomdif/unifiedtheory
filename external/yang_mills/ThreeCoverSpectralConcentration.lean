import Mathlib

/-! Finite thermal spectra on three time covers. A repeated eigenvalue is
represented once for each index in its eigenspace. This file concerns the
unmarked finite-spectrum calculation, without any continuum hypotheses. -/

set_option autoImplicit false

namespace UnifiedTheory.Clay.YangMills.ThreeCoverSpectralConcentration

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The trace on an integer time cover for Boltzmann eigenvalues `w`. -/
def coverTrace (w : ι → ℝ) (h : ℕ) : ℝ := ∑ i, w i ^ h

/-- Relative thermal variance equals the multiplicative three-cover curvature. -/
theorem threeCover_relativeVariance (w : ι → ℝ)
    (h₁ : 0 < coverTrace w 1) (h₂ : 0 < coverTrace w 2) :
    (∑ i, (w i / coverTrace w 1) *
      (w i / (coverTrace w 2 / coverTrace w 1) - 1) ^ 2) =
      coverTrace w 1 * coverTrace w 3 / (coverTrace w 2) ^ 2 - 1 := by
  let a := coverTrace w 1
  let b := coverTrace w 2
  have ha : a ≠ 0 := ne_of_gt h₁
  have hb : b ≠ 0 := ne_of_gt h₂
  have hs₁ : (∑ i, w i) = a := by simp [a, coverTrace]
  have hs₂ : (∑ i, w i ^ 2) = b := rfl
  change (∑ i, w i / a * (w i / (b / a) - 1) ^ 2) =
    a * coverTrace w 3 / b ^ 2 - 1
  calc
    _ = (∑ i, (a ^ 2 * w i ^ 3 - (2 * a * b) * w i ^ 2 + b ^ 2 * w i)) /
        (a * b ^ 2) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          field_simp [ha, hb]
          ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hs₁, hs₂]
      change (a ^ 2 * coverTrace w 3 - 2 * a * b * b + b ^ 2 * a) /
        (a * b ^ 2) = a * coverTrace w 3 / b ^ 2 - 1
      field_simp [ha, hb]
      ring

theorem threeCover_nonnegative (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h₁ : 0 < coverTrace w 1) (h₂ : 0 < coverTrace w 2) :
    0 ≤ coverTrace w 1 * coverTrace w 3 / (coverTrace w 2) ^ 2 - 1 := by
  rw [← threeCover_relativeVariance w h₁ h₂]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg (hw i) h₁.le) (sq_nonneg _))

/-- Every set of eigenvalues with relative deviation at least `d` from the
thermal mean has controlled thermal probability. The set need not contain
whole degenerate eigenspaces. -/
theorem threeCover_relativeTail (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h₁ : 0 < coverTrace w 1) (h₂ : 0 < coverTrace w 2)
    (S : Finset ι) (d : ℝ) (hd : 0 < d)
    (hS : ∀ i ∈ S, d ≤ |w i / (coverTrace w 2 / coverTrace w 1) - 1|) :
    (∑ i ∈ S, w i / coverTrace w 1) ≤
      (coverTrace w 1 * coverTrace w 3 / (coverTrace w 2) ^ 2 - 1) / d ^ 2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hd)).2
  rw [← threeCover_relativeVariance w h₁ h₂, Finset.sum_mul]
  apply le_trans (Finset.sum_le_sum (g := fun i => (w i / coverTrace w 1) *
    (w i / (coverTrace w 2 / coverTrace w 1) - 1) ^ 2) ?_)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => mul_nonneg (div_nonneg (hw i) h₁.le) (sq_nonneg _))
  · intro i hi
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (hw i) h₁.le)
    have hh := mul_self_le_mul_self hd.le (hS i hi)
    simpa [← sq, sq_abs] using hh

/-- Leaving a physical energy window gives the relative Boltzmann deviation
used in `threeCover_relativeTail`, on either side of the window. -/
theorem energy_window_deviation (P d E c : ℝ) (hP : 0 < P)
    (hE : d ≤ |E-c|) :
    1 - Real.exp (-P * d) ≤ |Real.exp (-P * (E-c)) - 1| := by
  rcases le_abs.mp hE with h | h
  · have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hP.le))
    linarith [neg_le_abs (Real.exp (-P * (E-c)) - 1)]
  · have harg : P*d ≤ -P*(E-c) := by nlinarith [mul_nonneg hP.le (sub_nonneg.mpr h)]
    have e := Real.exp_le_exp.mpr harg
    have en := Real.add_one_le_exp (-P*d)
    have ep := Real.add_one_le_exp (P*d)
    linarith [le_abs_self (Real.exp (-P * (E-c)) - 1)]

/-- The energy corresponding to the thermal mean of the Boltzmann weight. -/
def thermalAnchor (w : ι → ℝ) (P : ℝ) : ℝ :=
  -Real.log (coverTrace w 2 / coverTrace w 1) / P

/-- Thermal probability of any set outside a two-sided window about the
explicit three-cover energy anchor. -/
theorem threeCover_energyTail (w E : ι → ℝ) (P d : ℝ) (hP : 0 < P) (hd : 0 < d)
    (hw : ∀ i, w i = Real.exp (-P * E i))
    (h₁ : 0 < coverTrace w 1) (h₂ : 0 < coverTrace w 2) (S : Finset ι)
    (hS : ∀ i ∈ S, d ≤ |E i - thermalAnchor w P|) :
    (∑ i ∈ S, w i / coverTrace w 1) ≤
      (coverTrace w 1 * coverTrace w 3 / (coverTrace w 2) ^ 2 - 1) /
      (1 - Real.exp (-P * d)) ^ 2 := by
  have hanchor : Real.exp (-P * thermalAnchor w P) = coverTrace w 2 / coverTrace w 1 := by
    have harg : -P * thermalAnchor w P = Real.log (coverTrace w 2 / coverTrace w 1) := by
      unfold thermalAnchor
      field_simp [hP.ne']
    rw [harg, Real.exp_log (div_pos h₂ h₁)]
  have hdev : 0 < 1 - Real.exp (-P*d) := by
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hP) hd))
  apply threeCover_relativeTail w (fun i => by rw [hw i]; exact (Real.exp_pos _).le)
    h₁ h₂ S _ hdev
  intro i hi
  rw [hw i, ← hanchor, ← Real.exp_sub]
  rw [show -P * E i - -P * thermalAnchor w P = -P * (E i - thermalAnchor w P) by ring]
  exact energy_window_deviation P d (E i) (thermalAnchor w P) hP (hS i hi)

end

#print axioms threeCover_relativeVariance
#print axioms threeCover_nonnegative
#print axioms threeCover_relativeTail
#print axioms energy_window_deviation
#print axioms threeCover_energyTail

end UnifiedTheory.Clay.YangMills.ThreeCoverSpectralConcentration
