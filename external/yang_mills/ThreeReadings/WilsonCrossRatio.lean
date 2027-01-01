import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Compare the two ways of joining two copies of a positive kernel.
The comparison factor multiplies when kernels are composed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace UnifiedTheory.Clay.YangMills.WilsonBox
open scoped BigOperators

open Matrix

variable {I : Type} {K L : Matrix I I ℝ} {r s : ℝ}

def CrossBound (K : Matrix I I ℝ) (r : ℝ) : Prop :=
  ∀ i j x y, |K i x * K j y - K i y * K j x| ≤
    r * (K i x * K j y + K i y * K j x)

theorem cross_product (h : CrossBound K r) (g : CrossBound L s) (i j x y u v : I) :
    (K i u * K j v - K i v * K j u) * (L u x * L v y - L u y * L v x) ≤
    r*s*((K i u * K j v + K i v * K j u) * (L u x * L v y + L u y * L v x)) := by
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul (h i j u v) (g u v x y) (abs_nonneg _)
    ((abs_nonneg _).trans (h i j u v))).trans_eq (by ring)

variable [Fintype I]

theorem cross_sum (K L : Matrix I I ℝ) (a : ℝ) (i j x y : I) :
    ∑ u, ∑ v, (K i u * K j v + a * (K i v * K j u)) *
      (L u x * L v y + a * (L u y * L v x)) =
    (1+a^2)*((K*L) i x * (K*L) j y) + (2*a)*((K*L) i y * (K*L) j x) := by
  have hp (u v : I) :
      (K i u * K j v + a * (K i v * K j u)) * (L u x * L v y + a * (L u y * L v x)) =
      (K i u * L u x) * (K j v * L v y) + a * ((K i u * L u y) * (K j v * L v x)) +
      a * ((K j u * L u x) * (K i v * L v y)) + a^2 * ((K j u * L u y) * (K i v * L v x)) := by
    ring
  simp_rw [hp, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Matrix.mul_apply]
  ring

theorem cross_half (h : CrossBound K r) (g : CrossBound L s) (i j x y : I) :
    (K*L) i x * (K*L) j y - (K*L) i y * (K*L) j x ≤
      r*s*((K*L) i x * (K*L) j y + (K*L) i y * (K*L) j x) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
    Finset.sum_le_sum (s := Finset.univ) fun v _ => cross_product h g i j x y u v
  simp_rw [← Finset.mul_sum] at hs
  have h₁ := cross_sum K L (-1) i j x y
  have h₂ := cross_sum K L 1 i j x y
  simp only [neg_one_mul, one_mul, ← sub_eq_add_neg] at h₁ h₂
  rw [h₁, h₂] at hs
  linarith only [hs]

theorem cross_mul (h : CrossBound K r) (g : CrossBound L s) : CrossBound (K*L) (r*s) := by
  intro i j x y
  exact abs_le.mpr ⟨by linarith only [cross_half h g i j y x],cross_half h g i j x y⟩

variable [DecidableEq I]

theorem cross_power (h : CrossBound K r) {n : ℕ} (hn : 0 < n) :
    CrossBound (K^n) (r^n) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h
  | succ n _ ih => rw [pow_succ, pow_succ]; exact cross_mul ih h

omit [DecidableEq I] in
theorem cross_trace (h : CrossBound K r) :
    (1-r) * (trace K)^2 ≤ (1+r) * trace (K*K) := by
  rw [sq, Matrix.trace, Matrix.trace, Finset.sum_mul]
  simp only [diag_apply, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  linarith only [(abs_le.mp (h i j i j)).2, mul_comm (K j i) (K i j)]

theorem cross_clock (h : CrossBound K r) {n : ℕ} (hn : 0 < n) :
    (1-r^n) * (trace (K^n))^2 ≤ (1+r^n) * trace (K^(2*n)) := by
  rw [two_mul, pow_add]
  exact cross_trace (cross_power h hn)

end UnifiedTheory.Clay.YangMills.WilsonBox
end
