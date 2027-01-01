import Mathlib

/-! Two algebraic and spectral steps in the local Wilson ribbon estimate. -/

open Matrix MeasureTheory
open scoped Matrix

namespace UnifiedTheory.Clay.YangMills.WilsonRibbonThermalInnovation

/-- At a full rank quaternion tuple the kernel of the Gram differential
consists exactly of a common infinitesimal orthogonal rotation. -/
theorem gram_differential_kernel {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (H Z : Matrix m n ℝ) (R : Matrix n m ℝ) (hr : H * R = 1) :
    Hᵀ * Z + Zᵀ * H = 0 ↔ ∃ A : Matrix m m ℝ, Aᵀ = -A ∧ Z = A * H := by
  constructor
  · intro h
    have ht : Rᵀ * Hᵀ = 1 := by
      rw [← Matrix.transpose_mul, hr, Matrix.transpose_one]
    have h₁ := congrArg (fun W : Matrix n n ℝ => Rᵀ * W) h
    simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc,
      ht, Matrix.one_mul] at h₁
    have hz : Z = -(Rᵀ * Zᵀ) * H := by
      rw [Matrix.neg_mul]
      exact eq_neg_of_add_eq_zero_left h₁
    have ha := congrArg (fun W : Matrix m n ℝ => W * R) hz
    simp only [Matrix.mul_assoc, hr, Matrix.mul_one] at ha
    refine ⟨Z * R, ?_, ?_⟩
    · rw [Matrix.transpose_mul, ha, neg_neg]
    · calc
        Z = -(Rᵀ * Zᵀ) * H := hz
        _ = (Z * R) * H := by rw [← ha]
  · rintro ⟨A, ha, rfl⟩
    rw [Matrix.transpose_mul, ha, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    exact add_neg_cancel _

/-- A measured one-step heat loss forces positive spectral weight
above a specified threshold for any finite spectral measure. -/
theorem spectral_weight_of_heat_loss {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (H : X → ℝ)
    (hH : Measurable H) (a threshold : ℝ) (ha : 0 < a) (hthreshold : 0 ≤ threshold)
    (hint : Integrable (fun x => 1 - Real.exp (-2*a*H x)) μ) :
    (∫ x, 1 - Real.exp (-2*a*H x) ∂μ) - 2*threshold*μ.real Set.univ ≤
      μ.real {x | threshold/a ≤ H x} := by
  classical
  let S := {x | threshold/a ≤ H x}
  have hs : MeasurableSet S := measurableSet_le measurable_const hH
  have hi : Integrable (S.indicator (fun _ : X => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hs
  have hm : (∫ x, 1 - Real.exp (-2*a*H x) ∂μ) ≤
      ∫ x, 2*threshold + S.indicator (fun _ : X => (1 : ℝ)) x ∂μ := by
    apply integral_mono hint ((integrable_const _).add hi)
    intro x
    change 1 - Real.exp (-2*a*H x) ≤ 2*threshold +
      S.indicator (fun _ : X => (1 : ℝ)) x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      linarith [Real.exp_pos (-2*a*H x)]
    · rw [Set.indicator_of_notMem hx, add_zero]
      change ¬threshold/a ≤ H x at hx
      have hprod := (lt_div_iff₀ ha).mp (lt_of_not_ge hx)
      linarith [Real.add_one_le_exp (-2*a*H x)]
  rw [integral_add (integrable_const _) hi, integral_indicator hs,
    integral_const, integral_const, smul_eq_mul, smul_eq_mul] at hm
  simp only [Measure.real, Measure.restrict_apply_univ, mul_one] at hm ⊢
  dsimp [S] at hm ⊢
  linarith

end UnifiedTheory.Clay.YangMills.WilsonRibbonThermalInnovation
