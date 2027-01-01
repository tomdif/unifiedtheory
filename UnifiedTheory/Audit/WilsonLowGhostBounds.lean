/-
  Finite resolvent algebra and covariance domination for low ghost endpoints.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonLowGhostBounds
open Finset
open scoped RealInnerProductSpace

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

theorem gradient_pushthrough (D : Matrix E V ℝ) (U : Matrix V E ℝ)
    (B : Matrix E E ℝ) :
    D * (1 + U * B * D) = (1 + D * U * B) * D := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]

theorem inverse_pushthrough (D : Matrix E V ℝ) (U : Matrix V E ℝ)
    (B C : Matrix E E ℝ) (L : Matrix V V ℝ)
    (hL : (1 + U * B * D) * L = 1) (hC : C * (1 + D * U * B) = 1) :
    D * L = C * D := by
  have h := congrArg (fun A => C * A * L) (gradient_pushthrough D U B)
  simp only [Matrix.mul_assoc] at h
  have h₀ : C * ((1 + D * (U * B)) * (D * L)) = D * L := by
    rw [← Matrix.mul_assoc D, ← Matrix.mul_assoc C, hC, Matrix.one_mul]
  have h₁ : (1 + U * (B * D)) * L = 1 := by
    rwa [← Matrix.mul_assoc U]
  rw [h₁, Matrix.mul_one, h₀] at h
  exact h.symm

omit [DecidableEq E] in
theorem tilt_recurrence (W R R₀ Y L : Matrix V V ℝ)
    (h : (1+R₀*W)*L = 1) :
    (1+R₀*W)*(L*Y) = Y ∧ R - R₀*W*(L*Y) = R - Y + L*Y := by
  have h₁ : (1+R₀*W)*(L*Y) = Y := by
    rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  refine ⟨h₁, ?_⟩
  rw [Matrix.add_mul, Matrix.one_mul] at h₁
  calc
    _ = R - (L*Y + R₀*W*(L*Y)) + L*Y := by abel
    _ = _ := by rw [h₁]

omit [DecidableEq E] [DecidableEq V] in
theorem covariance_factorization (D : Matrix E V ℝ) (J : Matrix V E ℝ)
    (B : Matrix E E ℝ) (X Y U R S : Matrix V V ℝ) (h : X*Y=U) :
    X*Y + (-(R*J*B))*(D*S) = U - R*(J*B*D)*S := by
  rw [h, Matrix.neg_mul, sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

theorem covariance_variance (m x : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    (m*x)^2 ≤ m*x^2 := by
  have h := mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hm')) (sq_nonneg x)
  nlinarith

theorem gradient_perturbation (e w : ℝ) (h : e ≤ 1/2) (hw : 0 ≤ w)
    (hc : w ≤ e + e*w) : w ≤ 2*e := by nlinarith

theorem endpoints (s t a b : ℝ) (h₁ : |a| ≤ s) (h₂ : |b| ≤ t) :
    |a*b| ≤ s*t := by
  rw [abs_mul]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

end UnifiedTheory.Audit.WilsonLowGhostBounds

