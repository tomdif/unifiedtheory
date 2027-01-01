/-
  Matrix identities behind the regulated determinant variation and gauge response.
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
namespace UnifiedTheory.Audit.WilsonRegulatedGaugeBounds
open Finset
open scoped RealInnerProductSpace

variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq E] [DecidableEq V]

theorem compensated_parameter (D Q : Matrix E V ℝ) (U : Matrix V E ℝ)
    (L : Matrix V V ℝ) (h : (1 + U * Q) * L = 1) :
    (D + Q) * L = D + (1 - D * U) * (Q * L) := by
  have h₁ : L + U * (Q * L) = 1 := by
    simpa only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc] using h
  have h₂ : D * L + D * U * (Q * L) = D := by
    simpa only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc] using congrArg (D * ·) h₁
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul]
  calc
    _ = (D * L + D * U * (Q * L)) + (Q * L - D * U * (Q * L)) := by abel
    _ = _ := by rw [h₂]

theorem combined_response (D Q : Matrix E V ℝ) (U : Matrix V E ℝ)
    (L : Matrix V V ℝ) (P M : Matrix E E ℝ) (h : (1 + U * Q) * L = 1)
    (hp : P * D = 0) (hm : 1 - D * U - P = M) :
    (1 - P) * ((D + Q) * L) = D + M * (Q * L) := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  conv_lhs => rhs; rw [← Matrix.mul_assoc, Matrix.mul_add, hp, zero_add, Matrix.mul_assoc]
  rw [compensated_parameter D Q U L h, ← hm, Matrix.sub_mul (1 - D * U) P]
  abel

omit [DecidableEq E] in
theorem residual_vertex (D Q : Matrix E V ℝ) (U : Matrix V E ℝ)
    (L M : Matrix V V ℝ) (h : L * (1 + U * Q) = 1)
    (hm : U * D = 1 - M) :
    L * U * (D + Q) = 1 - L * M := by
  rw [Matrix.mul_assoc, Matrix.mul_add U, hm, sub_add_eq_add_sub, Matrix.mul_sub, h]

omit [DecidableEq E] in
theorem trace_response (K : Matrix E V ℝ) (R : Matrix E E ℝ)
    (A L M : Matrix V V ℝ) (B : Matrix V E ℝ)
    (h : B * K = 1 - L * M) (ha : A.trace = 0) :
    R.trace - (B * (R * K + K * A)).trace =
       (R - K * B * R).trace + (M * A * L).trace := by
  rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc B K, h, Matrix.sub_mul, Matrix.one_mul,
      Matrix.trace_sub A, ha, Matrix.trace_sub, ← Matrix.mul_assoc B R,
      Matrix.trace_mul_cycle B R K, ← Matrix.trace_mul_cycle M A L]
  abel

theorem normalized_derivative (f d q j t b : ℝ) (h : f + q = d + j)
    (ht : t = d - q + b) : f + b = t + j := by linarith

theorem integrated_response (f y z d p j k h : ℝ)
    (hw : f + y + h = d + j) (hy : y = p - z)
    (hk : k = d - p) : f - z + h = k + j := by linarith

theorem gradient_test (f u v b t : ℝ) (h : f + u = v + b + t) :
    |f| ≤ |v| + |b| + |t| + |u| := by
  have h' : f = v + b + t - u := by linarith
  rw [h']
  have ha := abs_sub (v+b+t) u
  linarith only [ha, abs_add_le (v+b) t, abs_add_le v b]

end UnifiedTheory.Audit.WilsonRegulatedGaugeBounds

