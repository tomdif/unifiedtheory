/-
  Covariance derivatives, time ordering and power budgets for the joint interpolation.
  This file formalizes only the stated identities and implications.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
namespace UnifiedTheory.Audit.WilsonJointFutureBounds
open Finset
open scoped RealInnerProductSpace

theorem current_noise (m d : ℝ) :
    (2*m-1)*d/2 - m*d = -d/2 := by ring

theorem current_later (m d w : ℝ) : d*m*w - d*(m*w) = 0 := by ring

theorem fixed_later (s t v : ℝ) (h : s ≤ t) (k : v ≤ t) :
    1-max s t = 1-max v t := by rw [max_eq_right h, max_eq_right k]

theorem joint_free_cov (s t : ℝ) (h : s ≤ t) :
    (1-s)*(1-t) + s*(1-t) = 1-max s t := by rw [max_eq_right h]; ring

theorem product_drift (h f z : ℝ) : -(h*(-f*z)) = (h*f)*z := by ring

theorem force_replacement (d l h f e r : ℝ) (hr : r = d-l+h*f) :
    d-l+h*(f+e) = r+h*e := by rw [hr]; ring

theorem successive_error (e f a b c d k l : ℝ) (h : e = a-b-k*f)
    (hf : f = c-l*d) : e = a-b-k*c+k*l*d := by rw [h,hf]; ring

theorem slot_budget (n w : ℝ) (hn : 1 ≤ n) (hw : 0 < w) :
    -n+(n+2)*w ≤ -(1-4*w)*n-w := by nlinarith

theorem precision (n w d : ℝ) (hd : 1 ≤ d) (hn : 4*d+12 ≤ n)
    (hw : w ≤ 1/10) : (1-4*w)*n-3*w > d+1 := by
  have h : 0 ≤ (1/10-w)*n := mul_nonneg (by linarith) (by linarith)
  linarith

theorem grade_residual (n k : ℕ) (h : n > k) : k+1 ≤ n := h

theorem price_budget (k j d w n : ℝ) (hk : 1 ≤ k) (hj : 0 ≤ j)
    (hd : d = 6*(k+j+2)) (hw : 0 < w) (hw' : w ≤ 1/10)
    (hn : 4*d+12 ≤ n) : n+1-(n+3)*w > 4*k+1 := by
  have h : 0 ≤ (1/10-w)*n := mul_nonneg (by linarith) (by linarith)
  linarith

end UnifiedTheory.Audit.WilsonJointFutureBounds

