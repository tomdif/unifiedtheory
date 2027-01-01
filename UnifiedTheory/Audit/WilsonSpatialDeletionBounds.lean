/-
  Selected local prediction inequalities and residual tests.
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
namespace UnifiedTheory.Audit.WilsonSpatialDeletionBounds
open Finset
open scoped RealInnerProductSpace

theorem separated_probability (v p d : ℝ) (hv : 0 < v) (hp : 0 ≤ p)
    (hl : v/2 ≤ d) (hu : d ≤ (v/4)*(1-p) + 4*p) : v/16 ≤ p := by
  nlinarith [mul_nonneg hv.le hp]

theorem separated_errors (x y z v : ℝ) (h : v/4 ≤ (x-y)^2) :
    v/8 ≤ (x-z)^2+(y-z)^2 := by
  nlinarith [sq_nonneg (x+y-2*z)]

theorem predictor_floor (c v d : ℝ) (hc : 0 < c) (h : v/8 ≤ 2*c*d) :
    v/(16*c) ≤ d := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem transfer_bessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u f : E) (hu : ‖u‖ ≤ 1) :
    2*⟪u, f⟫ ≤ 2*‖f‖ := by
  have h := real_inner_le_norm u f
  nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg f)]

theorem spectral_window (e p d : ℝ) (h1 : 0 ≤ e)
    (h2 : p ≤ e*d) (h3 : d ≤ 2*e) : p ≤ 2*e^2 := by
  nlinarith [mul_le_mul_of_nonneg_left h3 h1]

theorem two_point_loss (p q : ℝ) :
    4*p*q ≤ (p+q)^2 := by nlinarith [sq_nonneg (p-q)]

theorem product_remainder (a b c d : ℝ) (ha' : a ≤ 1)
    (hb : b ≤ 1) (hc : 1-a ≤ c) (hd : 1-b ≤ d) :
    1-a*b ≤ c+d := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb)]

theorem thermal_loss (n w F : ℝ) (hn : 0 < n) (hw : w ≤ 16*n)
    (hF : 0 ≤ F) : 4*w*F/n ≤ 64*F := by
  rw [div_le_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_right hw hF]

theorem step_loss (r q p d : ℝ) (hr : 0 ≤ r) (hq : q ≤ 1)
    (hl : d ≤ r*q) (hu : r ≤ p) :
    1-p ≤ 1-d := by
  nlinarith [mul_le_mul_of_nonneg_left hq hr]

end UnifiedTheory.Audit.WilsonSpatialDeletionBounds
