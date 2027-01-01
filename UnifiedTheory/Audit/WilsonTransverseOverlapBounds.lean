/-
  Selected steps for transverse clock and ordinary cut comparisons.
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
namespace UnifiedTheory.Audit.WilsonTransverseOverlapBounds
open Finset
open scoped RealInnerProductSpace


theorem transverse_floor (x y z e : ℝ) (hy : y ≤ z)
    (hx : x ≤ (1+e)*y) (he : 0 ≤ e) : x-y ≤ e*z := by
  nlinarith [mul_le_mul_of_nonneg_left hy he]

theorem transverse_count (a b c d f g h s : ℝ)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (h1 : b+c+d+f+g+h ≤ 8*s) (h2 : a+c+d+f+g+h ≤ 8*s)
    (h3 : a+b+d+f+g+h ≤ 8*s) :
    a+b+c+d+f+g+h ≤ 12*s := by linarith

theorem kernel_dominance (c t h : ℝ)
    (lo : t ≤ 8*h^2) (hc : 0 ≤ c) :
    c*t ≤ 8*c*h^2 := by
  nlinarith [mul_le_mul_of_nonneg_left lo hc]

theorem h_above (q q0 u : ℝ) (h : q ≤ (1+u)*q0) :
    q-q0 ≤ u*q0 := by linarith

theorem normalization_loss (x e : ℝ) (hx : 1 ≤ x) (h : x ≤ 1+e) :
    1-1/x ≤ e := by
  have hp : 0 < x := by linarith
  rw [sub_le_comm, le_div_iff₀ hp]
  nlinarith [sq_nonneg (x-1)]

theorem squared_amplitudes (u v : ℝ) :
    (u^2-v^2)^2 = (u-v)^2*(u+v)^2 := by ring

theorem pure_amplitude (c : ℝ) :
    (2-2*c)*(2+2*c)/4 = 1-c^2 := by ring

theorem product_cost (a b x y : ℝ) :
    a*b-x*y = (a-x)*b+x*(b-y) := by ring

theorem variation_bound (joint marg d e h : ℝ)
    (hj : joint ≤ h+d) (hm : marg ≤ e+d)
    (hd : d ≤ 12*e) :
    joint+2*marg ≤ h+38*e := by linarith

theorem return_threshold (h e : ℝ) (hh : h^2 ≤ e)
    (he : e ≤ 1/5000) : h+38*e < 1/32 := by
  have : h < 1/70 := by
    by_contra! hn
    nlinarith [sq_nonneg (h-1/70)]
  linarith

end UnifiedTheory.Audit.WilsonTransverseOverlapBounds

