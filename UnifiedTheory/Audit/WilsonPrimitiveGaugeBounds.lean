/-
  The primitive product rule, orthogonality and scalar feedback.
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
namespace UnifiedTheory.Audit.WilsonPrimitiveGaugeBounds
open Finset
open scoped RealInnerProductSpace


section Finite
variable {E F : Type*}

def adcurl (s : Finset F) (d : F → E → ℝ) (a : F → ℝ) (e : E) : ℝ :=
  ∑ f ∈ s, d f e * a f

theorem adcurl_difference (s : Finset F) (d : F → E → ℝ)
    (a w : F → ℝ) (v : E → ℝ) (e : E) :
    v e * adcurl s d a e - adcurl s d (fun f => w f*a f) e =
      ∑ f ∈ s, d f e*((v e-w f)*a f) := by
  unfold adcurl
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem internal_cancellation (s : Finset F) (t : Finset E)
    (d : F → E → ℝ) (a : F → ℝ) (v : E → ℝ)
    (h : ∀ f, ∑ e ∈ t, d f e * v e = 0) :
    ∑ e ∈ t, v e * adcurl s d a e = 0 := by
  unfold adcurl
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f _
  calc
    _ = (∑ e ∈ t, d f e*v e)*a f := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = 0 := by rw [h,zero_mul]

end Finite

theorem vanishing_gradient (x a : ℝ) (ha : a < 1)
    (h : x^2 ≤ a*x^2) : x = 0 := by
  by_contra hx
  have ht := mul_lt_mul_of_pos_right ha (sq_pos_of_ne_zero hx)
  linarith

theorem difference_from_integral (x y r : ℝ) (hr : 0 ≤ r)
    (hs : r ≤ 1/2) (h : |x-y| ≤ r*|y|) : |x-y| ≤ 2*r*|x| := by
  have hu : |y| ≤ |x|+|x-y| := by
    have := abs_sub (x) (x-y)
    rw [sub_sub_cancel] at this
    exact this
  have hv : |y| ≤ 2*|x| := by
    nlinarith only [hu,h,mul_le_mul_of_nonneg_right hs (abs_nonneg y)]
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hv hr])

theorem gradient_feedback (t c z u : ℝ) (hu : 0 ≤ u)
    (hs : t*c ≤ 1/2) (h : u ≤ z+t*c*u) : u ≤ 2*z := by
  linarith only [h,mul_le_mul_of_nonneg_right hs hu]

theorem endpoint_factor (a b x y : ℝ) :
    a*(x+y)-2*b*x = 2*(a-b)*x+a*(y-x) := by ring

theorem projected_response (j f r u p : ℝ) (hr : j*r=0)
    (h : u=j*(f+r+p)) : u=j*(f+p) := by
  rw [h]
  linarith

end UnifiedTheory.Audit.WilsonPrimitiveGaugeBounds

