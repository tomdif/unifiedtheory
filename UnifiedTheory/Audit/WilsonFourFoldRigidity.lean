/-
  Separation, admissible fourth products, and two-atom comparison on positive moments.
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
namespace UnifiedTheory.Audit.WilsonFourFoldRigidity
open Finset
open scoped RealInnerProductSpace


def momentPolynomial (x y z : ℝ) : ℝ := ((z-x)*(z-y))^2

theorem polynomial_coefficients (x y z : ℝ) :
    momentPolynomial x y z =
      z^4-2*(x+y)*z^3+((x+y)^2+2*x*y)*z^2-2*(x+y)*x*y*z+x^2*y^2 := by
  unfold momentPolynomial
  ring

theorem sum_abs (x y : ℝ) :
    1+2*(x+y)+(x+y)^2+2*x*y+2*(x+y)*x*y+x^2*y^2 =
    (1+x)^2*(1+y)^2 := by ring

theorem two_zeroes (x y a b : ℝ) :
    a*momentPolynomial x y x + b*momentPolynomial x y y = 0 := by
  simp [momentPolynomial]

theorem square_pairs {ι : Type*} (s : Finset ι) (h : ι → ℝ) :
    (∑ i ∈ s, h i)^2 ≤ s.card * ∑ i ∈ s, (h i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) h

theorem adjacent_gaps (r s a b : ℝ) (hr : a ≤ r) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : b ≤ s-r) :
    a^3*b ≤ r^2*s^2-r^4 ∧ a^3*b ≤ s^4-r^2*s^2 := by
  have hs : a ≤ s := by linarith
  have hs' : a ≤ s+r := by linarith
  have h0 : 0 ≤ s + r := ha.trans hs'
  have h1 : a^2*a*b ≤ r^2*(s+r)*(s-r) := by gcongr
  have h2 : a^2*a*b ≤ s^2*(s+r)*(s-r) := by gcongr
  constructor <;> linarith

theorem separation (a b x d : ℝ) (hd : 0 < d) (h : d ≤ b-a)
    (ha : |a-x| ≤ d/3) :
    d/3 < |b-x| := by
  rw [abs_le] at ha
  linarith [le_abs_self (b-x)]

theorem bad_bin (z x y d w : ℝ) (hd : 0 ≤ d)
    (hx : d ≤ |z-x|) (hy : d ≤ |z-y|) (hw : 0 ≤ w) :
    w*d^4 ≤ w*momentPolynomial x y z := by
  have h1 : d*d ≤ |z-x| * |z-y| :=
    mul_le_mul hx hy hd (abs_nonneg _)
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [← abs_mul, sq_abs] at h2
  exact mul_le_mul_of_nonneg_left (by unfold momentPolynomial; nlinarith) hw

theorem first_three (a b x y w : ℝ) :
    (a*x^3+b*y^3) - 2*w*(a*x^2+b*y^2) + w^2*(a*x+b*y)
     = a*x*(x-w)^2+b*y*(y-w)^2 := by ring

theorem one_atom (a w : ℝ) :
    a*w^3 - 2*w*(a*w^2)+w^2*(a*w)=0 := by ring

theorem first_atom_bound (a b x y w d q : ℝ) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hx : q ≤ a*x)
    (h : a*x*(x-w)^2+b*y*(y-w)^2 ≤ d) :
    q*(x-w)^2 ≤ d := by
  linarith only [h, mul_le_mul_of_nonneg_right hx (sq_nonneg (x-w)),
    mul_nonneg (mul_nonneg hb hy) (sq_nonneg (y-w))]

theorem increasing_sign (f₁ f₄ m e r z : ℝ)
    (he : f₁ ≤ m + e) (hr : r*m-e ≤ f₄) (hm : 0 ≤ m)
    (hz : 0 ≤ z) (hz' : z ≤ r) :
    z*f₁-(1+z)*e ≤ f₄ := by nlinarith

theorem fourth_power_means (a b c d : ℝ)
    (h : a^2 ≤ b) (h' : b^2 ≤ c) (h'' : c ≤ d) :
    a^4 ≤ d := by
  have h1 := pow_le_pow_left₀ (sq_nonneg a) h 2
  nlinarith

theorem end_cost (h₁ h₄ B w : ℝ)
    (hB : 0 < B) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (h₀ : 0 ≤ h₄) (h : B*h₄ ≤ B*(1-3*w/4)*h₁) :
    3*w*h₄/4 ≤ h₁-h₄ := by
  have h2 : h₄ ≤ (1-3*w/4)*h₁ := by
    apply le_of_mul_le_mul_left _ hB
    linarith
  have h3 : 0 ≤ h₁ := by
    by_contra! hh
    have ha : 1-3*w/4 > 0 := by linarith
    linarith only [h₀,h2,mul_neg_of_pos_of_neg ha hh]
  have h4 : h₄ ≤ h₁ := by nlinarith
  nlinarith

end UnifiedTheory.Audit.WilsonFourFoldRigidity

