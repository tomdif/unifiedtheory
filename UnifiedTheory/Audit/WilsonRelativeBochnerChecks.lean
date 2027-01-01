/-
  Algebra of free boundary terms, defective projections and finite spectral sums.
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
namespace UnifiedTheory.Audit.WilsonRelativeBochnerChecks
open Finset
open scoped RealInnerProductSpace


theorem free_ends (h i a b e : ℝ) (eq : h+i+a+b=e+a+b) :
    h+i=e := by linarith

theorem product_change (x y u v : ℝ) :
    x*y-u*v=(x-u)*y+x*(y-v)-(x-u)*(y-v) := by ring

theorem deleted_normal (x y u v : ℝ) (hv : v=0) :
    x*y-u*v=x*(y-v) := by rw [hv]; ring

theorem trace_average (x y : ℝ) :
    x^2 ≤ 2*y^2+2*(x-y)^2 := by nlinarith [sq_nonneg (x-2*y)]

theorem projection_identity (w u h d : ℝ) (hd : d=w-u-h) :
    w=u+h+d := by linarith

theorem second_projection (a b d : ℝ) (hd : d=b-a) :
    a=b-d := by linarith

theorem divergence_correction (x y r p e d : ℝ)
    (h : y=x+2*((-r+e)*(p*r)-d)+(p*r)^2) :
    x=y+r^2-((1-p)*r)^2-2*e*(p*r)+2*d := by
  linarith

theorem retained_directions (a b c e x : ℝ)
    (h₁ : x ≤ a) (h₂ : x ≤ b) (h₃ : x ≤ c) (h₄ : 0 ≤ e) :
    3*x ≤ a+b+c+e := by linarith

theorem relative_sine (x : ℝ) :
    3*(4*x^2)=12*x^2 := by ring

theorem exchanged_coefficient (a c g : ℝ) :
    3/2-36*g+2+12*g-1/2-a+4*c-a=3-24*g+4*c-2*a := by ring

theorem trace_budget : (-50:ℝ)+1+4/10000000+12/20000 < -1/20000 := by
  norm_num

theorem spectral_band_sum {ι : Type} (s : Finset ι)
    (l h : ℝ) (u e v : ι → ℝ)
    (hl : 0 ≤ l) (he : ∀ i ∈ s, l ≤ e i)
    (hu : ∀ i ∈ s, h ≤ u i)
    (hv : ∀ i ∈ s, 0 ≤ v i) (h0 : 0 ≤ h) :
    l*h*(∑ i ∈ s, v i) ≤ ∑ i ∈ s, e i*u i*v i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (he i hi) (hu i hi) h0 (hl.trans (he i hi))) (hv i hi)

theorem cutoff_balance (a d l m e k : ℝ)
    (hl : d+2+a < e*l) (hm : d+2*k*l+a < m) :
    d+2-e*l < -a ∧ d+2*k*l-m < -a := by
  constructor <;> linarith

theorem heat_multiplier (y x : ℝ) (h : 0 ≤ y) (h' : y ≤ 1)
    (k : 1-y ≤ x) : (1-y)^2 ≤ x := by
  nlinarith [mul_nonneg h (sub_nonneg.mpr h')]

theorem heat_energy (e p r : ℝ) (h : 0 ≤ e) (k : r*e ≤ p) :
    -2*p ≤ -2*r*e ∧ 0 ≤ e := by
  constructor
  · linarith
  · exact h

end UnifiedTheory.Audit.WilsonRelativeBochnerChecks

