/-
  Collar likelihood ratios, passive records, minimum sublaws and matching.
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
namespace UnifiedTheory.Audit.WilsonCollarDecoration
open Finset
open scoped RealInnerProductSpace

theorem ratio_on_collar (a b u v : ℝ) (ha : 0<a) (hb : 0<b) (hv : 0<v) :
    a*u/(a*v)=b*u/(b*v) := by
  field_simp

theorem restore_bound (x y H M P r : ℝ) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (hl : 1 ≤ H*r) (hx : x ≤ M*P) (hy : y = r*P) : x ≤ M*H*y := by
  subst y
  linarith only [hx,mul_le_mul_of_nonneg_left hl (show 0 ≤ M*P by positivity)]

theorem push_with_uniform {ι : Type*} (s : Finset ι) (w p q : ι → ℝ)
    (M : ℝ) (h : ∀ i ∈ s, p i ≤ M*q i) (hw : ∀ i ∈ s, 0≤w i) :
    (∑ i ∈ s, w i*p i) ≤ M*∑ i ∈ s, w i*q i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  linarith only [mul_le_mul_of_nonneg_left (h i hi) (hw i hi)]

theorem minimum_loss (x y z M : ℝ) (hm : 0 ≤ M) (hx : x ≤ M*y) :
    x - min x (M*z) ≤ M*max (y-z) 0 := by
  rcases le_total x (M*z) with h|h
  · rw [min_eq_left h,sub_self]
    exact mul_nonneg hm (le_max_right _ _)
  · rw [min_eq_right h]
    linarith only [hx,mul_le_mul_of_nonneg_left (le_max_left (y-z) 0) hm]

theorem simultaneous_trim (x y z M N : ℝ)
    (hy : x-y≤M) (hz : y-z≤N) : x-z≤M+N := by linarith

theorem pointwise_overlap (x y a M : ℝ)
    (h1 : a ≤ M*x) (h2 : a ≤ M*y) : a ≤ M*min x y := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem density_sum {ι : Type*} (s : Finset ι) (p q a : ι → ℝ)
    (M : ℝ) (h1 : ∀ i ∈ s, a i ≤ M*p i) (h2 : ∀ i ∈ s, a i ≤ M*q i)
    (ha : ∑ i ∈ s, a i = 1) :
    1 ≤ M*∑ i ∈ s, min (p i) (q i) := by
  rw [← ha, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => pointwise_overlap _ _ _ _ (h1 i hi) (h2 i hi)

theorem min_to_affinity (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (x^2) (y^2) ≤ x*y := by
  rcases le_total x y with h|h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

theorem cost_return (h m B A : ℝ)
    (hc : h = 32*(m+B)) (ha : A ≤ B) (hm : 0≤m) (hb : 0≤B) :
    m-h ≤ -2*(m+B) ∧ m+A-h/8 ≤ -2*(m+B) := by
  constructor <;> linarith

end UnifiedTheory.Audit.WilsonCollarDecoration
