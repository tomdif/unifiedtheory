/-
  Equilibrium, change of strengths and stress sign for spatial potentials.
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
namespace UnifiedTheory.Audit.WilsonScreenedRieszBounds
open Finset
open scoped RealInnerProductSpace


theorem strength_identity (q r a b : ℝ) :
    (q^2*a-r^2*b)*(b-a) = (q-r)^2*a*b-(q*a-r*b)^2 := by ring

theorem contact_sign (x y e f : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : x*e=0) (h' : y*f=0) :
    (x-y)*(e-f) ≤ 0 := by
  nlinarith [mul_nonneg hx hf, mul_nonneg hy he]

theorem stability (q r a b e f : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a ≤ 1) (hv : b ≤ 1)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hx : q^2*a*e=0) (hy : r^2*b*f=0) :
    (q^2*a-r^2*b)*((1-a+e)-(1-b+f))+(q*a-r*b)^2 ≤ (q-r)^2 := by
  have h := contact_sign (q^2*a) (r^2*b) e f (by positivity) (by positivity)
      he hf hx hy
  have k : a*b ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hv ha]
  linarith [strength_identity q r a b, mul_le_mul_of_nonneg_left k (sq_nonneg (q-r))]

theorem sensitivity_sum {ι : Type} [Fintype ι]
    (q r a b e f : ι → ℝ)
    (hc : ∀ i, 0 ≤ a i ∧ a i ≤ 1 ∧ 0 ≤ b i ∧ b i ≤ 1 ∧ 0 ≤ e i ∧ 0 ≤ f i ∧
       q i^2*a i*e i = 0 ∧ r i^2*b i*f i = 0) :
    ∑ i, ((q i^2*a i-r i^2*b i)*((1-a i+e i)-(1-b i+f i))+(q i*a i-r i*b i)^2)
      ≤ ∑ i, (q i-r i)^2 := by
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨ha,hu,hb,hv,he,hf,hx,hy⟩ := hc i
  exact stability _ _ _ _ _ _ ha hb hu hv he hf hx hy

theorem near_denominator (z y : ℝ)
    (hy : y ≤ z+1) (hz : 0 ≤ z) (hy0 : 0 ≤ y) :
    1+y^2 ≤ 3*(1+z^2) := by
  nlinarith [sq_nonneg (z-1), mul_le_mul hy hy hy0 (by linarith : 0 ≤ z+1)]

theorem one_mark (h v q : ℝ) (hu : q^2 ≤ 1)
    (h1 : h/6 ≤ v) (h2 : q^2*(1-h) ≤ 6*v) :
    q^2/12 ≤ v := by
  rcases le_total (1/2 : ℝ) h with a | a
  · linarith
  · linarith [mul_le_mul_of_nonneg_left a (sq_nonneg q)]

theorem spatial_loss (m s d : ℝ)
    (hd : m ≤ d) (hd0 : 0 < d)
    (h : s*m ≤ 1/4) :
    2*(1/d+s)*m ≤ 5/2 := by
  have a : m/d ≤ 1 := (div_le_one hd0).mpr hd
  rw [show 2*(1/d+s)*m = 2*(m/d+s*m) by ring]
  linarith

theorem pointwise_stress (a b m : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m ≤ 5/2) :
    a*(4-m)-(a-b) ≥ a/2 := by
  linarith [mul_le_mul_of_nonneg_left hm ha]

theorem stress_sum {ι : Type} [Fintype ι] (a : ℝ) (h c m : ι → ℝ)
    (ha : 0 ≤ a) (hh : ∀ i, 0 ≤ h i) (hc : ∀ i, 0 ≤ c i) (hm : ∀ i, m i ≤ 5/2) :
    (∑ i,h i)*(a/2) ≤ ∑ i,h i*(a*(4-m i)-(a-c i)) := by
  rw [sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (pointwise_stress _ _ _ ha (hc i) (hm i)) (hh i)

end UnifiedTheory.Audit.WilsonScreenedRieszBounds

